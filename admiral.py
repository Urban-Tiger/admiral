#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyte"]
# ///
#
# urbit ship manager.
#
#   manage your urbit ships across many computers (via ssh).
#
#   runs via uv (dep: pyte, declared above); the host-side engine is stdlib-only, so
#   a ship's host needs only python3. harness.py, beside this file, is the Playwright
#   test harness for ships this manages.
#
#   cp admiral.example.toml admiral.toml   # to get started (edit it by hand)
#
#   ./admiral.py <ship> commit <desk> # to sync source code
#
#   ./admiral.py help                 # to learn more

from __future__ import annotations

import os
import re
import random
import asyncio
import sys
import tty
import time
import fcntl
import struct
import signal
import socket
import threading
import termios
import selectors
import subprocess
import urllib.request
import webbrowser
import tempfile
import textwrap
import html
import urllib.error
from pathlib import Path
from dataclasses import dataclass, field
from concurrent.futures import ThreadPoolExecutor
from typing import Any, Callable


VERSION = "0.2.1"

# ── exit codes ────────────────────────────────────────────────────────────────
# Each kind of failure exits with its own code, so a script can tell them apart
# without parsing the message. main maps an exception's `exit_code` to the exit;
# anything else exits 1.
EXIT_FAIL, EXIT_USAGE, EXIT_CONFIG, EXIT_DOWN, EXIT_TIMEOUT, EXIT_REFUSED, EXIT_BUILD = 1, 2, 3, 4, 5, 6, 7
EXIT_INTERRUPTED = 130
EXIT_CODES = [  # for help and the README
    (0, "ok"),
    (EXIT_FAIL, "failed (anything not below)"),
    (EXIT_USAGE, "usage: a bad command, flag or argument"),
    (EXIT_CONFIG, "config: the toml is missing, unreadable, or refused, or the ship has no pier"),
    (EXIT_DOWN, "the ship's daemon is not running"),
    (EXIT_TIMEOUT, "timeout: the command did not finish in time"),
    (EXIT_REFUSED, "refused: the dojo would not take the line"),
    (EXIT_BUILD, "build failed: commit's verdict is a build error"),
    (EXIT_INTERRUPTED, "interrupted (Ctrl-C or SIGTERM)"),
]


class ConfigError(RuntimeError):
    exit_code = EXIT_CONFIG


class NotRunning(RuntimeError):
    exit_code = EXIT_DOWN


class Timeout(RuntimeError):
    exit_code = EXIT_TIMEOUT


class Refused(RuntimeError):
    exit_code = EXIT_REFUSED

# ── identity ──────────────────────────────────────────────────────────────────
# Name is hardcoded to "admiral". SELF is the script's real on-disk path (the rsync
# source + on-host tool copy need it). REPO is the project root — found by walking up
# from the caller's cwd to the first dir holding admiral.toml or .admiral.toml
# (git-style) — so `admiral` (via the enrich function) reads the config + desk sources
# of whatever project you're standing in, even from a subdirectory, not the script's
# install location. The dotted name is for a desk checkout that IS a ship's mount (its
# desk src is <pier>/<desk> of a ship listed in that config): vere never ingests
# dotfiles, so the config (and its +codes) stays out of clay.
SELF = Path(__file__).resolve()
NAME = "admiral"             # drives config + infra names (socket, tool copy, completion)
CLI = "admiral.py"           # basename with extension — shown in help/usage
CONFIG_NAMES = (f"{NAME}.toml", f".{NAME}.toml")
INVOKE = f"./{CLI}"          # how examples/usage render the invocation


def _find_repo() -> tuple[Path, str]:
    # climb from cwd to the first ancestor holding a config. Fall back to cwd and the
    # plain name when none is found, so a missing-config error names
    # ./admiral.toml in the current dir. Both names in one dir is ambiguous: refuse.
    cwd = Path.cwd()
    for d in (cwd, *cwd.parents):
        found = [n for n in CONFIG_NAMES if (d / n).is_file()]
        if len(found) > 1:
            sys.stderr.write(f"{d} has both {found[0]} and {found[1]}; keep one\n")
            sys.exit(EXIT_CONFIG)
        if found:
            return d, found[0]
    return cwd, CONFIG_NAMES[0]


REPO, CONFIG = _find_repo()

# config-value shapes, checked by load_config's validation.
DESK_NAME_RE = re.compile(r"^[a-z][a-z0-9-]*$")          # desks[].name
CODE_RE = re.compile(r"^[a-z]{6}(-[a-z]{6}){3}$")        # +code override
TICKET_RE = re.compile(r"^~?[a-z]{6}(-[a-z]{6})+$")      # master ticket (~ optional, 2+ syllables)
MNEMONIC_RE = re.compile(r"^[a-z]+( [a-z]+)+$")          # BIP39 mnemonic (2+ lowercase words)

# per-command dojo timeouts (seconds); commit drives a full build, rest are quick.
T_COMMIT = 300  # a first build of a big desk takes minutes
T_RUN = 15
T_HTTP = 3  # the status probe's GET; a dead origin must not stall the card
T_DOJO = 60  # a dojo command's budget; past it a thread is aborted, an event is waited out
T_CHOP = 900  # roll copies the snapshot into the new epoch — minutes on a big pier


# ── @p ───────────────────────────────────────────────────────────────────────
# a ship's name in the config is its @p without the ~: a galaxy is one suffix
# ("zod"), every other rank whole words of prefix+suffix ("sampel-palnet"), a comet's
# halves joined by "--".
PATP_PRE = (
    "dozmarbinwansamlitsighidfidlissogdirwacsabwissibrigsoldopmodfoglidhopdardorlorhodfolrintogsilmir"
    "holpaslacrovlivdalsatlibtabhanticpidtorbolfosdotlosdilforpilramtirwintadbicdifrocwidbisdasmidlop"
    "rilnardapmolsanlocnovsitnidtipsicropwitnatpanminritpodmottamtolsavposnapnopsomfinfonbanmorworsip"
    "ronnorbotwicsocwatdolmagpicdavbidbaltimtasmalligsivtagpadsaldivdactansidfabtarmonranniswolmispal"
    "lasdismaprabtobrollatlonnodnavfignomnibpagsopralbilhaddocridmocpacravripfaltodtiltinhapmicfanpat"
    "taclabmogsimsonpinlomrictapfirhasbosbatpochactidhavsaplindibhosdabbitbarracparloddosbortochilmac"
    "tomdigfilfasmithobharmighinradmashalraglagfadtopmophabnilnosmilfopfamdatnoldinhatnacrisfotribhoc"
    "nimlarfitwalrapsarnalmoslandondanladdovrivbacpollaptalpitnambonrostonfodponsovnocsorlavmatmipfip")
PATP_SUF = (
    "zodnecbudwessevpersutletfulpensytdurwepserwylsunrypsyxdyrnuphebpeglupdepdysputlughecryttyvsydnex"
    "lunmeplutseppesdelsulpedtemledtulmetwenbynhexfebpyldulhetmevruttylwydtepbesdexsefwycburderneppur"
    "rysrebdennutsubpetrulsynregtydsupsemwynrecmegnetsecmulnymtevwebsummutnyxrextebfushepbenmuswyxsym"
    "selrucdecwexsyrwetdylmynmesdetbetbeltuxtugmyrpelsyptermebsetdutdegtexsurfeltudnuxruxrenwytnubmed"
    "lytdusnebrumtynseglyxpunresredfunrevrefmectedrusbexlebduxrynnumpyxrygryxfeptyrtustyclegnemfermer"
    "tenlusnussyltecmexpubrymtucfyllepdebbermughuttunbylsudpemdevlurdefbusbeprunmelpexdytbyttyplevmyl"
    "wedducfurfexnulluclennerlexrupnedlecrydlydfenwelnydhusrelrudneshesfetdesretdunlernyrsebhulryllud"
    "remlysfynwerrycsugnysnyllyndyndemluxfedsedbecmunlyrtesmudnytbyrsenwegfyrmurtelreptegpecnelnevfes")
PATP_PRES = frozenset(PATP_PRE[i:i + 3] for i in range(0, len(PATP_PRE), 3))
PATP_SUFS = frozenset(PATP_SUF[i:i + 3] for i in range(0, len(PATP_SUF), 3))


def is_patp(name: str) -> bool:
    # a ship name as the config writes it: an @p without its ~
    if name in PATP_SUFS:
        return True
    halves = name.split("--")
    if len(halves) > 2:
        return False
    words = [w for h in halves for w in h.split("-")]
    return 0 < len(words) <= 8 and all(
        len(w) == 6 and w[:3] in PATP_PRES and w[3:] in PATP_SUFS for w in words)


# ── domain types ─────────────────────────────────────────────────────────────
@dataclass
class PierConfig:
    path: str | None = None   # pier dir: absolute, or relative to the host root
    port: int | None = None   # http bind port on the box
    loom: int | None = None   # loom size passed at boot; omit => vere's own
    memo: int | None = None   # vere's persistent memo cache, in entries (-M); omit =>
                              # vere's own. clay memoizes every +mint there, and an
                              # entry can be a big type: cap it on a ship that builds
    ames: int | None = None   # ames UDP port; omit => vere picks one, and a different
                              # one each boot. pin it for ships that must reach each
                              # other: the lane a peer holds for you IS a port, so one
                              # that moves every restart is a lane that goes stale.
    local: bool = False       # boot with -L (fake networking). for a copied pier whose
                              # original still lives elsewhere: real ames from the copy
                              # would double-boot the ship. config-pinned so `run` can
                              # never forget it.
    persist: bool = False     # come up at boot through a systemd user unit on the host.
                              # `run` writes/enables the unit when true and removes it
                              # when false, so the host always matches this file.


@dataclass
class Ship:
    name: str                 # map key: the ship's @p without ~ (the selector matches this)
    pier: PierConfig | None   # pier dir + bind port + loom on its box; None => a ship admiral
                              # only knows by its keys and http origin (driven over http or
                              # through a client), never booted or driven through a dojo
    host: str | None = None   # hosts map key; None => the local machine
    http: str | None = None   # http origin of the ship's web UI, with its scheme
    code: str | None = None   # optional +code; skips the live dojo read
    master_ticket: str | None = None  # ship master ticket (key material; for boot)
    mnemonic: str | None = None       # BIP39 mnemonic seed phrase (key material)
    latency: int | None = None        # ms of round trip the latency proxy adds (see DelayProxy); None = no proxy
    latency_port: int | None = None   # where the proxy listens; latency.port, required with latency
    exclude: dict[str, list[str]] = field(default_factory=dict)  # desk name -> paths its sync leaves out


@dataclass
class Desk:
    name: str
    src: str                  # source dir, relative to the config's directory


@dataclass
class Host:
    # a machine ships run on. The local machine is LOCAL (below); remote ones come from
    # the config's [hosts.<name>] tables and are reached over ssh.
    name: str
    root: str                 # absolute base dir for relative pier paths + desk syncs
    ssh: str | None = None    # ssh target (user@box; `ssh <ssh>` must work unattended); None = local

    def exec(self, file: str, args: list[str], *, input: str | None = None,
             check: bool = True, inherit: bool = False, timeout_ms: int | None = None) -> str:
        # local short-circuits to a direct exec; remote wraps file+args into ONE
        # shell-quoted command and runs it through the local ssh client (per-arg
        # shq lets a `--sock <path>` / dojo cmd argument survive the one remote parse
        # intact). inherit -> `-tt` (pty, interactive attach); captured -> `-T`.
        if self.ssh:
            remote = " ".join(shq(x) for x in [file, *args])
            return local_exec("ssh", [("-tt" if inherit else "-T"), *SSH_MUX, self.ssh, remote],
                              input=input, check=check, inherit=inherit, timeout_ms=timeout_ms)
        return local_exec(file, args, input=input, check=check, inherit=inherit, timeout_ms=timeout_ms)


@dataclass
class Config:
    ships: list[Ship]
    desks: list[Desk]
    hosts: dict[str, Host]    # remote hosts by name; the local machine is implicit


# ── the schema ───────────────────────────────────────────────────────────────
# Every key admiral.toml may hold, in one place: its table, type, whether it is
# required, any check past the type, and what it means. load_config checks a config
# against it before any command runs and builds nothing from a key it does not list;
# `configure` prints it. admiral fills in nothing: a key that is absent is absent (an
# optional one means "admiral passes nothing", so vere decides, or "off"). A missing
# required key, an unknown key, a wrong type or a bad value is refused, naming the
# file, the table, the key and what it wants. admiral.toml is edited by hand; admiral
# never writes it.
LATENCY_FORM = "latency = { ms = 1000, port = 8080 }"
LATENCY_MS_MAX = 600000


@dataclass(frozen=True)
class Key:
    key: str                  # TOML key ("master-ticket")
    kind: str                 # "str" | "int" | "bool" | "table"
    doc: str                  # what it means (configure prints it)
    required: bool = False
    lo: int = 1               # int range, inclusive
    hi: int = 2**31
    check: Callable[[Any], str | None] | None = None  # past the type: why not, or None
    secret: bool = False      # key material: an error never echoes the value


def _no_tilde(p: str) -> str | None:
    if not p.strip():
        return "must not be empty"
    if p.startswith("~"):
        return "must be absolute or relative to the host root, not ~ (a remote shell would not expand it)"
    return None


def _origin(u: str) -> str | None:
    return None if re.match(r"^https?://[^\s/]+(/\S*)?$", u) else (
        'must be a full origin with its scheme, e.g. "http://localhost:8080" or "https://example.com"')


def _matches(rx: re.Pattern, want: str) -> Callable[[str], str | None]:
    return lambda s: None if rx.match(s) else f"must be {want}"


EXCLUDE_FORM = 'exclude = { my-desk = ["lib/test.hoon", "tests/"] }'


def exclude_error(v: Any) -> str | None:
    # why `exclude` is not a { desk = [path, ...] } table of paths in each desk's source,
    # or None. A path is relative to the desk's src; a trailing / means a directory.
    if not isinstance(v, dict):
        return f"must be a table of desk = [paths]: write {EXCLUDE_FORM}, got {v!r}"
    for desk, paths in v.items():
        if not DESK_NAME_RE.match(desk):
            return f"key {desk!r} must be a desk name matching {DESK_NAME_RE.pattern}"
        if not isinstance(paths, list) or not paths:
            return f"{desk} must be a non-empty list of paths: write {EXCLUDE_FORM}, got {paths!r}"
        for path in paths:
            if not isinstance(path, str) or not path.strip("/").strip():
                return f"{desk}: each path must be a non-empty string, got {path!r}"
            if path.startswith("/") or ".." in path.split("/") or path.startswith("."):
                return (f"{desk}: {path!r} must be relative to the desk's src, without a "
                        f"leading / or . and with no ..")
    return None


def latency_error(v: Any) -> str | None:
    # why `latency` is not a { ms, port } table admiral can run a proxy from, or None.
    # Both keys are required; ms 0 is a proxy turned off (none runs).
    def is_int(x: Any) -> bool:
        return isinstance(x, int) and not isinstance(x, bool)
    if not isinstance(v, dict):
        ms = v if is_int(v) else (int(v) if isinstance(v, str) and v.strip().isdigit() else None)
        form = LATENCY_FORM if ms is None else f"latency = {{ ms = {ms}, port = <port> }}"
        return f"is a table now, with the proxy's port: write {form}, got {v!r}"
    unknown = sorted(set(v) - {"ms", "port"})
    if unknown:
        return f"has unknown key(s) {', '.join(unknown)} (known: ms, port): write {LATENCY_FORM}"
    ms, port = v.get("ms"), v.get("port")
    if ms is None:
        return f"needs ms, the round trip in milliseconds: write {LATENCY_FORM}"
    if not is_int(ms) or not 0 <= ms <= LATENCY_MS_MAX:
        return f"ms must be an integer 0-{LATENCY_MS_MAX} (the round trip), got {ms!r}"
    if port is None:
        return f"needs port, where the proxy listens (there is no default): write {LATENCY_FORM}"
    if not is_int(port) or not 1 <= port <= 65535:
        return f"port must be an integer 1-65535, got {port!r}"
    return None


SHIP_KEYS: list[Key] = [
    Key("pier", "table", "where the pier is and how it boots: { path, port, ... }. Omit it for "
        "a ship admiral doesn't run (reached over http or through a client): commands that need "
        "a pier refuse it"),
    Key("http", "str", "the ship's web origin with its scheme, e.g. http://localhost:8080 or "
        "https://example.com", check=_origin),
    Key("host", "str", "a [hosts.<name>] the ship runs on; omit for this machine"),
    Key("code", "str", "its +code (skips the live dojo read)",
        check=_matches(CODE_RE, 'a +code like "ralnyt-botwyc-batnyt-dozzod"'), secret=True),

    Key("master-ticket", "str", "the ship's master ticket, plain text, for tooling that needs it",
        check=_matches(TICKET_RE, 'a ticket like "~ralnyt-botwyc-batnyt-dozzod"'), secret=True),

    Key("mnemonic", "str", "its BIP39 seed phrase, plain text, for tooling that needs it",
        check=_matches(MNEMONIC_RE, "a space-separated word list (BIP39 mnemonic)"), secret=True),

    Key("latency", "table", "a proxy in front of the ship's http port that adds a hosted ship's "
        "round trip: { ms = 1000, port = 8080 }, both required (port is where it listens; "
        "ms 0 is none). `run` starts it; `latency reload` applies a change to a running ship",
        check=latency_error),

    Key("exclude", "table", "paths a commit's sync leaves out of each desk on this ship, "
        f"relative to the desk's src (a trailing / for a directory): {EXCLUDE_FORM}. The sync "
        "deletes an excluded file already on the ship, so the commit remounts",
        check=exclude_error),
]
PIER_KEYS: list[Key] = [
    Key("path", "str", "the pier dir: absolute, or relative to the host root (for a local "
        "ship, the config's directory)", required=True, check=_no_tilde),
    Key("port", "int", "the http bind port", required=True, hi=65535),
    Key("ames", "int", "the ames UDP port; omit and vere picks a new one each boot. Pin it so "
        "peers' lanes survive a restart", hi=65535),
    Key("loom", "int", "loom size passed to vere --loom; omit for vere's own"),
    Key("memo", "int", "vere's persistent memo cache cap, in entries; omit for vere's own"),
    Key("local", "bool", "boot with -L (fake networking): for a COPIED pier whose original still "
        "runs. Absent is false"),
    Key("persist", "bool", "come up at boot through a systemd user unit that `run` writes "
        "(Linux only). Absent is false"),
]
HOST_KEYS: list[Key] = [
    Key("ssh", "str", "ssh target, e.g. urb@box; `ssh <it>` must work unattended", required=True,
        check=lambda s: None if s.strip() and not re.search(r"\s", s) else "must be an ssh target like urb@box"),
    Key("root", "str", "absolute base dir on the box that pier paths are relative to", required=True,
        check=lambda s: None if s.startswith("/") else "must be an absolute path"),
]
DESK_KEYS: list[Key] = [
    Key("name", "str", "the desk name on the ship", required=True,
        check=_matches(DESK_NAME_RE, f"a desk name matching {DESK_NAME_RE.pattern}")),
    Key("src", "str", 'its source dir, relative to the config\'s directory ("." for that '
        "directory itself)", required=True, check=lambda s: None if s.strip() else "must not be empty"),
]
TOP_KEYS = ("ships", "hosts", "desks")


def key_error(k: Key, v: Any) -> str | None:
    # why v is not a value for k, or None
    if k.kind == "int":
        if not isinstance(v, int) or isinstance(v, bool) or not k.lo <= v <= k.hi:
            want = f"an integer {k.lo}-{k.hi}" if k.hi < 2**31 else "a positive integer"
            return f"must be {want}, got {v!r}"
        return None
    if k.kind == "bool":
        return None if isinstance(v, bool) else f"must be true or false, got {v!r}"
    if k.kind == "str" and not isinstance(v, str):
        return f"must be a string, got {v!r}"
    if k.kind == "table" and not isinstance(v, dict) and k.check is None:
        return f"must be a table {{ ... }}, got {v!r}"
    if k.check:
        why = k.check(v)
        if why:
            return why if k.kind == "table" else f"{why}, got {v!r}"
    return None


def check_table(where: str, raw: Any, keys: list[Key]) -> dict[str, Any]:
    # raw against keys: a table, no key it doesn't list, every required one present,
    # each value its type. Returns raw; raises ConfigError naming `where` and the key.
    known = [k.key for k in keys]
    if not isinstance(raw, dict):
        raise ConfigError(f"{where} must be a table {{ {', '.join(known)} }}, got {raw!r}")
    unknown = sorted(set(raw) - set(known))
    if unknown:
        raise ConfigError(f"{where} has unknown key(s) {', '.join(unknown)} (known: {', '.join(known)})")
    for k in keys:
        if k.key not in raw:
            if k.required:
                raise ConfigError(f"{where} is missing {k.key}: {k.doc}")
            continue
        why = key_error(k, raw[k.key])
        if why:
            if k.secret:  # key material: say what's wrong, never echo it
                why = re.sub(r", got .*$", " (value not shown)", why, flags=re.S)
            raise ConfigError(f"{where}.{k.key} {why}")
    return raw


# ── config loading + validation ──────────────────────────────────────────────
def load_config(file: Path | None = None) -> Config:
    # read and check the whole config before any command runs. `file` overrides the
    # walk-up config; tests load fixtures through it.
    file = file or REPO / CONFIG
    try:
        raw = file.read_text("utf8")
    except OSError:
        raise ConfigError(
            f"{file} not found — create it by hand (`{INVOKE} configure` explains every key)")
    try:
        import tomllib  # lazy: the host-side engine runs under whatever python3 the box has
    except ImportError:
        raise RuntimeError(f"admiral needs python 3.11+ (this is {sys.version.split()[0]}, no tomllib)")
    try:
        cfg = tomllib.loads(raw)
    except Exception as e:
        raise ConfigError(f"{file.name}: invalid TOML: {e}")
    name = file.name

    unknown = sorted(set(cfg) - set(TOP_KEYS))
    if unknown:
        raise ConfigError(f"{name} has unknown top-level key(s) {', '.join(unknown)} "
                          f"(known: {', '.join(TOP_KEYS)})")
    ships_raw = cfg.get("ships")
    if not isinstance(ships_raw, dict) or not ships_raw:
        raise ConfigError(f'{name}: "ships" must be a non-empty table of [ships.<name>] entries')

    # hosts: OPTIONAL remote machines; the local machine is implicit (a ship with no host)
    hosts: dict[str, Host] = {}
    hosts_raw = cfg.get("hosts", {})
    if not isinstance(hosts_raw, dict):
        raise ConfigError(f'{name}: "hosts" must be a table of [hosts.<name>] entries')
    for hname, h in hosts_raw.items():
        if hname == "local":
            raise ConfigError(f'{name}: hosts["local"] is reserved — a ship on this machine omits "host"')
        check_table(f'{name}: hosts["{hname}"]', h, HOST_KEYS)
        hosts[hname] = Host(hname, h["root"], h["ssh"])

    here = file.parent.resolve()  # the local machine's root: relative local paths start here
    ships: list[Ship] = []
    for sname, ship in ships_raw.items():
        where = f'{name}: ships["{sname}"]'
        if not is_patp(sname):
            raise ConfigError(f"{where}: the table's name must be the ship's @p without ~, "
                              f'e.g. [ships.sampel-palnet] or [ships.zod]')
        if isinstance(ship, dict) and "latency-port" in ship:
            raise ConfigError(f"{where}.latency-port is gone: the port goes in the latency table, "
                              f"{LATENCY_FORM}")
        check_table(where, ship, SHIP_KEYS)
        pier = check_table(f"{where}.pier", ship["pier"], PIER_KEYS) if "pier" in ship else None
        host = ship.get("host")
        if host is not None and host not in hosts:
            raise ConfigError(f'{where}.host "{host}" is not a [hosts.<name>] '
                              f'(have: {", ".join(hosts) or "none"}; omit host for this machine)')
        lat = ship.get("latency")
        if lat is not None and pier is None:
            raise ConfigError(f"{where}.latency needs a pier: the proxy fronts the pier's http port")
        if lat is not None and lat["port"] == pier["port"]:
            raise ConfigError(f"{where}.latency.port {lat['port']} is the ship's own http port; "
                              f"the proxy needs a port of its own")
        if host is None and pier is not None:
            d = pier["path"] if os.path.isabs(pier["path"]) else os.path.join(here, pier["path"])
            if not os.path.isdir(d):
                raise ConfigError(f"{where}.pier.path: no directory at {d}")
        ships.append(Ship(
            name=sname, host=host, http=ship.get("http"), code=ship.get("code"),
            master_ticket=ship.get("master-ticket"), mnemonic=ship.get("mnemonic"),
            latency=(lat["ms"] or None) if lat else None, latency_port=lat["port"] if lat else None,
            exclude=ship.get("exclude", {}),
            pier=PierConfig(path=pier["path"], port=pier["port"], loom=pier.get("loom"),
                            memo=pier.get("memo"), ames=pier.get("ames"),
                            local=pier.get("local", False), persist=pier.get("persist", False))
            if pier is not None else None))

    # desks: OPTIONAL. A config with no desks is valid — it just can't commit.
    desks_raw = cfg.get("desks", [])
    if not isinstance(desks_raw, list):
        raise ConfigError(f'{name}: "desks" must be an array of [[desks]] {{ name, src }} entries')
    desks: list[Desk] = []
    for i, desk in enumerate(desks_raw):
        where = f"{name}: desks[{i}]"
        check_table(where, desk, DESK_KEYS)
        if any(d.name == desk["name"] for d in desks):
            raise ConfigError(f'{where}: desk "{desk["name"]}" is listed twice')
        d = os.path.join(here, desk["src"])
        if not os.path.isdir(d):
            raise ConfigError(f'{where}.src: no directory at {d}')
        desks.append(Desk(name=desk["name"], src=desk["src"]))

    for ship in ships:
        for dname in ship.exclude:
            if not any(d.name == dname for d in desks):
                raise ConfigError(f'{name}: ships["{ship.name}"].exclude.{dname} is not a '
                                  f'[[desks]] name (have: {", ".join(d.name for d in desks) or "none"})')

    cfg = Config(ships=ships, desks=desks, hosts=hosts)
    check_desk_srcs(cfg)
    return cfg


# ── resolution helpers ────────────────────────────────────────────────────────
class NoPierError(RuntimeError):
    exit_code = EXIT_CONFIG


def no_pier(ship: Ship, what: str) -> NoPierError:
    return NoPierError(f'ship "{ship.name}" has no pier in {CONFIG}; {what} needs one')


def pier_rel(ship: Ship) -> str:
    # the pier path as configured: absolute, or relative to the host root. A ship
    # without a pier never gets here past main's gate; this is the backstop.
    if ship.pier is None:
        raise no_pier(ship, "this")
    return ship.pier.path


def pier_dir(ship: Ship, host: Host) -> str:
    p = pier_rel(ship)
    return p if os.path.isabs(p) else os.path.join(host.root, p)


def ship_by_name(name: str, cfg: Config) -> Ship | None:
    return next((s for s in cfg.ships if s.name == name), None)


# ── engine: socket + on-host self-invocation ──────────────────────────────────
# This file is BOTH the frontend (reads CONFIG on the control machine) and the
# host-local pty engine (the daemon + clients). It invokes THIS SAME FILE on the
# ship's host with hidden __engine subcommands, routed through Host.exec. Only
# CONFIG is single-homed; the tool (this file) is pushed to each host.
_pushed: set[str] = set()  # hosts this process has already rsynced the tool to


SOCK_PATH_MAX = 103  # sun_path is 104 bytes on macOS, NUL included; Linux allows 107


def sock_path(ship: Ship, host: Host) -> str:
    # the daemon's control socket lives inside the pier dir on the ship's host —
    # a unix-domain socket, host-local: it never crosses the network (ssh is the
    # only transport).
    path = os.path.join(pier_dir(ship, host), f".{NAME}.sock")
    if len(os.fsencode(path)) > SOCK_PATH_MAX:
        raise RuntimeError(
            f"socket path is {len(os.fsencode(path))} bytes, over the {SOCK_PATH_MAX} a unix "
            f"socket allows:\n  {path}\nmove the pier (or this checkout) to a shorter path")
    return path


def remote_self(host: Host) -> str:
    # path to THIS file on the host. Local => the file itself; remote => a pushed
    # copy under <root>/.<NAME>/<CLI>. CONFIG is never shipped — only this tool.
    if not host.ssh:
        return str(SELF)
    return os.path.join(host.root, f".{NAME}", CLI)


def ensure_self(host: Host) -> str:
    # make sure this file exists on the host; rsync one file, once per host per
    # process. Cheap + idempotent (rsync skips when the bytes are unchanged).
    rs = remote_self(host)
    if not host.ssh or host.name in _pushed:
        return rs
    host_mkdirp(host, os.path.dirname(rs))
    local_exec("rsync", ["-az", "-e", "ssh", str(SELF), f"{host.ssh}:{rs}"])
    host.exec("chmod", ["+x", rs], check=False)
    _pushed.add(host.name)
    return rs


def vere_binary(ship: Ship, host: Host) -> str:
    # the pier's own vere, <pier>/.run. admiral runs docked piers only: it never looks
    # for an `urbit` on PATH.
    run = os.path.join(pier_dir(ship, host), ".run")
    if not host_has_run(host, run):
        raise RuntimeError(f'ship "{ship.name}": no vere at {run}. admiral runs docked piers; '
                           f"dock it with `urbit dock <pier>`")
    return run


def run_argv(ship: Ship, host: Host) -> list[str]:
    # the command the daemon holds a pty for: run the urbit pier with its configured
    # loom + http/ames ports.
    pier = pier_dir(ship, host)
    cmd = [vere_binary(ship, host)]
    if ship.pier.local:
        cmd += ["-L"]
    if ship.pier.loom is not None:
        cmd += ["--loom", str(ship.pier.loom)]
    if ship.pier.memo is not None:
        cmd += ["--keep-cache-limit", str(ship.pier.memo)]
    cmd += ["--http-port", str(ship.pier.port)]
    if ship.pier.ames is not None:
        cmd += ["-p", str(ship.pier.ames)]
    cmd.append(pier)
    return cmd


def ship_base(ship: Ship) -> str:
    # the base origin of the ship's web UI (the status probe and harness.py target it):
    # the configured http origin, which the schema checks has its scheme.
    if not ship.http:
        raise RuntimeError(f'ship "{ship.name}" has no http in {CONFIG}')
    return ship.http.rstrip("/")


def web_reachable(ship: Ship) -> bool | None:
    # can we reach the ship's http UI? GET <http>/~/login and accept any non-5xx.
    # None when the ship has no http origin configured.
    if not ship.http:
        return None
    url = ship_base(ship) + "/~/login"
    try:
        resp = urllib.request.urlopen(url, timeout=T_HTTP)
        return resp.status < 500
    except urllib.error.HTTPError as e:
        return e.code < 500  # 3xx/4xx still means the http server is answering
    except Exception:
        return False


def resolve_ship(name: str, cfg: Config) -> Ship:
    # every command names its ship. There is no implicit default: a command that
    # silently picked "the first ship" has built the wrong pier before.
    name = name.lstrip("~")  # tolerate a leading ~ (~sampel-palnet)
    ship = ship_by_name(name, cfg)
    if not ship:
        raise RuntimeError(
            f'no ship in {CONFIG} named "{name}" '
            f'(have: {", ".join(s.name for s in cfg.ships)})'
        )
    return ship


def resolve_desk(name: str, cfg: Config) -> Desk:
    if not cfg.desks:
        raise RuntimeError(
            f'{CONFIG} has no desks — nothing to commit. '
            f'Add a [[desks]] entry to enable committing.'
        )
    desk = next((d for d in cfg.desks if d.name == name), None)
    if not desk:
        raise RuntimeError(
            f'no desk in {CONFIG} named "{name}" '
            f'(have: {", ".join(d.name for d in cfg.desks)})'
        )
    return desk


# ── execution: local + ssh, routed through one Host ──────────────────────────
def local_exec(file: str, args: list[str], *, input: str | None = None,
               check: bool = True, inherit: bool = False, timeout_ms: int | None = None) -> str:
    timeout = (timeout_ms / 1000) if timeout_ms else None
    if inherit:
        assert input is None, "inherit=True hands the terminal to the child; it takes no input"
        subprocess.run([file, *args], timeout=timeout, check=check)
        return ""
    try:
        # errors="replace": __capture streams the raw 256KB pty ring, a circular buffer
        # that can start mid-multibyte-UTF-8-char once it has wrapped (a chatty dojo full
        # of em-dashes does this fast) — strict decoding would crash on the stray 0x80.
        r = subprocess.run([file, *args], input=input, capture_output=True,
                           text=True, errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        if check is False:
            return ""
        raise
    if r.returncode != 0:
        if check is False:
            return ""
        raise RuntimeError(f"{file} exited {r.returncode}: {(r.stderr or r.stdout or '').strip()}")
    return r.stdout


def shq(s: str) -> str:
    # single-quote-escape one argv element so a remote shell reconstructs it
    # verbatim. embedded ' closes/re-opens with an escaped literal.
    return "'" + s.replace("'", "'\\''") + "'"


# ssh connection multiplexing: the FIRST exec to a host opens a master connection;
# every later exec within ControlPersist reuses it over the existing socket. This
# is what makes the ~9 probes/ship a status run fires cost one handshake. Every
# flag is bounded so one unreachable/auth-prompting host can't wedge status forever.
# The control socket name is DERIVED from this file's stem, never hardcoded.
SSH_MUX = [
    "-o", "BatchMode=yes",
    "-o", "ConnectTimeout=8",
    "-o", "ServerAliveInterval=5", "-o", "ServerAliveCountMax=2",
    "-o", "ControlMaster=auto", "-o", f"ControlPath=~/.ssh/{NAME}-cm-%r@%h:%p", "-o", "ControlPersist=60",
]


# the local machine itself — the local end of every rsync; reused as every local
# ship's host (host omitted => runs here).
LOCAL = Host("local", str(REPO))


def host_for(ship: Ship, cfg: Config) -> Host:
    # no host => the local machine. load_config already refused a name not in hosts.
    if ship.host is None:
        return LOCAL
    return cfg.hosts[ship.host]


# ── engine helpers (host-routed: drive the daemon on the ship's host) ──────────
def eng(host: Host, ship: Ship, sub: str, *args: str, **kw) -> str:
    # invoke an engine subcommand of THIS file on the ship's host, against the
    # ship's socket. The single frontend->engine bridge.
    rs = ensure_self(host)
    return host.exec("python3", [rs, sub, "--sock", sock_path(ship, host), *args], **kw)


def local_capture_at(ship: Ship, host: Host, offset: int) -> tuple[int, str]:
    # capture_at without the subprocess. The engine protocol is a unix socket and a
    # LOCAL ship's socket is reachable from this very process, so spawning a python3
    # to re-parse this file and open it is pure overhead — 143ms measured, against a
    # driver that polls the ring every 80ms. Remote still pays it; only ssh can reach
    # a remote socket.
    sock = sock_path(ship, host)
    got = sock_capture_at(sock, offset)
    if got is None:
        raise NotRunning(f'ship "{ship.name}" daemon not running (no daemon at {sock})')
    return (got[0], got[1].decode("utf-8", "replace"))


# The daemon ring is RAW pty bytes — full of the ANSI/cursor escapes urbit's dojo TUI
# emits. `pyte` is a pure-python terminal emulator: feed it the raw bytes, read back
# the RENDERED lines + scrollback (the cell grid a terminal maintains). It runs
# FRONTEND-side only (the host engine ships raw bytes), so it lives in the uv dep
# block and the engine stays stdlib-only.
_OSC = re.compile(r"\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)")
_CSI = re.compile(r"\x1b\[[0-9;?]*[ -/]*[@-~]")
_ESC = re.compile(r"\x1b[@-Z\\-_]")
_CTL = re.compile(r"[\x00-\x09\x0b-\x1f\x7f]")

RENDER_COLS, RENDER_ROWS = 8192, 2
# The ONE geometry for every pyte render here — `capture`, a dojo output slice, the
# console log. Two knobs, and they fail in different ways; both were measured on ~lagrev
# against a 4000-char slog (`~&  (crip (reap 4.000 %x))  ~`).
#
# COST. pyte charges per character and renders ~65KB/s (measured on a real ring), so
# every render here is bounded: a 64MB ring is ~20 minutes, a 3.3MB `.pty` ~100s. The
# caps that follow (PANE_TAIL_MIN, DOJO_RENDER_MAX, CONSOLE_SEED_MAX, PTY_MAX) are all
# sized against this one number.
#
# COLS WRAP. A logical line longer than `cols` soft-wraps into separate history entries,
# so the render splits a value urbit never split: at 200 the run came back in 200-char
# pieces, at 1024 in 1024-char pieces, at 8192 whole. Urbit streams long values with no
# explicit break (the pty here is 80 wide, yet its raw bytes hold the 4000-char run
# unbroken — vere emits the logical line and lets a terminal wrap it at display time).
# So pick a width no real line reaches. 8192x2 is 16K cells; the width is free.
#
# ROWS DESTROY. The dojo pins its editor to the BOTTOM pty row and scrolls finished
# output up into scrollback. A render screen TALLER than the pty leaves the cursor
# mid-screen, so its save/restore overwrites output in place and nothing reaches
# history. This does not truncate, it ANNIHILATES: at 8192x50 the 4000-char run and the
# slog around it were both simply absent. The daemon's pty is 24x80, so 2 and 24 both
# survive and 50 does not — 2 is not magic, it is just safely under any pty. A 2-row
# viewport clamps every absolute cursor move to the bottom and turns every line feed
# into a scroll, linearizing the whole stream into history regardless of the pty's real
# height (and collapsing backspace-overwrite spinners to nothing, which a regex strip
# cannot do — it deletes the erasure and keeps what was erased). This is
# `tmux capture-pane`. Rows is NOT a knob: taller is how you lose data.
PANE_HIST = 30000  # history >= lines a full RING_MAX burst can render to, so pyte
# doesn't drop sentinels the raw ring still holds


def _regex_clean(text: str) -> str:
    text = _OSC.sub("", text)
    text = _CSI.sub("", text)
    text = _ESC.sub("", text)
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    return _CTL.sub("", text)


def clean_pane(raw: str, cols: int = RENDER_COLS, rows: int = RENDER_ROWS,
               hist: int = PANE_HIST) -> str:
    # render the raw pty stream to rendered, scrollback-aware text. A real terminal
    # emulator (cursor-aware) is the ONLY way to read a stream the dojo paints with
    # absolute cursor moves + backspace-overwrite spinners — a regex strip linearizes
    # those repaints into garbage. This is what `tmux capture-pane` does.
    import pyte  # lazy: the engine side (host-local, stdlib-only) never renders
    screen = pyte.HistoryScreen(cols, rows, history=hist, ratio=0.5)
    stream = pyte.Stream(screen)
    stream.feed(raw)

    def hrow(row) -> str:
        return "".join(row[x].data for x in range(screen.columns)).rstrip()

    lines = [hrow(r) for r in screen.history.top]
    lines += [r.rstrip() for r in screen.display]
    return "\n".join(lines)


PANE_TAIL_MIN = 16 * 1024  # floor on a bounded capture_pane window
LINE_BYTES = 512           # raw ring bytes to budget per rendered line a caller asked
# for. A dojo row is well under this once its prompt repaints and erase-to-EOL are
# counted, so a `-n 200` window that wanted 200 lines gets them with room to spare.
PROBE_TAIL = 64 * 1024     # `status` only reads the pane's last non-blank line


def capture_pane(host: Host, ship: Ship, tail_bytes: int | None = None) -> str:
    # dump the daemon's scrollback ring, rendered to clean text. `tail_bytes` bounds the
    # render to that many raw ring bytes (see RENDER_COLS for why unbounded is minutes);
    # None renders the whole ring.
    start = 0
    if tail_bytes is not None:
        start = max(0, ring_mark(host, ship) - max(tail_bytes, PANE_TAIL_MIN))
    _, tail = capture_at(host, ship, start)
    if start > 0:
        # the cut lands mid-line far more often than not, and half a line renders as a
        # line the console never had. Open on the next real break, the same trim
        # +attach_snapshot does for a replayed screen.
        cut = tail.find("\n")
        tail = tail[cut + 1:] if cut >= 0 else tail
    return clean_pane(tail)


# ── the console log ───────────────────────────────────────────────────────────
# `<sock>.pty` on the ship's host is the SOURCE OF TRUTH: raw, byte-exact, durable.
# The plaintext console log is DERIVED from it here, control-side, and is cached rather
# than authoritative — anything wrong with it costs a `--rebuild`, never data. That
# split is not a style choice: pyte cannot run on the host (stdlib-only engine), so the
# daemon can only ever append and the cook has to happen here regardless.
CONSOLE_DIR = Path.home() / ".cache" / "admiral"
CONSOLE_SEED_MAX = 1024 * 1024
# How much backlog a FIRST cook will chew: ~15s of pyte (see RENDER_COLS), where a whole
# long-lived `.pty` would hang the caller. The skip is SAID, not silent (a silent cap
# reads as full coverage), and the bytes stay in `.pty` for `--rebuild`.


def console_paths(ship: Ship) -> tuple[Path, Path]:
    # (cooked log, watermark). Keyed by ship name: the cook is control-side, so a remote
    # ship's log lives HERE, not next to its pier.
    d = CONSOLE_DIR / ship.name
    return d / "console.log", d / "watermark"


def cook_pty(raw: str, stamps: list[tuple[int, float]], base: int) -> list[str]:
    # render raw pty bytes to timestamped plaintext lines.
    #
    # The renderer is doing real work here and a regex strip cannot replace it: the dojo
    # paints its spinner as `«label»` + exactly enough backspaces to erase it, so a strip
    # deletes the erasure as a control char and KEEPS the thing being erased. Replaying
    # the backspaces through a 2-row viewport erases it the way a real terminal does —
    # and that generalises to every overwrite trick vere has, including ones not found
    # yet. See RENDER_COLS/RENDER_ROWS for why the geometry is what it is.
    #
    # Timestamps come from feeding the stream in SEGMENTS bounded by `.idx` offsets and
    # draining whatever scrolled into history after each: a record (off, t) means the
    # read at `off` happened at t, so lines that appear while feeding [off_i, off_i+1)
    # are stamped t_i. The screen has to be fed incrementally anyway — it is stateful,
    # and cursor moves in a later chunk resolve against an earlier one. (Spreading lines
    # evenly across a chunk's span instead is a trap: over a whole-file cook it divides
    # HOURS by the line count and stamps every line with a fiction.)
    import pyte
    screen = pyte.HistoryScreen(RENDER_COLS, RENDER_ROWS, history=PANE_HIST, ratio=0.5)
    stream = pyte.Stream(screen)
    # Seed the saved cursor at the bottom row before feeding a chunk that starts
    # mid-stream. The dojo pins its editor to the bottom and paints with save/restore, so
    # a chunk opening on a bare `\x1b[u` would restore against a fresh screen's default
    # (0,0) — piling later lines onto row 0 where they overwrite each other and vanish.
    # Seeding "cursor at bottom, saved" reconstructs the only state that actually
    # carries across a chunk boundary.
    stream.feed(f"\x1b[{RENDER_ROWS};1H\x1b[s")

    def drain() -> list[str]:
        # pop history rather than index into it: the deque is capped at `history`, so a
        # long cook would silently evict from the left and desync any counter we kept.
        rows = []
        while screen.history.top:
            row = screen.history.top.popleft()
            rows.append("".join(row[x].data for x in range(screen.columns)).rstrip())
        return rows

    out: list[str] = []

    def emit(rows: list[str], when: float) -> None:
        for r in rows:
            text = PROMPT_PREFIX.sub("", r).rstrip()
            if text:  # blank + prompt-only redraw rows carry nothing
                out.append(f"{fmt_stamp(when)}\t{text}")

    # `.idx` offsets count BYTES and `raw` is decoded text, so the segments are cut from
    # the bytes. Cut from the text, every `«»` in a spinner frame (two bytes, one char
    # each) moved later cuts two chars on: after a few hundred frames, a line typed at
    # 12:50 was stamped 12:35, the time of the last read before a quiet stretch. The
    # incremental decoder carries a character split across a cut into the next chunk.
    import codecs
    data = raw.encode("utf-8", "replace")
    utf8 = codecs.getincrementaldecoder("utf-8")("replace")
    segs = stamps or [(base, time.time())]
    for i, (off, when) in enumerate(segs):
        end = segs[i + 1][0] if i + 1 < len(segs) else base + len(data)
        chunk = utf8.decode(data[max(off - base, 0):max(end - base, 0)])
        if not chunk:
            continue
        stream.feed(chunk)
        emit(drain(), when)
    emit([r.rstrip() for r in screen.display], segs[-1][1])
    return out


def fmt_stamp(t: float) -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%S", time.localtime(t)) + f".{int(t % 1 * 1000):03d}"


PROMPT_PREFIX = re.compile(r"^(?:~[a-z][a-z0-9-]*:dojo[^ >]*> ?)+")  # strip leading prompt paint(s)


def pty_read(host: Host, ship: Ship, offset: int) -> tuple[int, int, list[tuple[int, float]], str]:
    # one `__pty-read`: (inode, size, [(offset, time)] index records, raw bytes past
    # `offset`). inode 0 means no `.pty` on the host — a daemon predating the tee, or a
    # ship never booted under one.
    out = eng(host, ship, "__pty-read", str(offset), check=False)
    head, _, body = out.partition("\n")
    parts = head.split()
    if len(parts) != 3:
        return (0, 0, [], "")
    ino, size, nrecs = (int(x) for x in parts)
    stamps: list[tuple[int, float]] = []
    for _ in range(nrecs):
        line, _, body = body.partition("\n")
        o, _, w = line.partition(" ")
        stamps.append((int(o), float(w)))
    return (ino, size, stamps, body)


def console_sync(host: Host, ship: Ship, rebuild: bool = False,
                 note: Callable[[str], None] | None = None) -> Path:
    # pull `.pty` past our watermark, cook it, append. Returns the cooked log's path.
    log, mark = console_paths(ship)
    note = note or (lambda m: sys.stderr.write(m + "\n"))
    log.parent.mkdir(parents=True, exist_ok=True)
    # The log and its watermark are ONE piece of state: the watermark says how much of
    # `.pty` the log already contains. Cooking from 0 while keeping the old log would
    # append a second copy of everything. So any time the watermark is missing or
    # unreadable, the log is meaningless too — truncate and re-derive rather than
    # duplicate. Cheap to do, and it is the whole point of "derived, not authoritative".
    inode, offset, have_mark = 0, 0, False
    if mark.exists() and not rebuild:
        try:
            inode, offset = (int(x) for x in mark.read_text().split())
            have_mark = True
        except ValueError:
            pass
    if rebuild or not have_mark:
        log.unlink(missing_ok=True)

    cur_ino, size, stamps, body = pty_read(host, ship, offset)
    if cur_ino == 0:
        raise RuntimeError(f"no console log for {ship.name}: no .pty beside its socket — "
                           "has it ever booted under admiral?")
    # a changed inode means `.pty` rotated under us: our offset indexes a file that is
    # now `.pty.1`, so it is meaningless. Restart from 0 rather than cook garbage — and
    # truncate, for the same reason as above: appending a fresh cook to the old log
    # duplicates it. (The rotated generation's lines are already in the log; what we lose
    # by not re-reading `.pty.1` is nothing.)
    if inode and cur_ino != inode:
        offset = 0
        log.unlink(missing_ok=True)
        cur_ino, size, stamps, body = pty_read(host, ship, 0)

    # a first cook with a big backlog: seed from the tail rather than hang (see
    # CONSOLE_SEED_MAX). Never on --rebuild — that is the command whose entire job is to
    # cook everything, however long it takes.
    if not rebuild and not have_mark and size > CONSOLE_SEED_MAX:
        seed = size - CONSOLE_SEED_MAX
        note(f"{ship.name}: console log seeded from the last "
             f"{CONSOLE_SEED_MAX // 1024}KB of {size // 1024}KB "
             f"({(size - CONSOLE_SEED_MAX) // 1024}KB of older output skipped — "
             f"`slog --rebuild` cooks all of it)")
        offset = seed
        cur_ino, size, stamps, body = pty_read(host, ship, seed)

    if not body:
        return log
    # Only cook up to the last newline: a chunk can split an escape sequence, and half a
    # `\x1b[6144;1H` cooks to visible garbage AND desyncs the next chunk. Leave the
    # remainder for the next sync, which will see it whole.
    #
    # This is why an incremental cook's stamps are accurate to a CHUNK BOUNDARY, not to
    # IDX_GAP: held-back bytes cook in the next chunk and inherit its time, so a line can
    # read late (measured: 6/185 lines, median 0s, max 9.2s). The text is unaffected —
    # `--rebuild` reproduces every line — and a rebuild sees the whole file at once, so
    # its stamps are the accurate ones. That is the right way round: `.pty` is the truth.
    cut = body.rfind("\n")
    if cut < 0:
        return log
    keep, body = body[cut + 1:], body[:cut + 1]
    cooked = cook_pty(body, stamps, offset)
    if cooked:
        with log.open("a") as f:
            f.write("\n".join(cooked) + "\n")
    mark.write_text(f"{cur_ino} {size - len(keep.encode('utf-8', 'replace'))}")
    return log


def capture_at(host: Host, ship: Ship, offset: int) -> tuple[int, str]:
    # raw (unrendered) capture of ring bytes past `offset` (a prior `total` watermark):
    # (current_total, raw_tail). Offset 0 is the whole ring. Raises when no daemon answers.
    if not host.ssh:
        return local_capture_at(ship, host, offset)
    out = eng(host, ship, "__capture-at", str(offset), check=False)
    head, sep, tail = out.partition("\n")
    try:
        return (int(head, 16), tail)
    except ValueError:
        raise NotRunning(f'ship "{ship.name}" daemon not running (no daemon at '
                           f'{sock_path(ship, host)})')


def ring_mark(host: Host, ship: Ship) -> int:
    # current total-bytes-written watermark. Asking past the end (max u64) returns an
    # empty tail + the live total — a cheap watermark probe.
    total, _ = capture_at(host, ship, (1 << 64) - 1)
    return total


def send_data(host: Host, ship: Ship, data: str) -> None:
    # inject raw bytes into the pty. Control bytes go literally: Ctrl-A = \x01,
    # Ctrl-K = \x0b, Enter = \r. Sent on the engine's stdin.
    #
    # A failed send RAISES. Swallowing it makes a dead socket look like a dojo that
    # took the keystrokes and refused the line — the driver then burns its whole
    # accept deadline and blames the line editor for a transport fault.
    if not host.ssh:
        if not sock_send(sock_path(ship, host), data.encode()):
            raise RuntimeError(f'ship "{ship.name}" daemon took no input '
                               f'(no daemon at {sock_path(ship, host)})')
        return
    eng(host, ship, "__send", input=data)


def clear_input(host: Host, ship: Ship) -> None:
    send_data(host, ship, "\x01\x0b")  # Ctrl-A Ctrl-K: home, then kill-to-end-of-line


def daemon_log_tail(host: Host, ship: Ship, n: int = 25) -> str:
    # last n lines of the daemon log (which holds the pty tail on shutdown). Used to
    # surface WHY a `run` failed — typically vere's own lock refusal.
    log = sock_path(ship, host) + ".log"
    try:
        if host.ssh:
            out = host.exec("tail", ["-n", str(n), log], check=False)
        else:
            out = "\n".join(open(log, errors="replace").read().splitlines()[-n:])
    except Exception:
        return ""
    return "\n".join(l for l in clean_pane(out).split("\n") if l.strip())


def daemon_status(host: Host, ship: Ship) -> tuple[int, int, str] | None:
    # (daemon_pid, child_pid, engine_version) if a daemon answers on the ship's
    # socket, else None. This is the AUTHORITATIVE liveness + the meaningful child PID:
    # the daemon owns the urbit child and reports it directly. engine_version is the
    # VERSION baked into the on-host tool copy that STARTED this daemon.
    if not host.ssh:
        return engine_ping(sock_path(ship, host))
    out = eng(host, ship, "__status", check=False).strip()
    if not out or not out.startswith("up"):
        return None
    parts = out.split()
    try:
        return (int(parts[1]), int(parts[2]), parts[3])
    except (IndexError, ValueError):
        return None


LATENCY_SINCE = (0, 2, 0)       # the first engine whose daemon has the latency proxy
LATENCY_STOP_SINCE = (0, 2, 1)  # the first that can stop it (C_LATENCY "stop")


def engine_has_latency(version: str | None, since: tuple[int, ...] = LATENCY_SINCE) -> bool:
    try:
        return tuple(int(x) for x in (version or "").split(".")) >= since
    except ValueError:
        return False


def latency_want(ship: Ship) -> str:
    # the proxy state (DelayProxy.state) this ship's config asks for: "none", or
    # "<listen> <target> <ms>"
    if not ship.latency:
        return "none"
    return f"{ship.latency_port} {ship.pier.port} {ship.latency}"


def daemon_latency(host: Host, ship: Ship, msg: str = "") -> str | None:
    # the daemon's latency proxy state after `msg` (see C_LATENCY), None when no daemon
    # answers. Ask only a daemon engine_has_latency: an older one ignores the frame.
    if not host.ssh:
        return sock_latency(sock_path(ship, host), msg)
    out = eng(host, ship, "__latency", *msg.split(), check=False).strip()
    return out or None


def latency_brief(state: str | None) -> str | None:
    # "1000ms :8080 -> :80", "off :8080 -> :80 (direct)", None when there is no proxy
    if not state or state == "none":
        return None
    if state.startswith("error"):
        return state
    try:
        listen, target, ms = (int(x) for x in state.split())
    except ValueError:
        return state
    return f"{ms}ms :{listen} -> :{target}" if ms else f"off :{listen} -> :{target} (direct)"


def latency_apply(host: Host, ship: Ship, msg: str | None = None) -> str:
    # put the daemon's proxy where the config says (or send `msg`): its brief, or raise
    # with the daemon's reason
    if msg is None:
        want = latency_want(ship)
        msg = "stop" if want == "none" else f"set {want}"
    got = daemon_latency(host, ship, msg)
    if got is None:
        raise RuntimeError("the daemon did not answer")
    if got.startswith("error"):
        raise RuntimeError(got.removeprefix("error").strip())
    return latency_brief(got) or "none"


def pier_exists(host: Host, ship: Ship) -> bool:
    d = pier_dir(ship, host)
    if not host.ssh:
        return os.path.isdir(d)
    try:
        host.exec("test", ["-d", d])
        return True
    except Exception:
        return False


def host_has_run(host: Host, run: str) -> bool:
    # is <pier>/.run there? Stat it on the SHIP's host (remote too), not the local
    # control machine.
    if not host.ssh:
        return os.path.exists(run)
    try:
        host.exec("test", ["-x", run])
        return True
    except Exception:
        return False


_has_tool: dict[tuple[str, str], bool] = {}  # (host, tool) -> on PATH; a host's PATH doesn't change mid-run


def host_has(host: Host, tool: str) -> bool:
    # is a tool on the host's PATH? lets us tell "probe found nothing" apart from
    # "probe tool missing" — the latter must never read as "pier free".
    key = (host.name, tool)
    if key not in _has_tool:
        _has_tool[key] = len(host.exec("which", [tool], check=False).strip()) > 0
    return _has_tool[key]


def host_mkdirp(host: Host, d: str) -> None:
    if not host.ssh:
        os.makedirs(d, exist_ok=True)
        return
    host.exec("mkdir", ["-p", d])


def rsync_dirs(src_host: Host, src_dir: str, dest_host: Host, dest_dir: str, flags: list[str],
               capture: bool = False) -> str:
    # rsync is a LOCAL tool that talks to the remote over ssh itself — so it never
    # routes through host.exec. The remote-ness lives in each path spec
    # (`target:dir`), plus `-e ssh` whenever either side is remote. rsync forbids
    # remote->remote, so callers keep at least one side local (doSync's src is the
    # local repo checkout).
    def q(h: Host, d: str) -> str:
        return f"{h.ssh}:{d}/" if h.ssh else f"{d}/"
    transport = [] if (not src_host.ssh and not dest_host.ssh) else ["-e", "ssh"]
    return local_exec("rsync", [*flags, *transport, q(src_host, src_dir), q(dest_host, dest_dir)],
                      inherit=not capture, check=not capture)


# ── pier liveness ─────────────────────────────────────────────────────────────
@dataclass
class HeldResult:
    held: bool
    holders: list[int]
    via: list[str]


def _to_pids(out: str) -> list[int]:
    res = []
    for l in out.strip().split("\n"):
        l = l.strip()
        try:
            n = int(l)
        except ValueError:
            continue
        if n > 0:
            res.append(n)
    return res


def pier_held(host: Host, ship: Ship) -> HeldResult:
    # AUTHORITATIVE "a live process is using this pier" — the gate against a
    # double-boot (two runtimes on one pier corrupts it forever), so it FAILS SAFE:
    # any positive signal => held, and a held result is always trustworthy.
    # existsSync(.vere.lock) is NOT enough (the lock survives a crash and its
    # contents aren't the live PID). Two path-anchored probes instead:
    #   lsof  — who holds the .vere.lock fd (immune to stale files)
    #   pgrep — the worker whose argv carries THIS pier's absolute path
    d = pier_dir(ship, host)
    lock = os.path.join(d, ".vere.lock")
    holders: set[int] = set()
    via: list[str] = []

    def add(out: str, tag: str) -> None:
        pids = _to_pids(out)
        if pids:
            holders.update(pids)
            via.append(tag)

    if not host.ssh:
        lock_present = os.path.isfile(lock)
    else:
        try:
            host.exec("test", ["-f", lock])
            lock_present = True
        except Exception:
            lock_present = False

    if lock_present and host_has(host, "lsof"):
        add(host.exec("lsof", ["-t", lock], check=False), "lsof")
    if host_has(host, "pgrep"):
        add(host.exec("pgrep", ["-f", f"work --snap-dir {d}"], check=False), "pgrep")
    return HeldResult(len(holders) > 0, sorted(holders), via)


# ── port reconciliation: who actually owns this pier ──────────────────────────
# One pier (one host + pier dir) can be listed in MORE THAN ONE admiral.toml. That
# is fine ONLY when every config agrees on the http port — they then drive the same
# daemon harmlessly. A config whose pier.port DISAGREES with the port the ship is
# actually running on has the wrong idea of the ship: it would attach/login/commit
# against a port nothing is bound to. Such a config is "misconfigured" and must not
# act on the ship (not even attach) — it shows as misconfigured in status instead.
def running_http_port(host: Host, pid: int) -> tuple[bool, int | None]:
    # The --http-port the LIVE urbit child was booted with, recovered from its argv on
    # the host — the authoritative bind port, independent of WHICH config started it.
    # (read_ok, port): read_ok is False only when the argv can't be read at all (no ps,
    # or the pid is already gone), so a caller never misreads "couldn't read" as "no
    # port"; port is None when the child was booted with no --http-port (vere default).
    # -ww: never truncate the argv (the pier path trails --http-port, so an 80-col cut
    # could otherwise drop it). Works on both BSD/macOS and Linux ps.
    out = host.exec("ps", ["-ww", "-o", "args=", "-p", str(pid)], check=False).strip()
    if not out:
        return (False, None)
    m = re.search(r"--http-port[ =]+(\d+)", out)
    return (True, int(m.group(1)) if m else None)


def misconfig_brief(ship: Ship, actual: int | None) -> str:
    # the status/info line for a running ship whose live port is not this config's
    return (f"running on port {shown_port(actual)}, not {shown_port(ship.pier.port)} "
            f"— another {CONFIG} owns this pier")


def misconfig_msg(ship: Ship, actual: int | None) -> str:
    return (
        f'ship "{ship.name}" is misconfigured: it is running on --http-port '
        f'{shown_port(actual)} but {CONFIG} says port {shown_port(ship.pier.port)}. This pier is '
        f"managed by another config (same pier, different port) — refusing to act on it. "
        f"Align this {CONFIG}'s pier.port, or leave the ship to the config that owns it."
    )


def assert_port_match(host: Host, ship: Ship, st: tuple[int, int, str | None]) -> None:
    # raise misconfig if the running child's live --http-port disagrees with this config.
    # Fails safe: only raises on a difference we can positively prove (the live port read).
    ok, actual = running_http_port(host, st[1])
    if ok and actual != ship.pier.port:
        raise RuntimeError(misconfig_msg(ship, actual))


def guard_port(host: Host, ship: Ship) -> None:
    # Refuse to act on a RUNNING ship whose live --http-port disagrees with this config.
    # A ship that isn't up has nothing to disagree with, so this is a no-op then.
    st = daemon_status(host, ship)
    if st is not None:
        assert_port_match(host, ship, st)


# ── text helpers ──────────────────────────────────────────────────────────────
def trim_blank(lines: list[str]) -> list[str]:
    s, e = 0, len(lines)
    while s < e and not lines[s].strip():
        s += 1
    while e > s and not lines[e - 1].strip():
        e -= 1
    return lines[s:e]


def tail_n(text: str, n: int) -> str:
    return "\n".join(text.split("\n")[-n:])


# ── presentation: one color primitive + one table renderer ───────────────────
_ANSI = {"red": 31, "green": 32, "yellow": 33, "white": 37, "gray": 90, "bold": 1}


def is_tty(stream: Any) -> bool:
    # color iff the stream is a terminal and NO_COLOR is unset (the env opt-out).
    return stream.isatty() and os.environ.get("NO_COLOR") is None


def paint(s: str, name: str, on: bool = True) -> str:
    return f"\x1b[{_ANSI[name]}m{s}\x1b[0m" if on else s


# shared status cells (status / info): tri-state mark, colored signal, verdict color.
def yn(b: Any) -> str:
    return "-" if b is None else ("✓" if b else "✗")


def sig(b: Any, on: bool) -> str:
    return yn(b) if (not on or b is None) else paint(yn(b), "green" if b else "red")


def verdict_color(s: str, on: bool) -> str:
    return paint(s, {"up": "green", "remote": "green", "partial": "yellow",
                     "no http": "gray"}.get(s, "red"), on)


def shown_port(p: int | None) -> str:
    return str(p) if p is not None else "(unset)"


# ── desk sync ─────────────────────────────────────────────────────────────────
def desk_src_dir(desk: Desk) -> str:
    # ALWAYS local — the desk source is this repo checkout, regardless of which box
    # the ship runs on; only the rsync destination is host-routed.
    return os.path.join(str(REPO), desk.src)


def _local_mounts(desk: Desk, cfg: Config) -> list[tuple[Ship, str, str]]:
    # (ship, pier, <pier>/<desk>) realpaths for every local ship. Remote piers are
    # skipped: the desk source is always a local path, so it can never be one of them.
    out = []
    for ship in cfg.ships:
        host = host_for(ship, cfg)
        if host.ssh or ship.pier is None:
            continue
        pier = os.path.realpath(os.path.expanduser(pier_dir(ship, host)))
        out.append((ship, pier, os.path.join(pier, desk.name)))
    return out


def mount_owner(desk: Desk, cfg: Config) -> Ship | None:
    # the ship whose mounted %desk dir IS the desk source — a checkout living in a pier
    # listed in this config. That ship's |commit reads it directly (an rsync would copy
    # it onto itself); every other ship rsyncs from it as usual.
    src = os.path.realpath(desk_src_dir(desk))
    owners = [ship for ship, _, mount in _local_mounts(desk, cfg) if mount == src]
    if len(owners) > 1:
        raise ConfigError(f'desk "{desk.name}": source {desk.src} is the %{desk.name} mount of '
                           f'{", ".join(s.name for s in owners)}; ships can\'t share a pier')
    return owners[0] if owners else None


def check_desk_srcs(cfg: Config) -> None:
    # a source inside a listed pier must be exactly that pier's %<desk> mount — anything
    # else (the pier root, another desk's mount, a subdir) would rsync one pier's files
    # over another ship's desk.
    for desk in cfg.desks:
        src = os.path.realpath(desk_src_dir(desk))
        for ship, pier, mount in _local_mounts(desk, cfg):
            if src != mount and os.path.commonpath([src, pier]) == pier:
                raise ConfigError(
                    f'{CONFIG}: desk "{desk.name}" src {desk.src} is inside {ship.name}\'s pier '
                    f'but isn\'t its %{desk.name} mount ({mount})')
        mount_owner(desk, cfg)


def sync_flags(ship: Ship, desk: Desk) -> list[str]:
    # honor .gitignore so a sync publishes exactly the tracked desk source — never
    # build output, deps, or editor cruft. Also drop every dotfile and dot-dir at any
    # depth (vere never ingests them, so copying one only costs the transfer — .git,
    # the script dir, a sibling desk living beside this one), and this control file
    # and its config: infra, not desk source. --delete prunes stale dest files.
    # --checksum compares content, not rsync's default size+mtime quick check: a
    # rebuild can rewrite a file to the same size (lodge-ui's index.html only swaps
    # hashed asset names), and with a matching mtime the quick check skips it.
    # The ship's exclude list for this desk hides paths on the sending side alone (-s),
    # so --delete still prunes them from a mount that already has them; an --exclude
    # would protect them there. Anchored at the desk root, ahead of every other rule.
    return ["-avL", "--checksum", "--delete",
            *(f"--filter=-s /{p}" for p in ship.exclude.get(desk.name, [])),
            "--filter=:- .gitignore", "--exclude=.*",
            *(f"--exclude={n}" for n in CONFIG_NAMES), f"--exclude={CLI}"]


def self_mounted(ship: Ship, desk: Desk, cfg: Config) -> bool:
    owner = mount_owner(desk, cfg)
    return bool(owner and owner.name == ship.name)


def do_sync(ship: Ship, desk: Desk, cfg: Config) -> None:
    host = host_for(ship, cfg)
    dest_dir = os.path.join(pier_dir(ship, host), desk.name)
    src = desk.src
    src_dir = desk_src_dir(desk)
    if not os.path.isdir(src_dir):
        raise ConfigError(f'desk "{desk.name}": source directory not found: {src_dir}')
    if self_mounted(ship, desk, cfg):
        sys.stderr.write(f"{src} is {ship.name}'s %{desk.name} mount; no sync\n")
        return
    host_mkdirp(host, dest_dir)
    sys.stderr.write(f"Syncing {src} -> {dest_dir if not host.ssh else host.ssh + ':' + dest_dir}...\n")
    rsync_dirs(LOCAL, src_dir, host, dest_dir, sync_flags(ship, desk))


def pending_deletes(ship: Ship, desk: Desk, cfg: Config) -> list[str]:
    # the files a sync would delete from the ship's mount: a dry run of do_sync's rsync.
    host = host_for(ship, cfg)
    if self_mounted(ship, desk, cfg) or not os.path.exists(desk_src_dir(desk)):
        return []
    dest_dir = os.path.join(pier_dir(ship, host), desk.name)
    out = rsync_dirs(LOCAL, desk_src_dir(desk), host, dest_dir, ["-n", "-i", *sync_flags(ship, desk)],
                     capture=True)
    return [l.split(None, 1)[1] for l in out.splitlines() if l.startswith("*deleting")]


# ── dojo driver: drive one dojo pane (host-routed) ────────────────────────────
DOJO_INPUT_MAX = 1000  # the pty drops a line's keystrokes past byte 1023 (measured)
DOJO_OUTPUT_MAX = 400  # transcript lines `dojo` prints; slog keeps every one
DOJO_RENDER_MAX = 512 * 1024  # transcript bytes pyte renders; the rest is regex-cleaned

# The glyph after `:dojo` on the input row says what the dojo is doing:
#
#   ~zod:dojo>               idle — or running a thread, painted identically
#   ~zod:dojo<               an open entry: a heredoc, an unclosed rune
#   ~zod:dojo: nuke? (y/N)   a generator asking a question
#
# and a pane that repaints nothing at all is arvo mid-event, keystrokes queued behind it.
PROMPT_ROW = re.compile(r"^~[a-z][a-z0-9-]*:dojo[^ <>:]*(>|<|: )(.*)$")
ASK_ROW = re.compile(r"^~[a-z][a-z0-9-]*:dojo[^ <>:]*: ")
YES_NO = re.compile(r"\((?:y/N|Y/n|y/n)\)")
BACKSPACE = "\x7f"  # backs out of an open entry, cancels a question, aborts a thread
INTERRUPT = "\x03"  # interrupts an arvo event mid-computation; a thread ignores it
# vere redoes an interrupted behn wake once, silently; a second interrupt of it logs
# "behn: timer failed; queue blocked" and exits vere. A mute dojo is often a gall
# agent's wake, not ours, so admiral never sends INTERRUPT unless the run asked for it
# (--interrupt), and then at most once per ship per run.
_interrupted: set[str] = set()
_interrupted_lock = threading.Lock()
SPINNER = re.compile(r"[|/\\-]\x08")  # vere paints this while an event computes
# one frame of vere's spinner, labeled with the vane that is working or not: `/«behn»`
# then a backspace over each character. Frames land after the prompt on its row, and
# a busy ship paints one every 250 ms, so neither the prompt's text nor the ring's
# growth means anything until they are taken out.
SPIN_FRAME = re.compile(r"[|/\\-](?:«[^»\s]{1,16}»)?\x08+")


def unspin(raw: str) -> str:
    # `raw` with every spinner frame taken out
    return SPIN_FRAME.sub("", raw)


# a move to column 1 then erase-line: the row is repainted in place. Vere does this
# after a spinner frame, with no line feed, measured as
#   `~zod:dojo> ` ESC[u ESC[39;29H ESC[s `|«behn»` BS*7 ESC[39;1H ESC[K `~zod:dojo> `
# A regex strip drops both sequences and joins the two paints into one row that reads
# as a prompt with text after it, so a line break goes where the row restarts.
REPAINT = re.compile(r"\x1b\[\d*(?:;1?)?H\x1b\[[02]?K")


def unrepaint(raw: str) -> str:
    # `raw` with every in-place row repaint turned into a line break
    return REPAINT.sub("\n", raw)


def check_dojo_input(command: str) -> None:
    # refuse what the dojo cannot take as one typed line, before a keystroke is sent.
    if "\n" in command or "\r" in command:
        raise Refused(
            "dojo input has a newline. The dojo reads one line: the first part runs and\n"
            "the rest types into whatever that left open. Put multi-line source in a desk\n"
            "file and read it from there.")
    if len(command) > DOJO_INPUT_MAX:
        raise Refused(
            f"dojo input is {len(command)} chars; admiral types at most {DOJO_INPUT_MAX} "
            f"(the terminal drops\nkeystrokes past 1023). Split it across dojo variables, "
            f"one call each\n(=a \"...\"  =b \"...\"  then (weld a b)), or put it in a desk file.")


def prompt_state(raw: str) -> tuple[str, str] | None:
    # the last prompt painted in `raw`: ("idle" | "open" | "ask", the text after it).
    for line in reversed(_regex_clean(unrepaint(unspin(raw))).split("\n")):
        m = PROMPT_ROW.match(line.strip())
        if m:
            return ({">": "idle", "<": "open", ": ": "ask"}[m.group(1)], m.group(2))
    return None


def row_bare(state: tuple[str, str] | None) -> bool:
    # a prompt_state result that is an idle prompt with nothing typed after it
    return bool(state) and state[0] == "idle" and not state[1].strip()


def dojo_prompt(host: Host, ship: Ship) -> tuple[str, str] | None:
    # empty the input row and read the prompt the dojo shows after. What the two keys
    # print, measured:
    #
    #   row holds text   Ctrl-A moves the cursor home (a long line repaints, text and
    #                    all), then Ctrl-K repaints the prompt bare
    #   row empty        Ctrl-A prints nothing, Ctrl-K bells: nothing to kill
    #
    # So a bell with no prompt painted is a row seen empty, in the mode the last prompt
    # before it showed. An idle prompt still holding text is Ctrl-A's repaint, or vere
    # repainting the row under a spinner, and the read goes on to Ctrl-K's. When that
    # never comes within a second the keys are queued behind an arvo event: the text
    # still on the row is returned, or None when nothing was painted at all.
    mark = ring_mark(host, ship)
    clear_input(host, ship)
    end = time.monotonic() + 1.0
    held = None
    while time.monotonic() < end:
        time.sleep(0.08)
        _, raw = capture_at(host, ship, mark)
        state = prompt_state(raw)
        if state is None and BELL in raw:
            _, tail = capture_at(host, ship, max(0, mark - 8192))
            before = prompt_state(tail)
            return before if before and before[0] != "idle" else ("idle", "")
        if state and (state[0] != "idle" or row_bare(state)):
            return state
        held = state
    return held


def dojo_clear(host: Host, ship: Ship, log: Callable[[str], None]) -> None:
    # the way out of a drive: leave the input row empty for whoever types next. A
    # command that bails keeps its text on the row (the Enter's event rolled back, the
    # line with it), and so does a line the editor refused; the next keystrokes, a
    # person's at `attach` included, land on the end of it. Never raises: it runs under
    # whatever the drive is already raising, and says so when it cannot see the row empty.
    try:
        state = dojo_prompt(host, ship)
    except Exception as e:
        log(f"could not clear the dojo's input row: {e}")
        return
    if row_bare(state) or (state and state[0] != "idle"):
        return
    reads = f"still reads {state[1].strip()!r}" if state else "did not answer"
    log(f"the dojo's input row {reads}: the ship is computing an event, and the keys "
        f"that clear the row are typed and queued behind it")


def dojo_probe(host: Host, ship: Ship, total: int) -> tuple[str, int, str]:
    # type PROBE and read the reaction past `total` as a pair:
    #
    #   idle   a bell and no busy notice
    #   busy   "dojo: busy" — a thread is running
    #   mute   neither — arvo is computing and the key is queued
    #
    # The bell alone is not enough: a dojo mid-thread bells at the refused byte too and
    # prints its busy notice out of the same event, measured as
    #   `~zod:dojo> )` … \x07 … `dojo: busy (press backspace to abort)`
    # inside one 400ms window. Returns (verdict, total after, reaction bytes).
    send_data(host, ship, PROBE)
    start = time.monotonic()
    ptotal, reaction = total, ""
    while time.monotonic() < start + 1.0:
        time.sleep(0.06)
        ptotal, praw = capture_at(host, ship, total)
        if praw:
            reaction = praw
            break
    if reaction:
        # ONE settle read, not a poll: the bell and the notice come out of the same arvo
        # event a few ms apart, so the only risk is a capture landing mid-burst.
        time.sleep(0.25)
        ptotal, reaction = capture_at(host, ship, total)
    if "dojo: busy" in reaction:
        return ("busy", ptotal, reaction)
    if BELL in reaction:
        return ("idle", ptotal, reaction)
    return ("mute", ptotal, reaction)


REPROBE_QUIET = 5.0  # seconds of a ring printing nothing, spinner frames included,
# before the drive probes a prompt it does not read as bare (see the completion loop)
REPROBE_EVERY = 30.0  # seconds between probes however the pane reads: a misread on a
# ring that never goes silent costs at most this, never the whole -t


def prompt_row(state: tuple[str, str] | None) -> str:
    # a prompt_state result as a log phrase
    if not state:
        return "no prompt"
    kind, text = state
    return f"{kind}, holding {text.strip()!r}" if text.strip() else f"{kind}, bare"


def waiting_why(verdict: str, verdict_age: float, silent_for: float,
                state: tuple[str, str] | None) -> str:
    # the "still waiting" line's reason: the last probe and how old it is, then what the
    # pane shows now. A verdict is a moment, so it is never repeated as the present.
    probe = f"a probe {int(verdict_age)}s ago read {verdict}" if verdict else "no probe yet"
    if silent_for < 1.0:
        now = "the ship is printing or computing"
    else:
        now = f"silent {int(silent_for)}s, prompt {prompt_row(state)}"
    return f"{probe}; {now}"


def still_computing(ship: Ship, secs: float, interrupted: bool) -> str:
    # why a drive gave up on a mute dojo, and where to look
    slog = f"`{INVOKE} {ship.name} slog` shows what it's doing."
    if interrupted:
        return (f"the ship is still computing an event after {int(secs)}s; admiral "
                f"interrupted it once and will not again this run.\n{slog}")
    return (f"the ship is still computing an event after {int(secs)}s; it was not "
            f"interrupted.\n{slog} Wait for it, or give a longer -t. --interrupt sends one "
            f"Ctrl-C,\nfor a ship truly stuck in your own command; a second interrupt of a "
            f"timer event exits vere.")


def dojo_interrupt(host: Host, ship: Ship) -> bool:
    # send the run's one INTERRUPT to this ship; False when it was already spent. An
    # interrupted command comes back as text on the input row, so empty the row after.
    with _interrupted_lock:
        if ship.name in _interrupted:
            return False
        _interrupted.add(ship.name)
    send_data(host, ship, INTERRUPT)
    time.sleep(0.8)
    clear_input(host, ship)
    return True


def dojo_abort(host: Host, ship: Ship) -> None:
    # abort the thread the dojo is running: backspace, then empty the input row
    send_data(host, ship, BACKSPACE)
    time.sleep(0.8)
    clear_input(host, ship)


def dojo_settle(host: Host, ship: Ship, until: float, budget: float,
                log: Callable[[str], None], interrupt: bool = False) -> None:
    # wait for the dojo to go idle. Past `until`:
    #
    #   busy   a thread: abort it with backspace, at most twice
    #   mute   arvo computing an event, often not ours: raise, never interrupt,
    #          unless `interrupt` and this ship's one interrupt is unspent
    aborts, interrupted = 0, False
    while True:
        verdict, _, _ = dojo_probe(host, ship, ring_mark(host, ship))
        if verdict == "idle":
            return
        if time.monotonic() >= until:
            if verdict == "mute":
                if interrupt and not interrupted and dojo_interrupt(host, ship):
                    log("interrupted an event still computing in the dojo (--interrupt)")
                    interrupted = True
                    until = time.monotonic() + 5
                    continue
                raise RuntimeError(still_computing(ship, budget, ship.name in _interrupted))
            if aborts == 2:
                raise RuntimeError("the dojo is still running a thread after two aborts; "
                                   f"`{INVOKE} {ship.name} slog -n 40` shows what it is doing")
            log("aborted a running thread left in the dojo")
            dojo_abort(host, ship)
            aborts += 1
            until = time.monotonic() + 5
            continue
        time.sleep(0.5)


def dojo_ready(host: Host, ship: Ship, wait: float, log: Callable[[str], None],
               interrupt: bool = False) -> None:
    # bring the dojo to an empty idle prompt, whatever the last driver left there:
    #
    #   open   a continuation entry: backspace backs out one level
    #   ask    a generator's question: backspace cancels it
    #   None   arvo mid-event: wait up to `wait`, then fail (see dojo_settle)
    #
    # A thread still running paints the idle prompt; the accept loop meets it as a busy
    # notice and settles it there.
    until = time.monotonic() + wait
    for _ in range(10):
        state = dojo_prompt(host, ship)
        if state is None:
            dojo_settle(host, ship, until, wait, log, interrupt)
            continue
        mode, text = state
        if mode == "idle":
            return
        log("backed out of an open dojo entry" if mode == "open"
            else f"cancelled a dojo question nobody answered: {text.strip()}")
        send_data(host, ship, BACKSPACE)
        time.sleep(0.3)
    raise RuntimeError("the dojo would not come back to an empty prompt; "
                       f"`{INVOKE} {ship.name} slog -n 40` shows what it is doing")


def dojo_reject_report(command: str, painted: str, pane: str) -> str:
    # The dojo never committed the command. Say so in the terms the caller can act on:
    # WHAT was sent, what the dojo actually took, and where the two diverge.
    if painted and painted != command:
        where = f"char {len(painted) + 1}"
        detail = (f"ABORT: dojo rejected input at {where} (the dojo's line editor parses as\n"
                  f"you type and drops keystrokes it cannot parse)\n"
                  f"  sent: {command}\n"
                  f"  echo: {painted}\n"
                  f"        {' ' * len(painted)}^ dropped here")
    else:
        detail = (f"ABORT: dojo never committed the command (no `> ` echo came back)\n"
                  f"  sent: {command}\n"
                  f"a syntax error the line editor refuses will do this, as will a dojo\n"
                  f"that stopped accepting input.")
    if re.search(r"/[^\s]*_", command):
        detail += ("\na `_` inside a path literal does not parse in the dojo; build the path "
                   "from a cord:\n  (stab '/lib/a_b/hoon')")
    return detail + "\nthe command did NOT run.\n" + pane


PROBE = ")"  # a keystroke the dojo's parser rejects at any empty prompt. It is how the
# driver asks a question the pane cannot answer (a thread mid-run repaints a bare prompt
# byte-identical to idle): see dojo_probe.
BELL = "\x07"

DOJO_NOISE = re.compile(r"^(dojo: busy \(press backspace to abort\)|interrupt|"
                        r"%dy-no-prompt|\)+|[|/\\-])$")


def render_transcript(raw: str) -> str:
    # a huge transcript renders its head and regex-cleans the rest (see RENDER_COLS)
    if len(raw) <= DOJO_RENDER_MAX:
        return clean_pane(raw)
    return clean_pane(raw[:DOJO_RENDER_MAX]) + "\n" + _regex_clean(raw[DOJO_RENDER_MAX:])


def truncate_output(text: str, ship: Ship) -> str:
    lines = text.split("\n")
    if len(lines) <= DOJO_OUTPUT_MAX:
        return text
    more = len(lines) - DOJO_OUTPUT_MAX
    return "\n".join(lines[:DOJO_OUTPUT_MAX] +
                     [f"({more} more lines — `{INVOKE} {ship.name} slog` has them all)"])


def dojo_one(ship: Ship, command: str, cfg: Config, *, timeout: int = T_DOJO,
             desk: Desk | None = None, log: Callable[[str], None] | None = None,
             yes: bool = False, interrupt: bool = False) -> str:
    # Sentinel-free dojo drive. The daemon ring records every pty byte and capture_at
    # hands back (total, tail-past-watermark) — so a watermark taken just before the
    # command bounds this command's ENTIRE transcript, sync ~& included.
    #
    #   ready    dojo_ready empties the row and backs out of whatever the last driver
    #            left: an open entry, a question, a thread. An event still computing
    #            is waited out, never interrupted unless `interrupt` (see INTERRUPT).
    #   accept   the dojo commits a line by echoing `> <command>` into scrollback. A
    #            busy notice means a thread was running: settle it, type the line again.
    #   reject   "dojo: failed to process input", or the whole line painted on a quiet
    #            prompt row with no echo behind it.
    #   done     bare prompt + quiet ring, CONFIRMED by the probe. On a chatty ship the
    #            ring is never quiet, so the probe also fires every 3s. A ring silent for
    #            REPROBE_QUIET, or REPROBE_EVERY since the last probe, is probed whatever
    #            its prompt reads: the probe decides, the scrape only hurries it.
    #
    # A thread is never left behind: a timeout or Ctrl-C aborts it before raising, and a
    # question the command asks is answered (--yes) or cancelled. An event still
    # computing is left to finish, unless `interrupt`.
    #
    # Text is never left behind either: every way out ends on an empty input row (see
    # dojo_clear). A drive that ends OK has seen it empty in its last probe's reaction
    # and types nothing more.
    check_dojo_input(command)
    host = host_for(ship, cfg)
    if log is None:
        log = lambda m: sys.stderr.write(m + "\n")
    if daemon_status(host, ship) is None:
        raise NotRunning(f'ship "{ship.name}" daemon not running — `{INVOKE} {ship.name} run` first')
    guard_port(host, ship)  # don't drive a pier this config has the wrong port for

    # rsync the desk source while the dojo settles; joined before |commit needs the
    # files on disk.
    sync_err: list[Exception] = []
    sync_thread = None
    if desk:
        def _do_sync() -> None:
            try:
                do_sync(ship, desk, cfg)
            except Exception as e:
                sync_err.append(e)
        sync_thread = threading.Thread(target=_do_sync)
        sync_thread.start()

    try:
        dojo_ready(host, ship, timeout, log, interrupt)
    finally:
        if sync_thread is not None:
            sync_thread.join()
    if sync_err:
        raise sync_err[0]

    mark = ring_mark(host, ship)
    send_data(host, ship, command + "\r")
    echo = f"> {command}"
    busy_from = 0  # index into `raw` past which a "dojo: busy" notice answers OUR send
    accepted, raw = False, ""
    left_bare = False  # the last probe's reaction showed the input row empty
    try:
        # accept loop: cheap regex-cleaned reads, no pyte. The commit echo is durable
        # (scrollback), so a substring scan of the watermarked tail finds it.
        t_send = time.monotonic()
        last_total, last_change = -1, t_send
        deadline = t_send + max(8, timeout)
        painted, resends = "", 0
        while time.monotonic() < deadline:
            total, raw = capture_at(host, ship, mark)
            now = time.monotonic()
            if total != last_total:
                last_total, last_change = total, now
            rows = [PROMPT_PREFIX.sub("", l).rstrip() for l in _regex_clean(SPINNER.sub("", raw)).split("\n")]
            if any(r == echo for r in rows):
                accepted = True
                break
            for r in rows:
                bare = r[2:] if r.startswith("> ") else r
                if bare and command.startswith(bare) and len(bare) > len(painted):
                    painted = bare
            if SPINNER.search(raw) and painted in ("", command):
                # a pure computation runs inside the Enter's own event and paints and
                # echoes only when it finishes. The spinner behind a full paint, or behind
                # no paint at all (the line arrived as one batch), is that event. Behind a
                # PARTIAL paint it is a slow keystroke, and the line is not in yet.
                accepted = True
                break
            if any(r == "dojo: failed to process input" for r in rows):
                raise RuntimeError(
                    "ABORT: dojo refused the line (dojo: failed to process input)\n"
                    f"  sent: {command}\n"
                    "the line parsed as keystrokes but the dojo would not run it.\n"
                    "the command did NOT run.\n" + tail_n(clean_pane(raw), 20))
            quiet = now - last_change
            if "dojo: busy" in raw[busy_from:]:
                # a thread was running when the line arrived, and the dojo drops input
                # typed during one. Wait it out (aborting it past the timeout), then type
                # the line again. Scan only PAST busy_from: a notice provoked by an
                # earlier send stays in the transcript, and a sticky predicate would
                # land the command two or three times.
                if resends == 3:
                    break
                dojo_settle(host, ship, t_send + timeout, timeout, log, interrupt)
                clear_input(host, ship)
                # the transcript restarts at the resend: what the settle printed (an
                # aborted thread's `! cancel`) was never this command's output
                mark, busy_from = ring_mark(host, ship), 0
                send_data(host, ship, command + "\r")
                resends += 1
                painted, last_change = "", time.monotonic()
                deadline = last_change + max(8, timeout)
            elif quiet >= 1.0 and now - t_send >= 1.2 and painted and (
                    painted == command or BELL in raw):
                # the line painted in full (or the editor belled) on a quiet ring with no
                # commit echo: refused. Keystrokes and the Enter travel the same queue in
                # order, so text that has been ECHOED was echoed by an arvo that already
                # processed the Enter. A PARTIAL paint with no bell is arvo still working
                # through the keystrokes — waiting on it is not a refusal.
                raise Refused(dojo_reject_report(command, painted, tail_n(clean_pane(raw), 20)))
            time.sleep(0.08)
        if not accepted:
            raise Refused(dojo_reject_report(command, painted, tail_n(clean_pane(raw), 20)))

        # the command only starts RUNNING here, so it gets the whole timeout.
        deadline = time.monotonic() + timeout

        def emit(text: str) -> str:
            # everything past the watermark is this command's transcript; drop only what
            # the drive itself put there. Input-row paints of the command (whole or
            # partial, from typing and resends) can only sit BEFORE the commit echo —
            # after it, an identical row is real output (`[1 2 3]` prints itself).
            stripped = [PROMPT_PREFIX.sub("", l).rstrip() for l in text.split("\n")]
            echo_i = next((i for i, s in enumerate(stripped) if s == echo), -1)
            out = []
            for i, s in enumerate(stripped):
                if not s or s == echo or DOJO_NOISE.match(s) or ASK_ROW.match(s):
                    continue
                if i < echo_i and command.startswith(s):
                    continue
                out.append(s)
            return "\n".join(trim_blank(out))

        # completion loop: on bare prompt + quiet (or every 3s on a chatty ship), probe
        # to confirm the dojo is idle. Quiet is measured without spinner frames: a ship
        # whose vanes keep painting one would otherwise never be quiet.
        #
        # The bare prompt is a screen-scrape, and a scrape can be wrong: a repaint
        # nobody had measured once left a prompt that read as holding text, and the
        # drive sat 15 minutes on a dojo idle since second 14. So a ring that has
        # printed nothing at all, spinner frames included, for REPROBE_QUIET is probed
        # whatever its prompt row reads. A ship mid-event paints a frame every 250 ms;
        # a silent one is waiting on input, and the probe asks whether that is us.
        # A ring that never goes silent (an agent's spinner, ames chatter) is probed
        # every REPROBE_EVERY all the same. A probe typed mid-event is harmless: the key
        # queues, and the dojo bells it away once the event ends.
        last_probe, asked_from = 0.0, 0
        loop_start = time.monotonic()
        last_seen, waiting, last_verdict = len(unspin(raw)), time.monotonic(), ""
        last_total, last_any, verdict_at = total, time.monotonic(), 0.0
        while time.monotonic() < deadline:
            total, raw = capture_at(host, ship, mark)
            now = time.monotonic()
            seen = len(unspin(raw))
            if seen != last_seen:
                last_seen, last_change = seen, now
            if total != last_total:
                last_total, last_any = total, now
            if now - waiting >= 60:
                # a long wait says so, so a stuck one is visible before -t runs out. The
                # verdict is dated: one from minutes ago is history, not the dojo now.
                waiting = now
                log(f"still waiting on the dojo after {int(now - t_send)}s: "
                    + waiting_why(last_verdict, now - verdict_at, now - last_any,
                                  prompt_state(raw[-8192:])))
            tail = raw[max(asked_from, len(raw) - 8192):]
            state = prompt_state(tail)
            ask = state
            if state and state[0] == "open" and now - last_change >= 0.3:
                # the line parsed but never closed: a heredoc, an unclosed rune. The dojo
                # waits for input that is not coming, so back out and say so.
                send_data(host, ship, BACKSPACE)
                time.sleep(0.3)
                raise RuntimeError("ABORT: the command left an open entry (an unclosed heredoc "
                                   "or rune); admiral backed out of it.\nthe command did NOT run.")
            if ask and ask[0] == "ask" and now - last_change >= 0.3:
                question = ask[1].strip()
                if yes and YES_NO.search(question):
                    log(f"answered y: {question}")
                    asked_from = len(raw)  # the answered row is history now
                    send_data(host, ship, "y\r")
                    last_change = time.monotonic()
                    continue
                send_data(host, ship, BACKSPACE)
                time.sleep(0.3)
                hint = ("pass --yes to answer y, or give the generator =hard &\n"
                        "  (|nuke %app, =hard &)" if YES_NO.search(question) else
                        f"it wants typed input; answer it from `{INVOKE} {ship.name} attach`")
                raise RuntimeError(f"ABORT: the command asked a question and admiral cancelled it:\n"
                                   f"  {question}\n{hint}\n"
                                   + render_transcript(raw).rstrip())
            # the last prompt painted, not the last row: an app that ~&-prints on every
            # event paints its junk BELOW the live prompt.
            state = prompt_state(raw[-8192:])
            prompt_bare = row_bare(state)
            grace = 1.5 if ">=" in raw else 0.25  # effects can trail a poke ack
            quiet_enough = now - last_change >= grace
            silent = now - last_any >= REPROBE_QUIET and now - last_probe >= REPROBE_QUIET
            overdue = now - max(last_probe, loop_start) >= REPROBE_EVERY
            if (prompt_bare and (quiet_enough or now - last_probe >= 3.0)
                    and now - last_probe >= 0.8) or silent or overdue:
                verdict, ptotal, reaction = dojo_probe(host, ship, total)
                last_probe = verdict_at = time.monotonic()
                if verdict == "idle":
                    # `raw` is exactly [mark, total) and `reaction` exactly [total, ptotal),
                    # so their concatenation is the whole transcript as of now.
                    if not prompt_bare:
                        log(f"the prompt row read {prompt_row(state)}, but a probe found "
                            f"the dojo idle")
                    # the dojo answers the probe by repainting the prompt without it,
                    # so the reaction ends on the row as it stands
                    left_bare = row_bare(prompt_state(reaction))
                    log("OK")
                    return emit(render_transcript(raw + reaction))
                # busy, mute, or somebody else's output — not done; re-arm the quiet window.
                last_verdict = verdict
                last_seen, last_change = len(unspin(raw + reaction)), time.monotonic()
            time.sleep(0.1)
        # a timeout is a timeout, whatever the last probe reads: an idle dojo here
        # means the drive missed the end, and when is unknown, so the command's result
        # is not vouched for. The probe only says which failure it was.
        verdict, _, _ = dojo_probe(host, ship, ring_mark(host, ship))
        transcript = tail_n(render_transcript(raw), 30)
        if verdict == "mute":
            if interrupt and dojo_interrupt(host, ship):
                raise Timeout(f"TIMEOUT after {timeout}s — interrupted the command "
                                   f"(--interrupt)\n" + transcript)
            raise Timeout(f"TIMEOUT: {still_computing(ship, timeout, ship.name in _interrupted)}\n"
                               + transcript)
        if verdict == "busy":
            dojo_abort(host, ship)
        missed = (f"the dojo is idle now, so admiral missed the command's end: its prompt "
                  f"read {prompt_row(prompt_state(raw[-8192:]))}.\nCheck the result by hand; "
                  f"this is an admiral bug worth reporting with the slog.\n")
        raise Timeout(f"TIMEOUT after {timeout}s"
                           + (" — aborted the command" if verdict == "busy" else "") + "\n"
                           + (missed if verdict == "idle" else "") + transcript)
    except KeyboardInterrupt:
        # Ctrl-C or SIGTERM: leave the dojo as we found it. A thread still running is
        # aborted; a line typed but not taken is wiped off the row on the way out. An
        # event still computing is left to finish, unless --interrupt.
        if not accepted:
            raise
        if not SPINNER.search(raw[-256:]):
            dojo_abort(host, ship)
        elif interrupt and dojo_interrupt(host, ship):
            log("interrupted the command's event (--interrupt)")
        else:
            log(f"the command's event is still computing; it was not interrupted. "
                f"`{INVOKE} {ship.name} slog` shows it")
        raise
    finally:
        if not left_bare:
            dojo_clear(host, ship, log)


def fetch_code(ship: Ship, cfg: Config, log: Callable[[str], None] | None = None) -> str:
    # read +code (changes only on `|code %reset`). Returns the config override when
    # set (no dojo round-trip), else reads it live from the dojo.
    if ship.code:
        return ship.code
    if ship.pier is None:
        raise NoPierError(f'ship "{ship.name}" has no code in {CONFIG}, and no pier to read it from')
    out = dojo_one(ship, "+code", cfg, log=log)
    m = re.search(r"[a-z]{6}(-[a-z]{6}){3}", out)
    if not m:
        raise RuntimeError(f"+code returned no access key (got: {out!r})")
    return m.group(0)


# ── on_ship: every command but status acts on the one ship it names ──────────
def on_ship(a: Parsed, fn: Callable[[Ship, Host, Callable[[str], None]], str | None]) -> None:
    # run fn against the named ship: its progress log goes to stderr as it happens, what
    # it returns to stdout. A failure raises to main, which prints it and exits 1.
    ship = resolve_ship(a.selector, a.cfg)
    out = fn(ship, host_for(ship, a.cfg), lambda m: sys.stderr.write(m + "\n"))
    if out:
        sys.stdout.write(out.rstrip("\n") + "\n")


# ── probes: read a ship's actual state (read-only) ────────────────────────────
@dataclass
class ShipState:
    ship: str
    host: str
    daemon: bool                     # the pty-holder daemon answers + owns the urbit child
    pane: bool
    dojo: bool                       # last pane line is a dojo prompt (cheap liveness)
    pier: bool
    holders: list[int]               # the urbit child PID the daemon reports (the pier holder)
    verdict: str
    responsive: bool | None = None   # single-ship status only: (add 2 2) round-trips
    http: bool | None = None         # the ship's "http" origin /~/login is reachable
    misconfigured: bool = False      # live --http-port disagrees with this config's pier.port
    running_port: int | None = None  # the --http-port the ship is ACTUALLY running on
    version: str | None = None       # engine VERSION baked into the daemon; None when down
    latency: str | None = None       # the latency proxy's brief; None when it has none


def probe_ship(ship: Ship, cfg: Config, host: Host, probe: bool = False) -> ShipState:
    # one engine round trip for liveness, one for the pane. The daemon's status is
    # authoritative: it owns the urbit child, so "held" + the holder PID come free —
    # no lsof/pgrep guessing, no stale-lockfile ambiguity.
    if ship.pier is None:
        # nothing of ours runs it: all there is to probe is its http origin
        http = web_reachable(ship)
        verdict = {True: "remote", False: "unreachable", None: "no http"}[http]
        return ShipState(ship.name, host.name, False, False, False, False, [], verdict, http=http)
    st = daemon_status(host, ship)
    daemon_up = st is not None
    holders = [st[1]] if st else []

    # is this config the rightful owner of the running pier? (only meaningful when up —
    # a down ship has no live port to disagree with). See guard_port / misconfig_msg.
    misconfigured = False
    running_port: int | None = None
    if daemon_up:
        ok, running_port = running_http_port(host, st[1])
        misconfigured = ok and running_port != ship.pier.port

    pane_text = capture_pane(host, ship, PROBE_TAIL) if daemon_up else ""
    pane = len(pane_text.strip()) > 0
    nonblank = [l for l in pane_text.split("\n") if l.strip()]
    last = nonblank[-1] if nonblank else ""
    dojo = bool(PROMPT_ROW.match(last.strip()))
    pier = pier_exists(host, ship)

    responsive: bool | None = None
    if probe and dojo:
        try:
            responsive = dojo_one(ship, "(add 2 2)", cfg).strip() == "4"
        except Exception:
            responsive = False
    # http check from the local machine (a public origin resolves the same
    # everywhere). None when no "http" is set — no localhost assumption.
    http = web_reachable(ship)

    if not daemon_up:
        verdict = "down"
    elif misconfigured:
        verdict = "misconfigured"    # running, but on a port this config doesn't expect
    elif not dojo:
        verdict = "partial"          # daemon up but no dojo prompt (booting/wedged)
    elif probe and responsive is not True:
        verdict = "partial"
    elif http is False:
        verdict = "partial"
    else:
        verdict = "up"
    # here the daemon owns the urbit child, so "daemon up" IS "pier
    # held" — holders carries the child PID for display.
    latency = None
    if st and engine_has_latency(st[2]):
        try:
            latency = latency_brief(daemon_latency(host, ship))
        except Exception:
            latency = None
    return ShipState(ship.name, host.name, daemon_up, pane, dojo, pier,
                     holders, verdict, responsive, http, misconfigured, running_port,
                     version=st[2] if st else None, latency=latency)


# ── command framework ─────────────────────────────────────────────────────────
@dataclass
class Flag:
    name: str            # canonical "--probe" / "-t"
    kind: str            # 'bool' | 'int' | 'str'
    desc: str
    ph: str | None = None  # value placeholder for help/usage, e.g. "<secs>"


@dataclass
class Pos:
    name: str            # placeholder, e.g. "CMD" / "desk" / "file.py"
    required: bool
    desc: str
    variadic: bool = False


@dataclass
class Cmd:
    name: str
    summary: str
    flags: list[Flag]
    positionals: list[Pos]
    run: Callable[["Parsed"], Any]
    details: str | None = None
    examples: list[str] | None = None
    complete: Callable[[Config | None], list[str]] | None = None
    ship: bool = True        # takes a <ship> selector and a loaded config; enrich doesn't
    pier: bool = True        # refuses a ship with no pier (main checks before running it)


@dataclass
class Parsed:
    cmd: Cmd
    selector: str | None
    cfg: Config | None       # None only for a shipless command (enrich needs none)
    flags: dict[str, Any]
    pos: list[str]


def by_name(name: str) -> Cmd | None:
    return next((c for c in COMMANDS if c.name == name), None)


def flag_brief(f: Flag) -> str:
    return f"[{f.name}{'' if f.kind == 'bool' else ' ' + (f.ph or '<val>')}]"


def pos_brief(p: Pos) -> str:
    inner = f"{p.name}..." if p.variadic else p.name
    return f"<{inner}>" if p.required else f"[{inner}]"


def usage_line(c: Cmd) -> str:
    return " ".join([
        "Usage:", INVOKE, *(["<ship>"] if c.ship else []), c.name,
        *[flag_brief(f) for f in c.flags], *[pos_brief(p) for p in c.positionals],
    ])


class UsageError(Exception):
    exit_code = EXIT_USAGE

    def __init__(self, cmd: Cmd | None, msg: str):
        super().__init__(msg if cmd is None else f"{msg}\n{usage_line(cmd)}\nSee: {INVOKE} help {cmd.name}")


def find_flag(c: Cmd, tok: str) -> Flag | None:
    return next((f for f in c.flags if f.name == tok), None)


def int_val(c: Cmd, flag: str, raw: str | None) -> int:
    try:
        n = int(raw or "")
    except ValueError:
        n = 0
    if n <= 0:
        raise UsageError(c, f"{flag} needs a positive number (got {'nothing' if raw is None else repr(raw)})")
    return n


def parse_args(c: Cmd, argv: list[str]) -> tuple[dict[str, Any], list[str]]:
    # A token starting with "-" is a flag (value flags then swallow the NEXT token
    # verbatim, so a negative value like `-S -2000` is fine); else a positional.
    flags: dict[str, Any] = {}
    pos: list[str] = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--":
            # everything after `--` is positional, whatever it starts with. Urbit names
            # every thread `-name`, so without this `dojo '-time ~s1'` and `dojo
            # '-khan-eval …'` are unreachable — the parser eats the thread as a flag.
            pos.extend(argv[i + 1:])
            break
        if a.startswith("-"):
            a, eq, inline = a.partition("=")  # --flag=value
            f = find_flag(c, a)
            if not f:
                raise UsageError(c, f"Unknown flag: {a}")
            if f.kind == "bool":
                if eq:
                    raise UsageError(c, f"{a} takes no value")
                flags[f.name] = True
            else:
                raw: str | None = inline
                if not eq:
                    i += 1
                    raw = argv[i] if i < len(argv) else None
                if raw is None:
                    raise UsageError(c, f"{a} needs a value ({f.ph or '<val>'})")
                flags[f.name] = int_val(c, a, raw) if f.kind == "int" else raw
        else:
            pos.append(a)
        i += 1
    required = [p for p in c.positionals if p.required]
    if len(pos) < len(required):
        raise UsageError(c, f"missing required argument: {pos_brief(required[len(pos)])}")
    if not any(p.variadic for p in c.positionals) and len(pos) > len(c.positionals):
        raise UsageError(c, f"unexpected argument: {pos[len(c.positionals)]}")
    return flags, pos


# ── command implementations ───────────────────────────────────────────────────
def cmd_dojo(a: Parsed) -> None:
    command = a.pos[0]
    timeout = a.flags.get("-t") or T_DOJO
    yes = bool(a.flags.get("--yes"))
    interrupt = bool(a.flags.get("--interrupt"))
    if a.flags.get("--commit"):
        # commit first; a failed commit prints its transcript and stops before CMD.
        # A clean one prints only its verdict (stderr), leaving stdout to CMD's output.
        desk = resolve_desk(a.flags["--commit"], a.cfg)
        ship = resolve_ship(a.selector, a.cfg)
        code, out, verdict = commit_desk(ship, desk, a.cfg, timeout=T_COMMIT, interrupt=interrupt)
        if code and out:
            sys.stdout.write(out + "\n")
            sys.stdout.flush()
        sys.stderr.write(paint(verdict, "red" if code else "green", is_tty(sys.stderr)) + "\n")
        if code:
            sys.exit(code)

    def work(ship, host, log):
        return truncate_output(dojo_one(ship, command, a.cfg, timeout=timeout, log=log, yes=yes,
                                        interrupt=interrupt), ship)

    on_ship(a, work)


COMMIT_ERROR = re.compile(r"^(crud: |syntax error|bail: |-find\.|-mint|nest-fail|mint-|"
                          r"gall: .*fail|.*%error-|\[%error)")
AGENT_LOADED = re.compile(r"^gall: (?:reloading|booted|installing|reviving) %(\S+)")


def commit_verdict(desk: Desk, out: str) -> tuple[bool, str, list[str]]:
    # one line on what |commit did, read off its transcript: (succeeded, the line, the
    # agents gall reloaded).
    lines = out.split("\n")
    errors = [l for l in lines if COMMIT_ERROR.match(l)]
    if errors:
        # the compiler's own line ("syntax error at [7 19] in /app/x/hoon") beats clay's
        # "crud: %into event failed" wrapper around it.
        errors.sort(key=lambda l: l.startswith(("crud: ", "bail: ")))
        return (False, f"commit %{desk.name} FAILED: " + "\n  ".join(dict.fromkeys(errors[:3])), [])
    added = sum(l.startswith("+ /") for l in lines)
    deleted = sum(l.startswith("- /") for l in lines)
    changed = sum(l.startswith(": /") for l in lines)
    files = added + deleted + changed
    if not files:
        return (True, f"commit %{desk.name}: no changes", [])
    agents = list(dict.fromkeys(m.group(1) for l in lines if (m := AGENT_LOADED.match(l))))
    counts = " ".join(f"{sign}{n}" for sign, n in (("+", added), ("-", deleted), (":", changed)) if n)
    loaded = ("reloaded " + " ".join(f"%{x}" for x in agents)) if agents else "nothing reloaded"
    return (True, f"commit %{desk.name}: {files} file{'s' if files > 1 else ''} ({counts}), {loaded}", agents)


def desk_suspended(ship: Ship, desk: Desk, cfg: Config, timeout: int,
                   interrupt: bool = False) -> bool:
    # a desk whose bill names agents, but which +vats reports suspended, runs nothing:
    # its commits land in clay and deploy nowhere. It runs right after a commit, while
    # gall's rebuild may still hold arvo, so it waits under the commit's timeout.
    vats = dojo_one(ship, f"+vats %{desk.name}", cfg, timeout=timeout, log=lambda m: None,
                    interrupt=interrupt)
    status = re.search(r"app status:\s+(\S+)", vats)
    bill = re.search(r"/desk/bill:\s+~\[", vats)
    return bool(status and status.group(1) == "suspended" and bill)


def ring_settle(host: Host, ship: Ship, mark: int, quiet: float = 1.0, limit: float = 6.0) -> str:
    # what the console prints after `mark`, read until it has been quiet for `quiet`
    # seconds (or `limit` in all), rendered with prompt paint stripped. For output that
    # trails a command's prompt: gall rebuilds a committed desk in events of its own, so
    # its "reloading %app" and build errors can land after the dojo has already returned.
    end = time.monotonic() + limit
    last_seen, last_change = -1, time.monotonic()
    while True:
        total, raw = capture_at(host, ship, mark)
        now = time.monotonic()
        seen = len(unspin(raw))
        if seen != last_seen:
            last_seen, last_change = seen, now
        if now - last_change >= quiet or now >= end:
            break
        time.sleep(0.1)
    rows = [PROMPT_PREFIX.sub("", l).rstrip() for l in render_transcript(raw).split("\n")]
    return "\n".join(r for r in rows if r and not DOJO_NOISE.match(r))


def commit_desk(ship: Ship, desk: Desk, cfg: Config, *, timeout: int, remount: bool = False,
                interrupt: bool = False, pick: bool = False) -> tuple[int, str, str]:
    # sync `desk` into `ship` and |commit it: (exit code, the transcript, the verdict).
    if remount and self_mounted(ship, desk, cfg):
        # |unmount deletes the mount's tracked files and subdirs — here, the checkout.
        raise RuntimeError(f"--remount refused: %{desk.name}'s source is the mount on "
                           f"{ship.name}, and |unmount would delete it")
    host = host_for(ship, cfg)
    log = lambda m: sys.stderr.write(m + "\n")
    # The desk stays mounted across commits, so rsync writes straight into the live
    # unix-synced mount. A sync that DELETES races that mount: clay writes the file
    # back before |commit reads the diff, and the delete never lands. So a delete
    # remounts first — |unmount -> |mount -> rsync -> |commit — and so does
    # --remount (a first commit, or a wedged mount).
    deletes = pending_deletes(ship, desk, cfg)
    if deletes:
        log(f"the sync deletes {len(deletes)} file{'s' if len(deletes) > 1 else ''} "
            f"({', '.join(deletes[:3])}{', …' if len(deletes) > 3 else ''}); remounting")
    if remount or deletes:
        dojo_one(ship, f"|unmount %{desk.name}", cfg, timeout=timeout, log=log,
                 interrupt=interrupt)
        dojo_one(ship, f"|mount %{desk.name}", cfg, timeout=timeout, log=log,
                 interrupt=interrupt)
    out = dojo_one(ship, f"|commit %{desk.name}", cfg, timeout=timeout, desk=desk, log=log,
                   interrupt=interrupt)
    # the commit itself returns at hood's ack; gall's reloads and build errors follow
    # in later events. Wait for the console to go quiet so they count toward THIS
    # commit's verdict rather than leaking into the next command's transcript.
    if any(l.startswith(("+ /", "- /", ": /")) for l in out.split("\n")):
        late = ring_settle(host, ship, ring_mark(host, ship))
        if late:
            out = out + "\n" + late
    ok, verdict, reloaded = commit_verdict(desk, out)
    code = 0 if ok else EXIT_BUILD
    # a desk that just reloaded an agent is running; only an idle verdict needs +vats
    if ok and not reloaded and desk_suspended(ship, desk, cfg, timeout, interrupt):
        verdict += (f"\nwarning: %{desk.name} is suspended, so nothing it commits runs. "
                    f"Start it: {INVOKE} {ship.name} dojo '|revive %{desk.name}'")
    if ok and pick:
        ok, picked = collect_garbage(ship, desk, cfg, timeout, log, interrupt)
        verdict += "\n" + picked
        code = 0 if ok else EXIT_FAIL
    return (code, out, verdict)


def cmd_commit(a: Parsed, pick: bool = False) -> None:
    desk = resolve_desk(a.pos[0], a.cfg)
    ship = resolve_ship(a.selector, a.cfg)
    code, out, verdict = commit_desk(
        ship, desk, a.cfg, timeout=a.flags.get("-t") or T_COMMIT,
        remount=bool(a.flags.get("--remount")), interrupt=bool(a.flags.get("--interrupt")),
        pick=pick)
    if out:
        sys.stdout.write(out + "\n")
        sys.stdout.flush()  # the verdict is the LAST line, even through a pipe
    sys.stderr.write(paint(verdict, "red" if code else "green", is_tty(sys.stderr)) + "\n")
    sys.exit(code)


def collect_garbage(ship: Ship, desk: Desk, cfg: Config, timeout: int, log,
                    interrupt: bool = False) -> tuple[bool, str]:
    # clay keeps every old version of every file until a |pick drops the ones its desk's
    # norm marks as tombstones; it never picks on its own. A norm of `/ |` tombstones
    # all of the desk's history but the files its latest revision holds. Setting it
    # again is a no-op, so every commit-pick sets it.
    lines = []
    for label, command in ((f"norm %{desk.name}: tombstone all but the latest",
                            f"|clay/norm our %{desk.name} / |"),
                           ("pick: old versions freed", "|pick")):
        out = dojo_one(ship, command, cfg, timeout=timeout, log=log, interrupt=interrupt)
        errors = [l for l in out.split("\n") if COMMIT_ERROR.match(l)]
        if errors:
            lines.append(f"{command} FAILED: " + "\n  ".join(errors[:3]))
            return (False, "\n".join(lines))
        lines.append(label)
    return (True, "\n".join(lines))


def cmd_commit_pick(a: Parsed) -> None:
    cmd_commit(a, pick=True)


def cmd_code(a: Parsed) -> None:
    on_ship(a, lambda ship, host, log: fetch_code(ship, a.cfg, log))


def config_secret(ship: Ship, key: str, value: str | None) -> str:
    # a key-material field straight from the config; there is no live source to fall back to
    if not value:
        raise ConfigError(f'ship "{ship.name}" has no {key} in {CONFIG}')
    return value


def cmd_mnemonic(a: Parsed) -> None:
    on_ship(a, lambda ship, host, log: config_secret(ship, "mnemonic", ship.mnemonic))


def cmd_ticket(a: Parsed) -> None:
    on_ship(a, lambda ship, host, log: config_secret(ship, "master-ticket", ship.master_ticket))


def login_page(base: str, code: str, path: str) -> str:
    # a page that signs the browser in by itself: a form that POSTs the +code to eyre's
    # own /~/login and submits on load. Eyre sets its session cookie on the ship's
    # origin and redirects to `path`, so no cookie ever passes through admiral and it
    # works for any origin, a remote https one included.
    esc = html.escape
    return (
        "<!doctype html><meta charset=utf-8><title>signing in\u2026</title>"
        f"<form method=post action=\"{esc(base)}/~/login\">"
        f"<input type=hidden name=password value=\"{esc(code)}\">"
        f"<input type=hidden name=redirect value=\"{esc(path)}\">"
        "<noscript><button>sign in</button></noscript></form>"
        "<script>document.forms[0].submit()</script>"
    )


def cmd_open(a: Parsed) -> None:
    # open the ship's web UI in the default browser, already signed in: write the
    # login page to a private temp file and hand it to the browser. The file holds
    # the +code, so it is mode 0600 and lives in the temp dir; `code` prints the
    # same secret on purpose.
    def work(ship, host, log):
        base = ship_base(ship)
        path = a.pos[0] if a.pos else "/"
        if not path.startswith("/"):
            path = "/" + path
        code = fetch_code(ship, a.cfg, log)
        with tempfile.NamedTemporaryFile("w", suffix=".html", prefix=f"{NAME}-{ship.name}-",
                                         delete=False, encoding="utf8") as f:
            f.write(login_page(base, code, path))
        if not webbrowser.open(Path(f.name).as_uri()):
            raise RuntimeError(f"no browser could be opened — sign in at {base}/~/login with code {code}")
        return f"opened {base}{path}, signed in"

    on_ship(a, work)


def cmd_exec(a: Parsed) -> None:
    # Run a shell command on the machine a ship lives on. Everything admiral
    # already knows — which host, over which multiplexed ssh connection, at
    # which pier path — is exactly what a script driving that host has to
    # re-derive from the config by hand.
    command = a.pos[0]
    timeout = a.flags.get("-t") or T_RUN

    def work(ship, host, log):
        cmd = command.replace("{pier}", pier_dir(ship, host)).replace("{root}", host.root)
        return host.exec("sh", ["-c", cmd], timeout_ms=timeout * 1000).rstrip("\n")

    on_ship(a, work)


def cmd_slog(a: Parsed) -> None:
    # the durable console log: everything the ship printed, timestamped, grepable.
    # Unlike `capture` (a render of the daemon's in-memory ring) this survives the
    # daemon, so it answers "what did it say 20 minutes ago" and "why did it not boot".
    nlines = a.flags.get("-n") or 0
    follow = bool(a.flags.get("-f"))
    rebuild = bool(a.flags.get("--rebuild"))
    raw = bool(a.flags.get("--raw"))
    since = a.flags.get("--since")
    count = a.flags.get("--count")
    if count:
        try:
            counter = re.compile(count)
        except re.error as e:
            raise UsageError(None, f"--count: bad regex {count!r} ({e})")

    def work(ship, host, log):
        if raw:
            return pty_read(host, ship, 0)[3]
        path = console_sync(host, ship, rebuild=rebuild)
        text = path.read_text(errors="replace") if path.exists() else ""
        if since:
            cutoff = fmt_stamp(time.time() - parse_since(since))
            text = "\n".join(l for l in text.split("\n") if l[:23] >= cutoff)
        text = tail_n(text.rstrip("\n"), nlines) if nlines else text
        if count:
            # a count is a METRIC: one number on stdout, so a monitor can read it
            # without re-implementing the window logic (--since/-n) out here.
            return str(sum(1 for l in text.split("\n") if counter.search(l)))
        return text

    if follow:
        return slog_follow(a, work)
    on_ship(a, work)


def parse_since(s: str) -> float:
    m = re.fullmatch(r"(\d+)([smhd])", s.strip())
    if not m:
        raise UsageError(None, f"--since: want <n>[smhd] (e.g. 5m, 2h), got {s!r}")
    return int(m.group(1)) * {"s": 1, "m": 60, "h": 3600, "d": 86400}[m.group(2)]


def slog_follow(a: Parsed, work) -> None:
    # poll-and-print. The tee is a FILE, so following it is just re-syncing the
    # watermark — no subscription, no reconnect, and it resumes cleanly across a
    # daemon restart because the file (and our offset into it) outlive the process.
    ship = resolve_ship(a.selector, a.cfg)
    host = host_for(ship, a.cfg)
    seen = 0
    try:
        while True:
            console_sync(host, ship)
            log, _ = console_paths(ship)
            text = log.read_text(errors="replace") if log.exists() else ""
            if len(text) > seen:
                sys.stdout.write(text[seen:])
                sys.stdout.flush()
                seen = len(text)
            time.sleep(1.0)
    except KeyboardInterrupt:
        return


def cmd_capture(a: Parsed) -> None:
    nlines = a.flags.get("-n") or 0

    def work(ship, host, log):
        # -n wants the LAST n lines, so bound the render to a ring tail. ~512 bytes/line
        # is an order of magnitude over a typical dojo row.
        if nlines:
            return tail_n(capture_pane(host, ship, LINE_BYTES * nlines).rstrip("\n"), nlines)
        return capture_pane(host, ship)  # the daemon's whole scrollback ring buffer

    on_ship(a, work)


def cmd_status(a: Parsed) -> None:
    # one ship: everything admiral knows about it, fully probed. Every ship: one
    # compact card each from the cheap signals (no dojo round trip).
    cfg = a.cfg
    if a.selector is not None:
        return print_detail(resolve_ship(a.selector, cfg), cfg)
    ships = cfg.ships

    def probe(ship: Ship) -> ShipState | Exception:
        try:
            return probe_ship(ship, cfg, host_for(ship, cfg))
        except Exception as e:
            return e
    with ThreadPoolExecutor(max_workers=min(16, len(ships))) as ex:
        results = list(ex.map(probe, ships))  # in config order
    print_status(ships, results, cfg)
    sys.exit(1 if any(isinstance(r, Exception) for r in results) else 0)


def print_status(ships: list[Ship], results: list[ShipState | Exception], cfg: Config) -> None:
    # One card per ship: the live signals (STATE / version / daemon / dojo / http)
    # joined with the static config inventory (host:port, pier, code) — everything
    # knowable about a ship in one place. A card (not a wide table) so a long pier
    # path can't push the line past 80 cols. results zip 1:1 with ships; an Exception
    # is a ship whose probe failed.
    on = is_tty(sys.stdout)

    def ver_cell(v: ShipState) -> str:
        return engine_cell(v, on) if v.daemon else paint("-", "red", on)

    namew = max((len(s.name) for s in ships), default=0)
    statew = max((len(r.verdict) for r in results if isinstance(r, ShipState)), default=0)
    statew = max(statew, len("error"))

    out: list[str] = ["", f"  {paint('config', 'gray', on)} {REPO / CONFIG}", ""]
    for ship, r in zip(ships, results):
        host = host_for(ship, cfg)
        host_cell = f"{host.name}:{ship.pier.port}" if ship.pier else host.name
        pier = pier_rel(ship) if ship.pier else "-"
        code = "set" if ship.code else ("live" if ship.pier else "-")
        v = r if isinstance(r, ShipState) else None

        # pad the PLAIN verdict to width, then color, so ANSI codes never skew it.
        word = v.verdict if v else "error"
        state = verdict_color(word, on) + " " * (statew - len(word))
        ver = ver_cell(v) if v else paint(f"error: {r}", "red", on)
        if v and not ship.pier:
            signals = f"http {sig(v.http, on)}   {ship.http or 'no origin'}"
        elif v:
            signals = f"daemon {sig(v.daemon, on)}   dojo {sig(v.dojo, on)}   http {sig(v.http, on)}"
        else:
            signals = "daemon -   dojo -   http -"

        out.append(f"  {paint(ship.name, 'bold', on)}{' ' * (namew - len(ship.name))}   {state}   {ver}")
        out.append(f"    {signals}")
        out.append(f"    host {host_cell}   pier {pier}   code {code}")
        if v and v.latency:
            out.append(f"    latency {v.latency}")
        if v and v.misconfigured:
            out.append("    " + paint("↳ " + misconfig_brief(ship, v.running_port), "red", on))
        out.append("")
    sys.stdout.write("\n".join(out) + "\n")


def engine_cell(st: ShipState, on: bool) -> str:
    # the version baked into the running daemon, against this control file's VERSION
    cur = st.version == VERSION
    return paint(f"v{st.version} ({'current' if cur else 'stale'})", "green" if cur else "yellow", on)


def print_detail(ship: Ship, cfg: Config) -> None:
    # the single-ship status: the config block (host, pier, sizes, unit, http, code),
    # then a full probe — the verdict and every raw signal behind it, plus the three
    # versions behind the ship: admiral's engine, vere, and the kelvin its base desk
    # is built for.
    host = host_for(ship, cfg)
    st = probe_ship(ship, cfg, host, probe=True)

    on = is_tty(sys.stdout)
    if ship.pier is None:
        return print_rows([
            ("ship", ship.name),
            ("pier", "- (none: admiral doesn't run this ship)"),
            ("http", ship.http or "-"),
            ("code", ship.code or "-"),
            ("ticket", "set" if ship.master_ticket else "-"),
            ("mnemonic", "set" if ship.mnemonic else "-"),
            ("", ""),
            ("verdict", verdict_color(st.verdict, on)),
            ("web", sig(st.http, on)),
        ])

    # the three versions behind the ship: admiral's engine, vere, and the kelvin its
    # base desk is built for (read from the dojo).
    try:
        vere = host.exec(vere_binary(ship, host), ["--version"], check=False).split("\n")[0]
        vere = vere.removeprefix("urbit ").strip() or "-"
    except RuntimeError:
        vere = "no <pier>/.run"
    kelvin = "-"
    if st.dojo:
        try:
            m = re.search(r"\d+", dojo_one(ship, "zuse", cfg, log=lambda m: None))
            kelvin = m.group(0) if m else "?"
        except RuntimeError:
            kelvin = "? (the dojo did not answer; see slog)"

    pier_extra = [
        f"port {ship.pier.port}",
        f"loom {ship.pier.loom}" if ship.pier.loom is not None else None,
        f"memo {ship.pier.memo}" if ship.pier.memo is not None else None,
    ]
    pier_extra = [x for x in pier_extra if x]
    # daemon up == pier held (the daemon owns the urbit child); show the held child PID inline.
    daemon_str = f"{sig(st.daemon, on)} (pid {', '.join(map(str, st.holders))})" if st.holders else sig(st.daemon, on)

    # pier disk usage: total, event log, and one row per epoch — numbered oldest
    # first, so which epochs a chop would delete (all but the last two) reads off
    # the list directly.
    size_rows: list[tuple[str, str]] = [("size", "-")]
    if st.pier:
        pier_kb = du_kb(host, [pier_dir(ship, host)])[0]
        epochs = epoch_names(host, ship)
        log_dir = event_log_dir(ship, host)
        log_kb = log_size_kb(host, ship)
        epoch_kb = du_kb(host, [os.path.join(log_dir, e) for e in epochs])
        size_rows = [
            ("size", print_size(pier_kb)),
            ("log", f"{print_size(log_kb)}, {len(epochs)} epoch{'s' if len(epochs) != 1 else ''}"),
        ]
        name_width = max((len(e) for e in epochs), default=0)
        size_rows += [
            ("", f"{i}  {name.ljust(name_width)}  {print_size(kb)}")
            for i, (name, kb) in enumerate(zip(epochs, epoch_kb), 1)
        ]

    # the config's persist, then what the host actually has — a mismatch is what the
    # next `run` will reconcile
    if ship.pier.persist:
        unit_cell = f"persist = true, {unit_name(ship)} "
        if not host_has(host, "systemctl"):
            unit_cell += "(host has no systemctl)"
        elif not unit_enabled(host, ship):
            unit_cell += "(not enabled yet: run)"
        else:
            unit_cell += f"({'active' if unit_active(host, ship) else 'inactive'})"
    else:
        unit_cell = "persist = false"
        if host_has(host, "systemctl") and unit_present(host, ship):
            unit_cell += f", {unit_name(ship)} still on the host (removed on run)"

    rows: list[tuple[str, str]] = [
        ("ship", ship.name),
        ("host", f"{host.name} ({host.ssh}:{host.root})" if host.ssh else f"local ({host.root})"),
        ("pier", f"{pier_dir(ship, host)} ({', '.join(pier_extra)})" if pier_extra else pier_dir(ship, host)),
        *size_rows,
        ("unit", unit_cell),
        ("http", ship.http or "-"),
        ("code", ship.code or "(live from dojo)"),
        ("", ""),
        ("verdict", verdict_color(st.verdict, on)),
        ("daemon", daemon_str),
        ("engine", engine_cell(st, on) if st.daemon else "-"),
        ("latency", latency_detail(ship, st)),
        ("vere", vere),
        ("kelvin", kelvin),
        ("pane", sig(st.pane, on)),
        ("dojo", sig(st.dojo, on)),
        ("pier dir", sig(st.pier, on)),
        ("responsive", sig(st.responsive, on)),
        ("web", sig(st.http, on)),
    ]
    if st.misconfigured:
        rows.append(("misconfig", paint(misconfig_brief(ship, st.running_port), "red", on)))
    print_rows(rows)


def print_rows(rows: list[tuple[str, str]]) -> None:
    # a key/value block; an empty ("", "") row is a blank line
    w = max(len(k) for k, _ in rows)
    for k, v in rows:
        if not k and not v:
            sys.stdout.write("\n")
            continue
        sys.stdout.write(k.ljust(w) + "  " + v + "\n")


def latency_detail(ship: Ship, st: ShipState) -> str:
    # the live proxy, and whether it is what the config asks for
    want = latency_want(ship)
    wanted = latency_brief(want)
    if not st.daemon:
        return f"config {wanted}" if wanted else "none"
    if not engine_has_latency(st.version):
        return f"config {wanted}, engine too old: engine-upgrade" if wanted else "none"
    live = st.latency or "none"
    if live == (wanted or "none"):
        return live
    return f"{live} (config: {wanted or 'none'}; `latency reload` applies it)"


def cmd_latency(a: Parsed) -> None:
    # bring a running daemon's latency proxy to what the config says: start it, change
    # its ms or port, or stop it. Config is the only setting; see DelayProxy.
    if a.pos[0] != "reload":
        raise UsageError(a.cmd, f"expected reload; got {a.pos[0]!r} (the config sets latency: {LATENCY_FORM})")

    def work(ship, host, log):
        st = daemon_status(host, ship)
        if st is None:
            raise NotRunning(f"not running — `{INVOKE} {ship.name} run` starts it with its proxy")
        assert_port_match(host, ship, st)
        upgrade = (f"`{INVOKE} {ship.name} engine-upgrade` swaps in v{VERSION} in place "
                   f"(urbit is not restarted)")
        if not engine_has_latency(st[2]):
            raise RuntimeError(f"its daemon runs engine v{st[2]}, which has no latency proxy. {upgrade}")
        want = latency_want(ship)
        if want == "none":
            if (daemon_latency(host, ship) or "none") == "none":
                return "no proxy (the config sets none)"
            if not engine_has_latency(st[2], LATENCY_STOP_SINCE):
                raise RuntimeError(f"its daemon runs engine v{st[2]}, which can't stop the proxy. {upgrade}")
            latency_apply(host, ship)
            return "proxy stopped (the config sets none)"
        brief = latency_apply(host, ship)
        origin = re.sub(r":\d+$", "", ship_base(ship))
        return f"{brief}   {origin}:{ship.latency_port}"

    on_ship(a, work)


def cmd_attach(a: Parsed) -> None:
    # Attach the terminal to the ship's dojo by running THIS file's __attach engine
    # client ON the ship's host: local => a direct exec that inherits your terminal;
    # remote => ssh -tt (inherit allocates the pty) so the remote client is
    # interactive. The client connects to the daemon's socket, sets its pty raw, and
    # relays I/O both ways. Detach with Ctrl-\ — the daemon and ship keep running.
    cfg = a.cfg
    ship = resolve_ship(a.selector, cfg)
    host = host_for(ship, cfg)
    if daemon_status(host, ship) is None:
        raise NotRunning(
            f'ship "{ship.name}" daemon not running — `{INVOKE} {ship.name} run` first')
    guard_port(host, ship)  # a wrong-port config may not even attach to this pier
    eng(host, ship, "__attach", inherit=True)


def daemon_start(ship: Ship, host: Host) -> tuple[int, int, str | None]:
    # forkpty the urbit pier under a fresh daemon and wait for it to answer. Callers
    # must have checked the pier exists and pushed the tool (ensure_self). Raises with
    # the pty log tail if it never comes up — typically vere's own lock refusal.
    host_mkdirp(host, os.path.dirname(sock_path(ship, host)))
    eng(host, ship, "__daemon", "--", *run_argv(ship, host), check=False)
    return wait_daemon(host, ship)


def wait_daemon(host: Host, ship: Ship) -> tuple[int, int, str | None]:
    # wait for a just-started daemon to answer on the ship's socket. Raises with the
    # pty log tail if it never comes up — typically vere's own lock refusal.
    for _ in range(10):
        time.sleep(1)
        st = daemon_status(host, ship)
        if st:
            return st
    # vere refuses to boot a pier another runtime already holds (its lock is the
    # authoritative double-boot guard — we don't reimplement it). Surface its message
    # so an "already running elsewhere" reads clearly.
    tail = daemon_log_tail(host, ship)
    hint = "\n  last output:\n" + "\n".join("    " + l for l in tail.split("\n")[-12:]) if tail else ""
    raise RuntimeError(f"ship did not come up (urbit exited at boot — likely the pier is already "
                       f"running, or locked).{hint}")


def pid_alive(host: Host, pid: int | None) -> bool:
    # is pid alive on the host? `kill -0` exits 0 when it is, nonzero when it isn't —
    # works local and over ssh, no parsing.
    if not pid:
        return False
    try:
        host.exec("kill", ["-0", str(pid)])
        return True
    except Exception:
        return False


def reboot_safe(host: Host, ship: Ship, king: int | None) -> bool:
    # Is it SAFE to boot a fresh runtime on this pier? Later than it looks. Two traps:
    #   • the SERF releases .vere.lock within a beat of the kill (~0.2s), but the KING
    #     (the forkpty child) ignores SIGTERM and lingers until the daemon's grace
    #     expires and SIGKILL lands (~8s) — and it holds the http port + runtime the
    #     whole time, so a boot inside that window collides and exits 1.
    #   • during its kill loop the daemon stops answering status, so daemon_status
    #     reads "down" while the king is very much alive.
    # So gate on the KING pid being reaped AND the pier lock released — never on the
    # socket going quiet.
    return not pid_alive(host, king) and not pier_held(host, ship).held


def daemon_stop(ship: Ship, host: Host, timeout: int = 30) -> bool:
    # bring a ship down cleanly (the daemon SIGTERMs its urbit group for a snapshot,
    # then exits) and wait until the pier is actually safe to reboot (see reboot_safe).
    # True once it is. Capture the king pid BEFORE the kill — that's the liveness
    # signal we wait on, since the daemon goes unresponsive mid-kill.
    st = daemon_status(host, ship)
    king = st[1] if st else None
    if reboot_safe(host, ship, king):
        return True
    eng(host, ship, "__kill", check=False)
    for _ in range(timeout):
        time.sleep(1)
        if reboot_safe(host, ship, king):
            return True
    # still not down: SIGKILL the king plus any process still holding the lock (a serf
    # that escaped the king's group), then re-check. Targeted — these pids are this
    # pier's king + lock holders, not a broad sweep.
    held = pier_held(host, ship)
    stragglers = list(dict.fromkeys([*([king] if king else []), *held.holders]))
    if stragglers:
        host.exec("kill", ["-KILL", *map(str, stragglers)], check=False)
        for _ in range(10):
            time.sleep(1)
            if reboot_safe(host, ship, king):
                return True
    return False


# ── persist: a systemd user unit per ship ─────────────────────────────────────
# A ship with `persist = true` in its pier table comes up at boot through
# ~/.config/systemd/user/<NAME>-<ship>.service on its host — as the ssh user, no root.
# `run` reconciles the host to the config: it writes and enables the unit (or removes
# a stale one when persist is off) before starting the ship. The unit runs the daemon
# `run` would start (--foreground, so systemd is its parent) and stops it through the
# engine's own __kill, so `systemctl --user stop` IS `exit`. A user's units start at
# boot only once the user lingers (`loginctl enable-linger <user>`, once, as root);
# `run` says when that is off.
def unit_name(ship: Ship) -> str:
    return f"{NAME}-{ship.name}.service"


def unit_file(ship: Ship) -> str:
    # expanded by the host's shell, so it is only ever passed inside an `sh -c`
    return f"~/.config/systemd/user/{unit_name(ship)}"


def unit_text(ship: Ship, host: Host) -> str:
    python = "/usr/bin/env python3"
    rs = remote_self(host)
    sock = sock_path(ship, host)
    start = " ".join([python, rs, "__daemon", "--foreground", "--sock", sock, "--", *run_argv(ship, host)])
    return (
        "[Unit]\n"
        f"Description=urbit {ship.name} under {NAME}\n"
        "After=network-online.target\n"
        "Wants=network-online.target\n"
        f"RequiresMountsFor={pier_dir(ship, host)}\n"
        "\n"
        "[Service]\n"
        "Type=simple\n"
        f"WorkingDirectory={host.root}\n"
        f"ExecStart={start}\n"
        f"ExecStop=-{python} {rs} __kill --sock {sock}\n"
        "KillMode=mixed\n"
        "TimeoutStopSec=180\n"
        "\n"
        "[Install]\n"
        "WantedBy=default.target\n"
    )


def systemctl(host: Host, *args: str, check: bool = True) -> str:
    return host.exec("systemctl", ["--user", *args], check=check).strip()


def unit_enabled(host: Host, ship: Ship) -> bool:
    # a persisted ship has an enabled unit; a host without systemd has none.
    if not host_has(host, "systemctl"):
        return False
    return systemctl(host, "is-enabled", unit_name(ship), check=False) == "enabled"


def unit_active(host: Host, ship: Ship) -> bool:
    return systemctl(host, "is-active", unit_name(ship), check=False) == "active"


def unit_present(host: Host, ship: Ship) -> bool:
    try:
        host.exec("sh", ["-c", f"test -f {unit_file(ship)}"])
        return True
    except Exception:
        return False


def linger_on(host: Host) -> bool:
    out = host.exec("sh", ["-c", 'loginctl show-user "$(id -un)" -p Linger --value'], check=False)
    return out.strip() == "yes"


def cmd_run(a: Parsed) -> None:
    # turn a ship ON: push the tool to the host, start the pty-holder daemon (which
    # forkpty's `urbit <pier>` and serves the socket), wait for it to answer. The
    # pier must already exist (created with the urbit binary; see help run). First the
    # host's systemd unit is reconciled to the config's `persist`; a persisted ship
    # then starts through its unit, so systemd owns the daemon it will stop.
    def work(ship, host, log):
        if not pier_exists(host, ship):
            raise RuntimeError(f'no pier at {pier_dir(ship, host)} — create it with the urbit binary first '
                               f'(`{INVOKE} help run` shows how)')
        ensure_self(host)
        note = reconcile_unit(ship, host, log)
        st = daemon_status(host, ship)
        if st:
            assert_port_match(host, ship, st)
            if ship.pier.persist and not unit_active(host, ship):
                # running outside its unit: one clean restart so systemd holds it from here on
                log("restarting under its systemd unit")
                if not daemon_stop(ship, host):
                    raise RuntimeError("the running daemon would not stop; still outside its unit")
            else:
                return f"already running (daemon {st[0]} child {st[1]})" + note
        if ship.pier.persist:
            systemctl(host, "start", unit_name(ship))
            st = wait_daemon(host, ship)
            return f"running under {unit_name(ship)} (daemon {st[0]} child {st[1]})" + run_latency(ship, host) + note
        st = daemon_start(ship, host)
        return f"running (daemon {st[0]} child {st[1]})" + run_latency(ship, host)

    on_ship(a, work)


def run_latency(ship: Ship, host: Host) -> str:
    # a freshly started ship whose config sets latency gets its proxy; a failure is a
    # note on run's verdict, never a failed run (the ship itself came up)
    if not ship.latency:
        return ""
    try:
        return f", latency {latency_apply(host, ship)}"
    except Exception as e:
        return f"\n  latency proxy not started: {e}"


def reconcile_unit(ship: Ship, host: Host, log: Callable[[str], None]) -> str:
    # make the host's systemd unit match the config's `persist`: write + enable it when
    # true (every run, so a template change lands on the next run), remove it when false.
    # Returns a note for run's verdict: the linger warning for a persisted ship.
    if ship.pier.persist:
        if not host_has(host, "systemctl"):
            raise RuntimeError(f"persist = true needs systemd on the ship's host ({host.name} has no systemctl)")
        host.exec("sh", ["-c", f"mkdir -p ~/.config/systemd/user && cat > {unit_file(ship)}"],
                  input=unit_text(ship, host))
        systemctl(host, "daemon-reload")
        if not unit_enabled(host, ship):
            log(f"enabling {unit_name(ship)}")
            systemctl(host, "enable", unit_name(ship))
        return "" if linger_on(host) else (
            f"\n  linger is off on {host.name}: the unit starts at boot only after\n"
            f"  sudo loginctl enable-linger $(id -un)")
    if host_has(host, "systemctl") and unit_present(host, ship):
        log(f"removing {unit_name(ship)} (persist is off)")
        systemctl(host, "disable", unit_name(ship), check=False)
        host.exec("sh", ["-c", f"rm -f {unit_file(ship)}"])
        systemctl(host, "daemon-reload")
    return ""

    on_ship(a, work)


def cmd_exit(a: Parsed) -> None:
    # turn a ship OFF: tell the daemon to SIGTERM its urbit process group (king +
    # serf) for a clean snapshot, escalating to SIGKILL, then exit. The daemon owns
    # the pty master, so this is how a ship is brought down cleanly.
    def work(ship, host, log):
        if daemon_status(host, ship) is None:
            return "already exited"
        guard_port(host, ship)  # don't shut down a pier another config owns
        eng(host, ship, "__kill", check=False)
        return "exited"

    on_ship(a, work)


def cmd_engine_upgrade(a: Parsed) -> None:
    # Bring each ship's on-host engine up to THIS control file's version. First rsync
    # the tool to the host, then ask the running daemon to swap its code IN PLACE — it
    # re-execs the new tool while keeping urbit and the pty alive, so there is no
    # restart and no downtime. A current ship is left untouched; a stopped ship just
    # gets its on-host tool refreshed.
    def work(ship, host, log):
        st = daemon_status(host, ship)
        running = st[2] if st else None
        if st:
            assert_port_match(host, ship, st)
        log("pushing tool")
        ensure_self(host)  # rsync the new bytes to remote_self BEFORE the daemon re-execs it
        if st is None:
            return f"on-host tool refreshed; daemon not running (start with `{INVOKE} {ship.name} run`)"
        if running == VERSION:
            return f"already current (v{VERSION})"
        # in-place swap: signal the daemon, then poll for its reported version to flip.
        log(f"swapping engine in place -> v{VERSION}")
        eng(host, ship, "__upgrade", check=False)
        for _ in range(10):
            time.sleep(1)
            now = daemon_status(host, ship)
            if now and now[2] == VERSION:
                return f"upgraded v{running} -> v{VERSION} in place (daemon {now[0]} child {now[1]}, urbit not restarted)"
        # the version never flipped: the exec failed and the daemon stayed on its old code
        raise RuntimeError(f"engine did not swap (still v{running}); the daemon's .log says why — "
                           f"`{INVOKE} {ship.name} exit` then `run` restarts it onto the new tool")

    on_ship(a, work)


def event_log_dir(ship: Ship, host: Host) -> str:
    return os.path.join(pier_dir(ship, host), ".urb", "log")


def epoch_names(host: Host, ship: Ship) -> list[str]:
    # the epoch dirs (0i<first-event>) in the pier's event log, oldest first.
    out = host.exec("ls", [event_log_dir(ship, host)], check=False)
    return sorted((n for n in out.split() if n.startswith("0i")), key=lambda n: int(n[2:]))


def du_kb(host: Host, paths: list[str]) -> list[int]:
    # disk usage per path in KB, one du call; 0 for a path du could not size.
    # paths must not overlap — GNU du silently drops an arg whose files were
    # already counted under an earlier one (BSD du prints both).
    if not paths:
        return []
    sizes: dict[str, int] = {}
    for line in host.exec("du", ["-sk", *paths], check=False).splitlines():
        parts = line.split(None, 1)
        if len(parts) == 2 and parts[0].isdigit():
            sizes[parts[1]] = int(parts[0])
    return [sizes.get(p, 0) for p in paths]


def print_size(kb: int) -> str:
    return f"{kb / 1024 / 1024:.1f} GB" if kb >= 1024 * 1024 else f"{kb // 1024} MB"


def log_size_kb(host: Host, ship: Ship) -> int:
    return du_kb(host, [event_log_dir(ship, host)])[0]


def vere_argv(ship: Ship, host: Host, verb: str, *extra: str) -> list[str]:
    # an offline vere utility (roll / chop / next) against the pier. A docked
    # <pier>/.run self-locates its pier and rejects an explicit one ("invalid
    # command").
    return [vere_binary(ship, host), verb, *extra]


def offline(ship: Ship, host: Host, log: Callable[[str], None], what: str,
            op: Callable[[], str]) -> str:
    # run `op` with the pier offline: stop a running ship first (its lock keeps vere's
    # utilities out), restart it afterward even when op raised, unless it was already
    # down. Returns op's one-line result with the restart appended; a
    # failure raises with the same suffix, so the message always says where the ship
    # was left.
    if not pier_exists(host, ship):
        raise RuntimeError(f"no pier at {pier_dir(ship, host)} — nothing to {what}")
    st = daemon_status(host, ship)
    if st:
        assert_port_match(host, ship, st)
    was_running = st is not None
    if was_running:
        log(f"stopping for {what}")
        if not daemon_stop(ship, host):
            raise RuntimeError(f"ship did not shut down for {what} — try `{INVOKE} {ship.name} exit`, then rerun")
    failure: Exception | None = None
    result = ""
    try:
        result = op()
    except Exception as e:
        failure = e
    restarted = ""
    if was_running:
        log("restarting")
        now = daemon_start(ship, host)
        restarted = f", restarted (daemon {now[0]} child {now[1]})"
    if failure is not None:
        raise RuntimeError(f"{what} failed{restarted or ' — ship left down'}: {failure}")
    return result + restarted


def cmd_chop(a: Parsed) -> None:
    # Shrink each ship's pier by truncating its event log — offline, so this is the
    # one maintenance command with downtime. Order matters and is roll FIRST: roll
    # seals the current epoch and opens a fresh one, shunting older epochs out;
    # chop then deletes every epoch older than the two latest. Chop always keeps
    # two, so the first pass on a young pier may reclaim nothing — recurring runs
    # converge. The ship is stopped for the surgery and restarted after (even when
    # roll/chop fail), unless it was already down.

    def work(ship, host, log):
        def op() -> str:
            loom = ["--loom", str(ship.pier.loom)] if ship.pier.loom is not None else []
            before, before_kb = epoch_names(host, ship), log_size_kb(host, ship)
            try:
                log("rolling a new epoch")
                argv = vere_argv(ship, host, "roll", *loom)
                host.exec(argv[0], argv[1:], timeout_ms=T_CHOP * 1000)
                log("chopping old epochs")
                argv = vere_argv(ship, host, "chop", *loom)
                host.exec(argv[0], argv[1:], timeout_ms=T_CHOP * 1000)
            finally:
                after, after_kb = epoch_names(host, ship), log_size_kb(host, ship)
            deleted = [e for e in before if e not in after]
            size = f"{before_kb // 1024} MB -> {after_kb // 1024} MB"
            if deleted:
                return f"rolled + chopped {len(deleted)} epoch{'s' if len(deleted) != 1 else ''}, {size}"
            return f"rolled; nothing to chop yet ({len(after)} epochs, two are always kept), {size}"

        return offline(ship, host, log, "chop", op)

    on_ship(a, work)


def cmd_vere_upgrade(a: Parsed) -> None:
    # Upgrade each ship's vere runtime binary with vere's offline `next` utility —
    # it downloads the next binary on the pier's release channel (<pier>/.bin/pace)
    # and installs it, so a docked pier's .run is replaced. The pier lock means the
    # ship is stopped for the upgrade and restarted after (even when next fails),
    # unless it was already down.

    def work(ship, host, log):
        def op() -> str:
            log("downloading next runtime")
            argv = vere_argv(ship, host, "next")
            out = host.exec(argv[0], argv[1:], timeout_ms=T_CHOP * 1000).strip()
            return out.splitlines()[-1] if out else "next complete"

        return offline(ship, host, log, "next", op)

    on_ship(a, work)


# ── shell tab-completion (hidden subcommands) ─────────────────────────────────


def cmd_complete(words: list[str]) -> None:
    # words = everything typed after the CLI name; the last element is the word
    # under the cursor (possibly ''), the rest are completed. Prefix-matched.
    # MUST stay crash-free — a thrown error during a Tab press is terminal noise.
    partial = words[-1] if words else ""
    before = words[:-1]

    def emit(cands: list[str]) -> None:
        hits = [c for c in cands if c.startswith(partial)]
        if hits:
            sys.stdout.write("\n".join(hits) + "\n")

    try:
        cfg: Config | None = load_config()
    except Exception:
        cfg = None
    cmd_names = [c.name for c in COMMANDS]
    shipless = [c.name for c in COMMANDS if not c.ship]

    if len(before) == 0:
        ships = [s.name for s in cfg.ships] if cfg else []
        return emit([*ships, "help", *shipless])
    if before[0] == "help":
        return emit(cmd_names)
    cmd = by_name(before[0])
    if cmd and not cmd.ship:
        pass  # a shipless command: its flags follow directly
    elif len(before) == 1:
        return emit([*(n for n in cmd_names if n not in shipless), "help"])
    elif before[1] == "help":
        return emit(cmd_names)
    else:
        cmd = by_name(before[1])
        if not cmd or not cmd.ship:
            return
    return emit([*(cmd.complete(cfg) if cmd.complete else []), *(f.name for f in cmd.flags)])


# ── shell install body (the combined `installed` feature) ─────────────────────
# `installed` bundles TWO things into ONE rc managed block: a function named <NAME>
# (so you can type `<NAME> ...` instead of `<INVOKE> ...`) plus tab-completion for it.
# A function (not an alias) is required — zsh expands aliases on the command line
# before completion dispatch, so compdef never fires for an aliased name.
def _complete_fn(shell: str) -> str:
    # the completer function + compdef binding every form you might type
    # (`<NAME>`, `<CLI>`, `<INVOKE>`) — the shell matches the command word exactly.
    exe = f'"{sys.executable}" "{SELF}"'
    fn = f"_{NAME}_complete"
    names = " ".join(dict.fromkeys([NAME, CLI, INVOKE]))
    if shell == "bash":
        tmpl = r"""__FN__() {
  local IFS=$'\n'
  local words=("${COMP_WORDS[@]:1}")
  COMPREPLY=( $(__EXE__ __complete "${words[@]}") )
}
complete -F __FN__ __NAMES__"""
    elif shell == "zsh":
        tmpl = r"""autoload -U compinit && compinit 2>/dev/null
__FN__() {
  local -a cands
  cands=(${(f)"$(__EXE__ __complete "${(@)words[2,CURRENT]}")"})
  compadd -- $cands
}
compdef __FN__ __NAMES__"""
    else:
        raise RuntimeError(f"unsupported shell {shell!r}")
    return tmpl.replace("__NAMES__", names).replace("__EXE__", exe).replace("__FN__", fn)


def _installed_install(shell: str) -> str:
    exe = f'"{sys.executable}" "{SELF}"'
    # `function NAME { }` (keyword form) + a prior `unalias`: a plain `NAME() {…}` fails to
    # parse if NAME is already an alias in the live shell (the alias expands at parse time);
    # the `function` keyword bypasses that, and `unalias` clears any stale alias so the
    # function — not the alias — wins command lookup. Works in both bash and zsh.
    func = f'unalias {NAME} 2>/dev/null\nfunction {NAME} {{ {exe} "$@"; }}'
    return f"{func}\n{_complete_fn(shell)}"


def _installed_uninstall(shell: str) -> str:
    names = " ".join(dict.fromkeys([NAME, CLI, INVOKE]))
    drop = f"complete -r {names} 2>/dev/null" if shell == "bash" else f"compdef -d {names} 2>/dev/null"
    return f"unset -f {NAME} 2>/dev/null\n{drop}"


# ── rc-file managed blocks (persistence) ──────────────────────────────────────
# A feature's install body is written between sentinels so toggles can add/remove
# it idempotently; presence of the opening marker == "persisted ON".
RC_FILES = {"bash": "~/.bashrc", "zsh": "~/.zshrc"}


def rc_path(shell: str, override: str | None = None) -> Path:
    if override:
        return Path(os.path.expanduser(override))
    f = RC_FILES.get(shell)
    if not f:
        raise RuntimeError(f"no rc file known for shell {shell!r} — pass --rc <path>")
    return Path(os.path.expanduser(f))


def _rc_markers(tag: str) -> tuple[str, str]:
    return (f"# >>> {NAME} {tag} >>>", f"# <<< {NAME} {tag} <<<")


def _rc_strip(text: str, tag: str) -> str:
    beg, end = _rc_markers(tag)
    pat = re.compile(rf"\n*{re.escape(beg)}.*?{re.escape(end)}\n?", re.DOTALL)
    out = pat.sub("", text)
    return out.rstrip("\n") + "\n" if out.strip() else ""  # keep the file's final newline


def rc_present(p: Path, tag: str) -> bool:
    return p.exists() and _rc_markers(tag)[0] in p.read_text()


def rc_write_block(p: Path, tag: str, body: str) -> None:
    beg, end = _rc_markers(tag)
    text = _rc_strip(p.read_text(), tag).rstrip("\n") if p.exists() else ""
    block = f"{beg}\n{body.strip()}\n{end}\n"
    p.write_text((text + "\n\n" + block) if text else block)


def rc_remove_block(p: Path, tag: str) -> None:
    if p.exists():
        p.write_text(_rc_strip(p.read_text(), tag))


def _shell_arg(a: Parsed) -> str:
    # [bash|zsh] positional, else $SHELL's basename
    shell = a.pos[0] if a.pos else os.path.basename(os.environ.get("SHELL", ""))
    if shell not in ("bash", "zsh"):
        raise UsageError(a.cmd, f'specify a shell — eval "$({INVOKE} {a.cmd.name} <bash|zsh>)"')
    return shell


def cmd_configure(a: Parsed) -> None:
    # explain how to write admiral.toml: where it is looked for, then every table and
    # key with its type, whether it is required, and its meaning. Printed from the
    # schema (SHIP_KEYS, PIER_KEYS, HOST_KEYS, DESK_KEYS) so it cannot drift from the
    # loader.
    color = is_tty(sys.stdout)
    bold = lambda s: paint(s, "bold", color)
    gray = lambda s: paint(s, "gray", color)
    kinds = {"str": "string", "int": "integer", "bool": "bool", "table": "table"}
    w = max(len(k.key) for k in [*SHIP_KEYS, *PIER_KEYS, *HOST_KEYS, *DESK_KEYS]) + 2

    def rows(keys: list[Key], indent: str = "  ") -> str:
        out = []
        for k in keys:
            need = "required" if k.required else "optional"
            out += label_wrap(indent + k.key, len(indent) + w, f"{kinds[k.kind]}, {need}. {k.doc}", HELP_WIDTH)
        return "\n".join(out)
    sys.stdout.write(f"""
{bold(f"{CONFIG}: how to write it")}

  {NAME} finds its config by climbing from the current directory to the
  first {CONFIG} (or .{CONFIG}), as git finds .git. It never writes the
  file, and it fills in nothing: every command checks the whole file first
  and refuses a missing required key, an unknown key, a wrong type, or a
  path that isn't there, naming the table and the key.

{bold("[ships.<name>]")}  {gray("one table per ship; <name> is the ship's @p without ~")}

{rows(SHIP_KEYS)}

  {bold("pier = { ... }")}
{rows(PIER_KEYS, "    ")}

{bold("[hosts.<name>]")}  {gray("optional: a remote machine. A ship with no host runs here")}

{rows(HOST_KEYS)}

{bold("[[desks]]")}  {gray("optional: a desk `commit` can sync into a ship; one entry per desk")}

{rows(DESK_KEYS)}

{bold("example")}

  [ships.sampel-palnet]
  http = "http://localhost:8080"
  pier = {{ path = "piers/sampel-palnet", port = 8080 }}

  [hosts.box]
  ssh = "urb@box"
  root = "/home/urb"

  [ships.marnec-dozzod]
  host = "box"
  http = "https://marnec-dozzod.example.com"
  pier = {{ path = "piers/marnec-dozzod", port = 8080, persist = true }}
  latency = {{ ms = 1000, port = 8180 }}

  [ships.dozzod-marnec]  {gray("no pier: admiral doesn't run it; status checks its http")}
  http = "https://dozzod-marnec.example.com"
  mnemonic = "word word word word word word"

  [[desks]]
  name = "my-desk"
  src = "desk"

""")


def cmd_enrich(a: Parsed) -> None:
    # Enrich the shell with the combined feature (command alias + tab-completion) as ONE rc
    # managed block, and emit a snippet the CURRENT shell must `eval` for immediate effect.
    # Idempotent: re-enriching refreshes the block. `--no-persist` affects only this shell.
    shell = _shell_arg(a)
    if a.flags.get("--no-persist"):
        sys.stderr.write(f"{NAME}: enriched in this shell only (not saved to an rc file)\n")
    else:
        p = rc_path(shell, a.flags.get("--rc"))
        refresh = rc_present(p, "installed")
        rc_write_block(p, "installed", _installed_install(shell))
        sys.stderr.write(
            f"{NAME}: shell enriched with command alias + tab-completion\n"
            f"  {'refreshed in' if refresh else 'saved to'}: {p}\n"
            f"  active now in this shell, and in every new shell\n"
            f"  run `{NAME} help` to get started\n")
    sys.stdout.write(_installed_install(shell) + "\n")


def cmd_unenrich(a: Parsed) -> None:
    # Remove the managed block and emit an uninstall snippet for the CURRENT shell.
    # `--no-persist` only cleans this shell.
    shell = _shell_arg(a)
    if a.flags.get("--no-persist"):
        sys.stderr.write(f"{NAME}: enrichment removed from this shell only\n")
    else:
        p = rc_path(shell, a.flags.get("--rc"))
        if rc_present(p, "installed"):
            rc_remove_block(p, "installed")
            sys.stderr.write(f"{NAME}: shell enrichment removed\n  removed from: {p}\n  cleared from this shell too\n")
        else:
            sys.stderr.write(f"{NAME}: was not enriched in {p}\n  cleared this shell anyway\n")
    sys.stdout.write(_installed_uninstall(shell) + "\n")


# ── command registry ──────────────────────────────────────────────────────────
COMMANDS: list[Cmd] = [
    Cmd(
        name="status", summary="the ship's state and config",
        flags=[],
        positionals=[],
        details=("One ship: everything admiral knows about it — the config block (host, pier "
                 "dir, port, loom, sizes and epochs, persist unit, http, code), then a full "
                 "probe: the verdict and every raw signal behind it, plus the three versions "
                 f"behind the ship — admiral's engine (against this file's v{VERSION}), vere, "
                 "and the kelvin its base desk is built for. daemon shows the urbit process id.\n\n"
                 f"`{INVOKE} status` with no ship: one card per ship, every live signal and "
                 "the static config.\n\n"
                 "  STATE    up / partial / down / misconfigured\n"
                 "  version  the admiral engine its daemon runs: current or stale\n"
                 "  daemon   the daemon holding the ship's terminal answers on its socket\n"
                 "  dojo     a dojo prompt is on screen\n"
                 "  http     the ship's web address answers GET /~/login\n"
                 "  host     the machine, and the http port the ship binds\n"
                 "  pier     the pier directory\n"
                 "  code     set: +code comes from the config; live: read from the dojo\n"
                 "  latency  the latency proxy in front of the ship, when it has one\n\n"
                 "misconfigured: the ship runs on a different http port than this config's "
                 "pier.port, so the pier belongs to another admiral.toml. This config refuses to "
                 "touch it, even to attach.\n\n"
                 "status is the default command: `<ship>` alone is `<ship> status`."),
        examples=[f"{INVOKE} sampel-palnet", f"{INVOKE} status"],
        run=cmd_status, pier=False,
    ),
    Cmd(
        name="dojo", summary="run a dojo command and print what it printed",
        flags=[Flag("-t", "int", f"seconds to wait for the dojo and for CMD (default {T_DOJO})", ph="<secs>"),
               Flag("--yes", "bool", "answer y when CMD asks a (y/N) question"),
               Flag("--commit", "str", "commit this desk first (as `commit` does); a failed "
                    "commit stops before CMD", ph="<desk>"),
               Flag("--interrupt", "bool", "past -t, send ONE Ctrl-C to an event still computing; "
                    "a second interrupt of a timer event exits vere")],
        positionals=[Pos("CMD", True, "the dojo command, quoted as one argument")],
        details=("Type CMD into the ship's dojo and print what came back: the result, then "
                 "everything the ship printed while it ran (~&, +dbug, slogs).\n\n"
                 "Before typing, admiral clears whatever the dojo was left holding: a half-typed "
                 "line, an unclosed entry, a question nobody answered, a thread still running. A "
                 "running thread gets -t seconds to finish, then it is aborted. When CMD runs a "
                 "thread past -t, it is aborted too, and so is one you Ctrl-C.\n\n"
                 "After CMD, the dojo's input line is left empty. A command that bails (a scry "
                 "that fails) and a line the dojo refuses both stay on the line as typed, where "
                 "the next keystrokes, yours at attach included, would land on the end of them; "
                 "admiral clears them. Past -t on an event still computing, the clearing keys "
                 "are typed and take effect when the event ends.\n\n"
                 "An event still computing (the dojo is mute: an eval, or often a gall agent's "
                 "timer) is never interrupted. Past -t admiral gives up, says so, and exits "
                 "nonzero; the event finishes on its own, and slog shows what it is doing. "
                 "--interrupt sends one Ctrl-C instead, at most once per run: vere redoes an "
                 "interrupted timer once, and a second interrupt of it exits vere.\n\n"
                 "Effects that come back later are not waited for: |hi is an ames round trip, so "
                 "its answer lands after dojo returns. Read those with slog.\n\n"
                 "What the dojo can't take:\n\n"
                 "  a newline          one line only; put multi-line source in a desk file\n"
                 f"  over {DOJO_INPUT_MAX} chars    refused; build it from dojo variables, one call\n"
                 "                     each: =a \"...\"  =b \"...\"  then (weld a b)\n"
                 "  a leading -        every thread is -name; put -- before CMD:\n"
                 "                     dojo -- '-time ~s1'\n"
                 "  _ in a path        /lib/a_b/hoon does not parse; write (stab '/lib/a_b/hoon')\n"
                 "  a (y/N) question   cancelled unless you pass --yes; or give the generator\n"
                 "                     =hard & (|nuke %app, =hard &)\n"
                 f"  a huge value       printing stops at {DOJO_OUTPUT_MAX} lines and slog keeps the rest,\n"
                 "                     but the ship still pays to print it all: print a (lent ...)\n"
                 "                     or one key, not a whole map"),
        examples=[f"{INVOKE} sampel-palnet dojo '(add 2 2)'", f"{INVOKE} sampel-palnet dojo -t 60 '+vats'",
                  f"{INVOKE} sampel-palnet dojo -- '-time ~s1'",
                  f"{INVOKE} sampel-palnet dojo --yes '|nuke %my-app'",
                  f"{INVOKE} sampel-palnet dojo --commit mydesk ':my-app +dbug'"],
        run=cmd_dojo,
    ),
    Cmd(
        name="commit", summary="sync a desk's source into the ship and |commit it",
        flags=[Flag("--remount", "bool", "|unmount and |mount the desk first, even with nothing to delete"),
               Flag("-t", "int", f"seconds to wait for the commit and its build (default {T_COMMIT})", ph="<secs>"),
               Flag("--interrupt", "bool", "past -t, send ONE Ctrl-C to an event still computing; "
                    "a second interrupt of a timer event exits vere")],
        positionals=[Pos("desk", True, "a desk from the config's [[desks]] list")],
        details=("Copy the desk's source into the ship's mounted desk (rsync, honoring "
                 ".gitignore, deleting what the source no longer has), then |commit it. The "
                 "desk's name and source directory come from the config's [[desks]] list.\n\n"
                 "A sync that deletes files remounts the desk first. A live mount writes a "
                 "deleted file back before |commit can see it, so the delete never lands "
                 "without the remount. --remount forces one on any commit.\n\n"
                 "The last line says what happened: files added (+), deleted (-) and changed "
                 "(:), and the agents that reloaded; or the build error, with a nonzero exit. A "
                 "desk whose agents are suspended gets a warning: what it commits runs nowhere.\n\n"
                 "-t bounds every dojo wait the commit makes, the checks after it included. An "
                 "event still computing past -t is not interrupted: the commit fails and says "
                 "so. See `help dojo` for --interrupt.\n\n"
                 "A new desk:\n\n"
                 f"  {INVOKE} <ship> dojo '|new-desk %mydesk, =gall &'\n"
                 f"  {INVOKE} <ship> dojo '|mount %mydesk'\n"
                 "  copy <pier>/mydesk into your source directory, then list it in admiral.toml:\n"
                 "    [[desks]]\n"
                 "    name = \"mydesk\"\n"
                 "    src = \"mydesk\"\n"
                 f"  {INVOKE} <ship> commit mydesk\n"
                 f"  {INVOKE} <ship> dojo '|install our %mydesk'\n\n"
                 "A ship's exclude list in the config leaves paths out of its sync of a desk, "
                 "and deletes them from the ship if they are there.\n\n"
                 "When the source IS the ship's mounted desk (a checkout inside the pier, config "
                 "in .admiral.toml), that ship skips the rsync and refuses --remount."),
        examples=[f"{INVOKE} sampel-palnet commit base", f"{INVOKE} sampel-palnet commit --remount base"],
        complete=lambda cfg: [d.name for d in cfg.desks] if cfg else [],
        run=cmd_commit,
    ),
    Cmd(
        name="commit-pick", summary="commit a desk, then free clay's old file versions",
        flags=[Flag("--remount", "bool", "|unmount and |mount the desk first, even with nothing to delete"),
               Flag("-t", "int", f"seconds to wait for each dojo step (default {T_COMMIT})", ph="<secs>"),
               Flag("--interrupt", "bool", "past -t, send ONE Ctrl-C to an event still computing; "
                    "a second interrupt of a timer event exits vere")],
        positionals=[Pos("desk", True, "a desk from the config's [[desks]] list")],
        details=("Run `commit`, then collect clay's garbage. Clay keeps every old version of "
                 "every file of every desk, and never frees one on its own: a ship that "
                 "commits often runs out of loom.\n\n"
                 "After a commit that lands, it sets the desk's tombstone norm, so all its "
                 "history but the latest revision's files may go:\n\n"
                 "  |clay/norm our %<desk> / |\n\n"
                 "then runs one |pick, which drops what every desk's norm lets go. Setting the "
                 "norm again is a no-op. A failed commit picks nothing.\n\n"
                 "Old revisions of the desk can no longer be read after a pick."),
        examples=[f"{INVOKE} sampel-palnet commit-pick base"],
        complete=lambda cfg: [d.name for d in cfg.desks] if cfg else [],
        run=cmd_commit_pick,
    ),
    Cmd(
        name="code", summary="print the ship's +code, its web login",
        flags=[], positionals=[],
        details=("Print +code, the password for the ship's web interface. The config's code "
                 "field wins when set (no dojo round trip); otherwise it is read from the dojo."),
        examples=[f"{INVOKE} sampel-palnet code"],
        run=cmd_code, pier=False,
    ),
    Cmd(
        name="mnemonic", summary="print the ship's BIP39 seed phrase",
        flags=[], positionals=[],
        details=("Print the config's mnemonic field, the ship's BIP39 seed phrase. It is "
                 "read from the config only; exits 3 when the field is unset. Key material: "
                 "mind where the output goes."),
        examples=[f"{INVOKE} sampel-palnet mnemonic"],
        run=cmd_mnemonic, pier=False,
    ),
    Cmd(
        name="ticket", summary="print the ship's master ticket",
        flags=[], positionals=[],
        details=("Print the config's master-ticket field. It is read from the config only; "
                 "exits 3 when the field is unset. Key material: mind where the output goes."),
        examples=[f"{INVOKE} sampel-palnet ticket"],
        run=cmd_ticket, pier=False,
    ),
    Cmd(
        name="open", summary="the ship's web UI in your browser, signed in",
        flags=[], positionals=[Pos("path", False, "the page to land on (default /)")],
        details=("Open the ship's http origin in the default browser and sign in with its "
                 "+code (the config's code field, else read from the dojo). The browser POSTs "
                 "the code to eyre's own /~/login, so the session cookie is set on the ship's "
                 "origin by the ship itself; admiral never handles the cookie. Works for a "
                 "remote https ship as well as a local one.\n\n"
                 "The sign-in page is a small html file in the temp dir, private to you; it "
                 "contains the +code, like `code` prints it."),
        examples=[f"{INVOKE} sampel-palnet open", f"{INVOKE} sampel-palnet open /apps/landscape"],
        run=cmd_open, pier=False,
    ),
    Cmd(
        name="run", summary="turn the ship on",
        flags=[], positionals=[],
        details=("Start the daemon that holds the ship: it runs the pier's own vere, "
                 "<pier>/.run, in a terminal of its own (with the configured http port, and "
                 "loom, memo and ames when the config sets them) and serves a control socket. "
                 "The daemon outlives your shell. An already-running ship is reported as "
                 "such.\n\n"
                 "The pier must already exist. Create it with the urbit binary, stop it, then "
                 f"list it in {CONFIG}:\n\n"
                 "  a fake ship, for development:\n"
                 "    urbit -F zod -c piers/zod\n"
                 "  a real ship, from its keyfile:\n"
                 "    urbit -w sampel-palnet -k sampel-palnet.key -c piers/sampel-palnet\n"
                 "  a comet:\n"
                 "    urbit -c piers/comet\n\n"
                 "Once it reaches the dojo, stop it with Ctrl-D in that terminal. admiral runs "
                 "docked piers only, never an `urbit` off PATH: `urbit dock <pier>` docks one "
                 "that has no .run. Then:\n\n"
                 "  [ships.sampel-palnet]\n"
                 "  http = \"http://localhost:8080\"\n"
                 "  pier = { path = \"piers/sampel-palnet\", port = 8080 }\n\n"
                 "persist = true in the ship's pier table makes it come up at boot: run writes "
                 "~/.config/systemd/user/admiral-<ship>.service on the host, enables it, and "
                 "starts the ship through it, so systemd owns the daemon and `systemctl --user "
                 "stop` is the same clean shutdown as exit. A ship found running outside its "
                 "unit is restarted under it, once. With persist off, run removes a unit it "
                 "left behind. systemd starts a user's units at boot only when the user "
                 "lingers (`sudo loginctl enable-linger <user>`, once on the host); run says "
                 "so when it is off. persist needs systemd on the host; a Mac cannot."),
        examples=[f"{INVOKE} sampel-palnet run"],
        run=cmd_run,
    ),
    Cmd(
        name="exit", summary="turn the ship off",
        flags=[], positionals=[],
        details=("SIGTERM the urbit process group for a clean snapshot, escalating to SIGKILL, "
                 "then stop the daemon. An already-stopped ship is reported as such."),
        examples=[f"{INVOKE} sampel-palnet exit"],
        run=cmd_exit,
    ),
    Cmd(
        name="engine-upgrade", summary="swap in this file's admiral engine, no restart",
        flags=[], positionals=[],
        details=("Copy this file to the ship's host and have the running daemon swap to it in "
                 "place: it re-execs the new code while urbit and its terminal stay alive (same "
                 "process, no restart, no downtime). A current ship is left alone; a stopped "
                 "ship just gets the new file.\n\n"
                 "This upgrades admiral, not urbit. For urbit's runtime, see vere-upgrade."),
        examples=[f"{INVOKE} sampel-palnet engine-upgrade"],
        run=cmd_engine_upgrade,
    ),
    Cmd(
        name="vere-upgrade", summary="upgrade the pier's urbit runtime (vere)",
        flags=[],
        positionals=[],
        details=("Upgrade the pier's vere binary with vere's own `next` utility: it checks the "
                 "pier's release channel (<pier>/.bin/pace, normally 'live'), downloads the next "
                 "version if there is one, and installs it into the pier. The pier must be offline "
                 "for it, so the ship is stopped and restarted after; a ship already down stays "
                 "down. An already-current runtime reports 'up to date'."),
        examples=[f"{INVOKE} sampel-palnet vere-upgrade"],
        run=cmd_vere_upgrade,
    ),
    Cmd(
        name="chop", summary="shrink the pier: roll an epoch, chop old ones",
        flags=[],
        positionals=[],
        details=("Truncate the event log with vere's offline utilities, in the order that makes "
                 "them work: `roll` first (seal the current epoch, open a fresh one), then `chop` "
                 "(delete every epoch older than the two latest). The ship is stopped for it and "
                 "restarted after; a ship already down stays down.\n\n"
                 "chop keeps the two latest epochs, so a first pass on a young pier may reclaim "
                 "nothing; the roll still counts, and the next run chops everything before it. "
                 "Deleted epochs can't be replayed (the snapshot stays authoritative), and roll "
                 "needs free disk for its snapshot copy before chop frees any."),
        examples=[f"{INVOKE} sampel-palnet chop"],
        run=cmd_chop,
    ),
    Cmd(
        name="slog", summary="everything the ship printed, timestamped",
        flags=[Flag("-n", "int", "keep only the last n lines", ph="<n>"),
               Flag("-f", "bool", "follow: print new lines as they land"),
               Flag("--since", "str", "only lines newer than this (5m, 2h, 1d)", ph="<age>"),
               Flag("--count", "str", "print how many lines match this regex, not the lines", ph="<regex>"),
               Flag("--rebuild", "bool", "re-derive the whole log from .pty"),
               Flag("--raw", "bool", "dump .pty unrendered (ANSI and all)")],
        positionals=[],
        details=("Everything the ship's console printed: slogs (~&, +dbug, |hi) and vere's own "
                 "output too (boot, loom, a crash on the way up). One <timestamp>\\t<text> line "
                 "each, so grep is the intended reader.\n\n"
                 "slog is how you read what dojo returned before: |hi's answer, an effect that "
                 "landed late, a crash, why a ship failed to boot.\n\n"
                 "It is not capture. capture renders the daemon's in-memory scrollback, which dies "
                 "with the daemon and evicts as it fills. slog is derived from an on-disk copy of "
                 "the terminal stream, so it outlives the process.\n\n"
                 "The log is a cache of <sock>.pty on the ship's host. --rebuild re-derives it "
                 "from scratch, with the most accurate timestamps. --raw prints the stream "
                 "unrendered for eyeballing escape sequences (invalid bytes become U+FFFD).\n\n"
                 "--count prints one number instead of the lines: how many match the regex "
                 "inside the -n / --since window. Dropped packets an hour, crashes a day."),
        examples=[f"{INVOKE} sampel-palnet slog -n 50", f"{INVOKE} sampel-palnet slog -f",
                  f"{INVOKE} sampel-palnet slog --since 5m",
                  f"{INVOKE} sampel-palnet slog --since 1h --count 'packet dropped'"],
        run=cmd_slog,
    ),
    Cmd(
        name="exec", summary="run a shell command on the ship's host",
        flags=[Flag("-t", "int", f"command timeout in seconds (default {T_RUN})", ph="<secs>")],
        positionals=[Pos("CMD", True, "the shell command, quoted as one argument")],
        details=("Run CMD in a shell on the machine the ship runs on, over the same ssh "
                 "connection every other command uses. A local ship runs it here. It never "
                 "touches the ship: it is for the host around it (free, df, ps, a systemd unit).\n\n"
                 "Two placeholders expand first: {pier} is the pier directory, {root} the host's "
                 "base directory."),
        examples=[f"{INVOKE} sampel-palnet exec 'free -m'",
                  f"{INVOKE} sampel-palnet exec 'du -sh {{pier}}'",
                  f"{INVOKE} sampel-palnet exec 'systemctl is-active caddy'"],
        run=cmd_exec,
    ),
    Cmd(
        name="capture", summary="print the dojo's current screen and scrollback",
        flags=[Flag("-n", "int", "keep only the last n lines", ph="<n>")],
        positionals=[],
        details=("Render the daemon's in-memory scrollback to text. -n trims to the last n lines "
                 "and renders only a bounded tail (about 512 bytes a line), so very long rows can "
                 "come back short of n.\n\n"
                 "Prefer slog. The scrollback is memory: it dies with the daemon and evicts once "
                 "full. It answers 'what is on screen now', not 'what did it say earlier'."),
        examples=[f"{INVOKE} sampel-palnet capture -n 50"],
        run=cmd_capture,
    ),
    Cmd(
        name="latency", summary="apply the config's latency proxy to a running ship",
        flags=[], positionals=[Pos("action", True, "reload: bring the running proxy to the config")],
        details=("The config sets a proxy in front of the ship's http port, so a local ship "
                 "feels like one in the cloud:\n\n"
                 f"  {LATENCY_FORM}    # round trip in ms; the port it listens on\n\n"
                 "Both keys are required. No latency key, or ms = 0, is no proxy. `run` starts "
                 "it with a fresh daemon. `latency reload` brings a running daemon to the "
                 "config: it starts the proxy, changes its ms or port, or stops it. Nothing "
                 "else sets it.\n\n"
                 "Point the browser at the proxy's port: every request costs the round trip, "
                 "half on the way in and half on the way out (±20%). A streamed response "
                 "(eyre's channel, an SSE page stream, a websocket) stays open, and each chunk "
                 "arrives that half later, in order. Requests in flight overlap: it is latency, "
                 "not bandwidth. The proxy forwards bytes as they are, so headers, cookies, Host "
                 "and redirects pass untouched and login works through it. The ship's own port "
                 "never moves and the ship never restarts.\n\n"
                 "status shows it. It needs engine v0.2.0 (v0.2.1 to stop it); engine-upgrade "
                 "swaps an older daemon in place."),
        examples=[f"{INVOKE} sampel-palnet latency reload"],
        complete=lambda cfg: ["reload"],
        run=cmd_latency,
    ),
    Cmd(
        name="attach", summary="a live dojo in your terminal (Ctrl-\\ to detach)",
        flags=[], positionals=[],
        details=("Connect your terminal to the ship's dojo until you detach.\n\n"
                 "Ctrl-\\ (control + backslash) detaches: you are back in your shell, and the "
                 "ship keeps running. Reattach later to the same session.\n\n"
                 "Ctrl-D is not sent: urbit shuts the ship down on it. To stop the ship, use exit."),
        examples=[f"{INVOKE} sampel-palnet attach"],
        run=cmd_attach,
    ),
]

ENRICH_FLAGS = [Flag("--no-persist", "bool", "this shell only; don't touch the rc file"),
                Flag("--rc", "str", "the rc file to edit instead of ~/.bashrc or ~/.zshrc", ph="<file>")]
SHELL_POS = [Pos("shell", False, "bash or zsh (default: your $SHELL)")]

COMMANDS += [
    Cmd(
        name="enrich", summary=f"add an `{NAME}` command and tab completion to your shell", ship=False,
        flags=ENRICH_FLAGS, positionals=SHELL_POS,
        details=(f"Print shell code that defines an `{NAME}` function (so you type `{NAME}`, "
                 f"not {INVOKE}) and tab completion for ships, commands, desks and flags. By "
                 "default it is also saved to ~/.bashrc or ~/.zshrc; --no-persist keeps it to "
                 "this shell, --rc picks another file. Undo with unenrich."),
        examples=[f'eval "$({INVOKE} enrich)"'],
        run=cmd_enrich,
    ),
    Cmd(
        name="configure", summary=f"an explainer about how to write {CONFIG}", ship=False,
        flags=[], positionals=[],
        details=(f"Print how {CONFIG} is found and every table and key it may hold, with an "
                 f"example. {NAME} never writes the file — you do."),
        examples=[f"{INVOKE} configure"],
        run=cmd_configure,
    ),
    Cmd(
        name="unenrich", summary="remove what enrich added", ship=False,
        flags=ENRICH_FLAGS, positionals=SHELL_POS,
        details=(f"Print shell code that removes the `{NAME}` function and its completion, and "
                 "take the block back out of the rc file enrich wrote it to."),
        examples=[f'eval "$({INVOKE} unenrich)"'],
        run=cmd_unenrich,
    ),
]


# ── help rendering ─────────────────────────────────────────────────────────────
HELP_WIDTH = 78


def wrap(text: str, width: int) -> list[str]:
    # flow each paragraph to `width`. A line that starts with a space is preformatted
    # (a table, a code sample) and passes through as written.
    out: list[str] = []
    for para in text.split("\n"):
        if not para.strip():
            out.append("")
            continue
        if para.startswith(" "):
            out.append(para)
            continue
        line = ""
        for word in para.split():
            if line and len(line + " " + word) > width:
                out.append(line)
                line = word
            else:
                line = (line + " " + word) if line else word
        if line:
            out.append(line)
    return out


def label_wrap(label: str, w: int, desc: str, width: int) -> list[str]:
    body = wrap(desc, max(10, width - (w + 2)))
    return [(label.ljust(w) if i == 0 else " " * w) + "  " + l for i, l in enumerate(body)]


MENU_GROUPS: list[list[str]] = [
    # the command table, grouped by what you are doing; a command missing from every
    # group lands in a final group of its own so a new one is never silently hidden.
    ["status"],
    ["run", "exit", "open", "code", "mnemonic", "ticket"],
    ["attach", "dojo", "commit", "commit-pick"],
    ["engine-upgrade", "vere-upgrade", "chop"],
    ["slog", "exec", "capture"],
]


def menu_ships(cfg: Config, gray: Callable[[str], str]) -> str:
    # the ships, grouped by host (local first), each with its pier and bind port
    groups: dict[str, list[Ship]] = {}
    for ship in cfg.ships:
        groups.setdefault(ship.host or "local", []).append(ship)
    names = ["local", *(h for h in cfg.hosts if h in groups)] if "local" in groups else list(cfg.hosts)
    out: list[str] = []
    for hname in names:
        ships = groups.get(hname, [])
        if not ships:
            continue
        out.append(f"  {hname}")
        w = max(len(s.name) for s in ships)
        for ship in ships:
            if ship.pier is None:
                out.append(f"    {ship.name.ljust(w)}  {gray('no pier' + (f', {ship.http}' if ship.http else ''))}")
                continue
            pier = f"{pier_rel(ship)}:{ship.pier.port}"
            tags = [t for t, on in (("local", ship.pier.local), ("persist", ship.pier.persist)) if on]
            out.append(f"    {ship.name.ljust(w)}  {pier}" + (f"  {gray(', '.join(tags))}" if tags else ""))
    return "\n".join(out)


def help_menu() -> None:
    color = is_tty(sys.stdout)
    red = lambda s: paint(s, "red", color)
    gray = lambda s: paint(s, "gray", color)
    bold = lambda s: paint(s, "bold", color)
    inv = INVOKE
    shell = os.path.basename(os.environ.get("SHELL", ""))
    try:
        enriched = rc_present(rc_path(shell), "installed")  # persisted truth, not the live env flag
    except Exception:
        enriched = False

    def sig(c: Cmd) -> str:
        # collapse a long flag list to "[opts]" so one verbose command can't blow out
        # the whole menu's column width; `help <cmd>` shows every flag in full.
        flags = ["[opts]"] if len(c.flags) > 1 else [flag_brief(f) for f in c.flags]
        return " ".join([c.name, *flags, *[pos_brief(p) for p in c.positionals]])

    grouped = [c for g in MENU_GROUPS for c in g]
    groups = [[by_name(n) for n in g] for g in MENU_GROUPS]
    rest = [c for c in COMMANDS if c.ship and c.name not in grouped]
    if rest:
        groups.append(rest)
    shipless = [
        ("enrich/unenrich", f"{'ON' if enriched else 'OFF'} toggle autocomplete and `{NAME}` alias"),
        ("configure", by_name("configure").summary),
    ]
    w = max(*(len(sig(c)) for g in groups for c in g), *(len(n) for n, _ in shipless))
    table = "\n\n".join("\n".join(f"  {sig(c).ljust(w)}  {c.summary}" for c in g) for g in groups)
    table += "\n\n" + "\n".join(f"  {n.ljust(w)}  {d}" for n, d in shipless)

    file = REPO / CONFIG
    if not file.exists():
        config = red(f"Config: no {CONFIG} found (looked upward from {Path.cwd()})") + gray(
            f" — `{inv} configure` explains how to write one.")
    else:
        try:
            cfg = load_config(file)
        except Exception as e:
            config = f"Config: {file}\n" + red(f"  does not load: {e}")
        else:
            config = f"Config: {file}\n"
            if cfg.desks:
                dw = max(len(d.name) for d in cfg.desks)
                config += "\nDesks\n" + "\n".join(f"  {d.name.ljust(dw)}  {d.src}" for d in cfg.desks) + "\n"
            config += "\nShips\n" + menu_ships(cfg, gray)

    exits = "\n".join(f"  {str(n).rjust(3)}  {what}" for n, what in EXIT_CODES)
    sys.stdout.write(f"""
{bold(f"{CLI}: urbit ship manager")} {gray(f"v{VERSION}")}

Commands

  {gray(f"{inv} help <command>")}

  {gray(f"{inv} <ship> <command> [opts]")}

{table}

Exit codes

{exits}

{config}

""")


def cmd_help(name: str | None = None) -> None:
    if not name:
        return help_menu()
    c = by_name(name)
    W = HELP_WIDTH
    color = is_tty(sys.stdout)
    bold = lambda s: paint(s, "bold", color)
    gray = lambda s: paint(s, "gray", color)
    if not c:
        raise UsageError(None, f'no command "{name}"; {INVOKE} help lists them')
    out: list[str] = [""]
    head = f"{CLI} {c.name}"
    for i, l in enumerate(wrap(f"{head} — {c.summary}", W)):
        out.append(l.replace(head, bold(head)) if i == 0 else l)
    out += ["", usage_line(c), ""]
    if c.flags:
        out.append("Flags")
        w = max(len(flag_brief(f)) for f in c.flags)
        for f in c.flags:
            out += label_wrap("  " + flag_brief(f), w + 2, f.desc, W)
        out.append("")
    if c.positionals:
        out.append("Arguments")
        w = max(len(pos_brief(p)) for p in c.positionals)
        for p in c.positionals:
            out += label_wrap("  " + pos_brief(p), w + 2, p.desc, W)
        out.append("")
    if c.details:
        out += wrap(c.details, W) + [""]
    if c.examples:
        out.append("Examples")
        for e in c.examples:
            out.append("  " + gray(e))
        out.append("")
    sys.stdout.write("\n".join(out) + "\n")


# ═══════════════════════════════════════════════════════════════════════════════
# ENGINE (host-local pty holder)
#
# These run ON the ship's host, invoked as `python3 <this file> __<sub> --sock S`.
# They know nothing about CONFIG, ships, or hosts — they operate on a single unix
# socket. The frontend (above) drives them through Host.exec. `__daemon` forkpty's
# the target command and serves the socket; the rest are thin clients to it.
#
# Wire protocol: a 5-byte header (type:u8, length:u32-be) then `length` payload
# bytes. One framing for both directions.
# ═══════════════════════════════════════════════════════════════════════════════
HDR = struct.Struct("!BI")
C_ATTACH, C_DATA, C_WINCH, C_PING, C_KILL, C_UPGRADE = 1, 2, 3, 5, 6, 7  # 4 was whole-ring capture
C_CAPTURE_AT = 8  # capture ring bytes past a caller-held watermark (0 = the whole ring)
C_LATENCY = 9     # the latency proxy: "" asks its state, "set <listen> <target> <ms>" sets it,
                  # "stop" closes its port (v0.2.1)
S_DATA, S_EXIT, S_SNAPSHOT, S_PONG = 1, 2, 3, 4
S_SNAPSHOT_AT = 5  # reply to C_CAPTURE_AT: 8-byte total-bytes-written + the requested tail
S_LATENCY = 6      # reply to C_LATENCY: DelayProxy.state() text, or "error <why>"
WINSZ = struct.Struct("!HHHH")
RING_MAX = 64 * 1024 * 1024  # scrollback ring cap; oldest bytes drop past this.
# Sized to hold a full noisy rebuild (a `|commit` of an app that ~&-prints every event)
# plus a concurrent dojo writer: 256KB lost a single large burst, 4MB lost the command
# echo mid-build. A window a driver brackets must survive until its next capture.
# (Baked into the running daemon — `engine-upgrade` a ship to apply a new value.)

ATTACH_TAIL = 64 * 1024  # ring bytes replayed to the terminal on attach: ~6 screens.
# A human attaching wants the screen they left; replaying the whole ring cost a terminal
# parse (and an ssh transfer) proportional to uptime — 7.7MB on a prod ship. History is
# `slog`'s job. The cap rides in the C_ATTACH frame, so it moves with the pushed engine.

ATTACH_SLACK = 4 * 1024  # asked for on top of ATTACH_TAIL, and thrown away by the client.
# The daemon cuts at a byte offset, mid-line more often than not. Asking for a little
# more than the cap guarantees +attach_snapshot has something to discard, so the replay
# always opens on a line boundary.

PTY_MAX = 16 * 1024 * 1024  # `.pty` rotation cap; ONE older generation is kept.
# Sized against the cook, not the disk: `--rebuild` is ~4min at this cap (see
# RENDER_COLS) and an escape hatch that cannot be reached is not one.
IDX = struct.Struct("!Qd")   # `.idx` record: (byte offset into .pty, unix time)
IDX_GAP = 0.05  # seconds; don't index a read that lands within this of the last record.
# A record per read made `.idx` larger than the `.pty` it indexes (spinner repaints are
# ~14-byte reads). Records are a sparse map a reader floors into, so one per 50ms costs
# a stamp at most 50ms stale — far below the second-scale questions a slog answers.
# `.pty` is the durable, raw, append-only counterpart of the ring (see the console log
# section): the daemon only appends, the control side cooks. (Both baked into the daemon.)


def die(msg: str) -> None:
    # engine-side fatal: report and exit nonzero. Engine subcommands run on the ship's
    # host, so this lands on the frontend's captured stderr for that exec.
    sys.stderr.write(msg + "\n")
    sys.exit(1)


def send_frame(sock: socket.socket, t: int, data: bytes = b"") -> None:
    sock.sendall(HDR.pack(t, len(data)) + data)


def write_all(fd: int, data: bytes) -> None:
    # os.write may write short; a partial write would silently desync `.pty` from the
    # `.idx` offsets that index it, so loop until the whole chunk lands.
    while data:
        data = data[os.write(fd, data):]


class FrameReader:
    # accumulate bytes off a (possibly non-blocking) socket; yield whole frames.
    def __init__(self) -> None:
        self.buf = bytearray()

    def feed(self, data: bytes):
        self.buf += data
        while len(self.buf) >= HDR.size:
            t, n = HDR.unpack_from(self.buf)
            if len(self.buf) < HDR.size + n:
                break
            payload = bytes(self.buf[HDR.size:HDR.size + n])
            del self.buf[:HDR.size + n]
            yield t, payload


def sock_request(path: str, ctype: int, payload: bytes = b"", want: int | None = None,
                 timeout: float | None = 5.0) -> bytes | None:
    # one round trip to the daemon on `path`: connect, send one frame, and when `want`
    # is set return the payload of the first frame of that type. None when no daemon
    # answers — no socket, connection refused, closed mid-read, or no `want` frame within
    # `timeout`. A fire-and-forget
    # (`want` None) returns b"" once the frame is sent. Every client below is this.
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        s.settimeout(timeout)
        s.connect(path)
        send_frame(s, ctype, payload)
        if want is None:
            return b""
        fr = FrameReader()
        while True:
            chunk = s.recv(65536)
            if not chunk:
                return None
            for t, got in fr.feed(chunk):
                if t == want:
                    return got
    except OSError:  # socket.timeout is an OSError subclass
        return None
    finally:
        s.close()


def engine_ping(path: str) -> tuple[int, int, str] | None:
    # (daemon_pid, child_pid, engine_version) if a daemon answers, else None
    pong = sock_request(path, C_PING, want=S_PONG, timeout=3.0)
    if pong is None:
        return None
    try:
        parts = pong.decode().split()
        return (int(parts[0]), int(parts[1]), parts[2])
    except (IndexError, ValueError):
        return None


def engine_winsize(fd: int) -> bytes:
    try:
        return fcntl.ioctl(fd, termios.TIOCGWINSZ, b"\0" * 8)
    except OSError:
        return WINSZ.pack(24, 80, 0, 0)


def engine_daemonize(logpath: str) -> None:
    # double-fork; setsid between so the final process has no controlling tty
    # (forkpty's child then acquires its own). std fds -> /dev/null / log.
    if os.fork() > 0:
        os._exit(0)
    os.setsid()
    if os.fork() > 0:
        os._exit(0)
    sys.stdout.flush()
    sys.stderr.flush()
    devnull = os.open(os.devnull, os.O_RDONLY)
    log = os.open(logpath, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
    os.dup2(devnull, 0)
    os.dup2(log, 1)
    os.dup2(log, 2)
    os.close(devnull)
    os.close(log)


def engine_run_daemon(path: str, cmd: list[str], winsz: bytes | None) -> None:
    # fresh boot: forkpty the target command, bind the control socket, then serve.
    signal.signal(signal.SIGPIPE, signal.SIG_IGN)
    pid, master = os.forkpty()
    if pid == 0:
        try:
            os.execvp(cmd[0], cmd)
        except OSError as e:
            sys.stderr.write(f"engine: exec {cmd!r} failed: {e}\n")
        os._exit(127)

    if winsz:
        try:
            fcntl.ioctl(master, termios.TIOCSWINSZ, winsz)
        except OSError:
            pass
    os.set_blocking(master, False)

    try:
        os.unlink(path + ".latency")  # a fresh daemon: `run` applies the config's latency
    except OSError:
        pass
    listen = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    listen.bind(path)
    listen.listen(16)
    listen.setblocking(False)
    engine_serve(path, master, pid, listen, bytearray())


def engine_adopt(path: str, master: int, pid: int, listen_fd: int) -> None:
    # resume serving after an in-place upgrade exec (see the C_UPGRADE branch). The
    # pty master, urbit child, and listen socket were all inherited across execv — so
    # NO forkpty, NO bind, NO daemonize: this process is already the daemon, same PID
    # and same urbit child as before, only the python image changed. The previous
    # image handed the scrollback ring over via a sidecar file.
    signal.signal(signal.SIGPIPE, signal.SIG_IGN)
    ring = bytearray()
    try:
        with open(path + ".ring", "rb") as f:
            ring = bytearray(f.read())
        os.unlink(path + ".ring")
    except OSError:
        pass
    os.set_blocking(master, False)
    listen = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM, fileno=listen_fd)
    listen.setblocking(False)
    engine_serve(path, master, pid, listen, ring)


class DelayProxy:
    # The latency proxy: a TCP delay line in front of the ship's http port, so a local
    # ship feels like a hosted one. It never parses HTTP. Each chunk read from either
    # side is written to the other `ms/2` later (±JITTER), so a request in plus its
    # response out costs one `ms` round trip; a streamed response (eyre's SSE channel,
    # a websocket) pays the one-way delay per chunk, in order. Headers, cookies, Host
    # and redirects pass byte for byte. Each connection runs on its own, so requests in
    # flight overlap: this is latency, not bandwidth. ms 0 is off: the port stays up and
    # forwards directly.
    #
    # It lives in the daemon on a thread of its own running an asyncio loop; the
    # daemon's select loop calls `control` with a C_LATENCY payload.
    JITTER = 0.2
    QUEUE = 256  # chunks in flight per direction (64KB each) before reading pauses

    def __init__(self) -> None:
        self.loop: asyncio.AbstractEventLoop | None = None
        self.server: Any = None
        self.listen: int | None = None
        self.target: int | None = None
        self.ms = 0

    def state(self) -> str:
        # "none" (no proxy) or "<listen> <target> <ms>"; ms 0 = off
        return "none" if self.listen is None else f"{self.listen} {self.target} {self.ms}"

    def control(self, msg: str) -> str:
        # "" -> the state; "set <listen> <target> <ms>" -> (re)configure, then the state;
        # "stop" -> close the port ("none"); failures come back as "error <why>"
        parts = msg.split()
        if not parts:
            return self.state()
        if parts == ["stop"]:
            return self.stop()
        if parts[0] != "set" or len(parts) != 4:
            return f"error bad latency control {msg!r}"
        try:
            listen, target, ms = int(parts[1]), int(parts[2]), int(parts[3])
        except ValueError:
            return f"error bad latency control {msg!r}"
        return self.set(listen, target, ms)

    def set(self, listen: int, target: int, ms: int) -> str:
        if listen == target:
            return f"error the proxy can't listen on the ship's own port {target}"
        if listen != self.listen:
            # bind HERE, on the caller's thread, so a taken port is reported at once
            try:
                sock = self._bind(listen)
            except OSError as e:
                return f"error can't listen on :{listen}: {e.strerror or e}"
            self._start_loop()
            fut = asyncio.run_coroutine_threadsafe(self._serve(sock), self.loop)
            try:
                fut.result(5)
            except Exception as e:
                sock.close()
                return f"error can't serve :{listen}: {e}"
            self.listen = listen
        self.target, self.ms = target, max(0, ms)
        return self.state()

    def stop(self) -> str:
        # stop accepting; connections already open finish on their own
        if self.server is not None and self.loop is not None:
            async def close() -> None:
                self.server.close()
            asyncio.run_coroutine_threadsafe(close(), self.loop).result(5)
            self.server = None
        self.listen = self.target = None
        self.ms = 0
        return self.state()

    @staticmethod
    def _bind(port: int) -> socket.socket:
        # dual-stack when the box has it, so `localhost` resolving to ::1 lands too.
        # SO_REUSEADDR lets an upgraded daemon rebind past TIME_WAIT, but on a BSD it
        # also lets a wildcard bind shadow someone's 127.0.0.1 listener: refuse a port
        # that already answers.
        for addr in ("127.0.0.1", "::1"):
            try:
                socket.create_connection((addr, port), timeout=0.5).close()
            except OSError:
                continue
            raise OSError(98, f"something already listens on {addr}:{port}")
        try:
            s = socket.socket(socket.AF_INET6, socket.SOCK_STREAM)
            try:
                s.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 0)
                s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                s.bind(("::", port))
            except OSError:
                s.close()
                raise
        except OSError:
            s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            try:
                s.bind(("0.0.0.0", port))
            except OSError:
                s.close()
                raise
        s.listen(128)
        s.setblocking(False)
        return s

    def _start_loop(self) -> None:
        if self.loop is not None:
            return
        self.loop = asyncio.new_event_loop()
        threading.Thread(target=self.loop.run_forever, name="latency", daemon=True).start()

    async def _serve(self, sock: socket.socket) -> None:
        old, self.server = self.server, await asyncio.start_server(self._conn, sock=sock)
        if old is not None:
            old.close()  # stop accepting on the old port; its open connections finish

    def delay(self) -> float:
        # one way: half the round trip, jittered
        if self.ms <= 0:
            return 0.0
        return self.ms / 2000.0 * random.uniform(1 - self.JITTER, 1 + self.JITTER)

    async def _conn(self, cr: asyncio.StreamReader, cw: asyncio.StreamWriter) -> None:
        try:
            ur, uw = await asyncio.open_connection("127.0.0.1", self.target)
        except OSError:
            cw.close()
            return

        def close() -> None:
            for w in (cw, uw):
                try:
                    w.close()
                except Exception:
                    pass
        await asyncio.gather(self._pipe(cr, uw, close), self._pipe(ur, cw, close),
                             return_exceptions=True)
        close()

    async def _pipe(self, src: asyncio.StreamReader, dst: asyncio.StreamWriter,
                    close: Callable[[], None]) -> None:
        # one direction: a reader stamps each chunk with when it is due, a writer sends
        # it then. Due times never go backwards, so jitter can't reorder bytes.
        loop = asyncio.get_running_loop()
        q: asyncio.Queue = asyncio.Queue(self.QUEUE)

        async def pump() -> None:
            last = 0.0
            while True:
                try:
                    data = await src.read(65536)
                except Exception:
                    data = b""
                last = max(last, loop.time() + self.delay())
                await q.put((last, data))
                if not data:
                    return

        async def send() -> None:
            while True:
                due, data = await q.get()
                wait = due - loop.time()
                if wait > 0:
                    await asyncio.sleep(wait)
                if not data:
                    try:
                        if dst.can_write_eof():
                            dst.write_eof()
                    except Exception:
                        close()
                    return
                dst.write(data)
                await dst.drain()

        reader = asyncio.ensure_future(pump())
        try:
            await send()
        except Exception:
            close()  # the far side is gone: drop both, which ends the other direction too
        finally:
            reader.cancel()


def engine_serve(path: str, master: int, pid: int, listen: socket.socket, ring: bytearray) -> None:
    # the daemon's event loop: pump the pty master <-> attached clients, answer
    # control frames. Entered fresh (engine_run_daemon) or after an in-place swap
    # (engine_adopt) — identical from here on.
    sel = selectors.DefaultSelector()
    sel.register(master, selectors.EVENT_READ, "master")
    sel.register(listen, selectors.EVENT_READ, "listen")

    clients: dict[int, dict] = {}
    # total bytes ever written to the pty since this daemon image started. The ring is
    # the capped TAIL of that stream, so ring[0] sits at absolute offset total-len(ring).
    # A C_CAPTURE_AT caller holds a `total` watermark from before its command and asks
    # for everything past it — so it searches only its own output, not the whole ring.
    total = len(ring)

    # the durable pty tee (see PTY_MAX). Opened BY PATH rather than inherited, so an
    # in-place upgrade needs no handover: C_UPGRADE re-execs this process and we simply
    # reopen and keep appending, unlike the in-memory ring and its `.ring` sidecar.
    tee: dict[str, Any] = {"pty": -1, "idx": -1, "off": 0, "stamp": 0.0, "degraded": ""}

    def tee_fail(what: str, e: Exception) -> None:
        # a full or unwritable disk must NEVER take the ship down: drop the tee, note
        # why, keep serving. The console log is a debugging aid; the pier is the job.
        tee["degraded"] = f"{what}: {e}"
        for k in ("pty", "idx"):
            try:
                if tee[k] >= 0:
                    os.close(tee[k])
            except OSError:
                pass
            tee[k] = -1
        try:
            with open(path + ".log", "a") as f:
                f.write(f"[pty tee degraded — console log stops here: {what}: {e}]\n")
        except OSError:
            pass

    def tee_open() -> None:
        try:
            flags = os.O_WRONLY | os.O_CREAT | os.O_APPEND
            tee["pty"] = os.open(path + ".pty", flags, 0o600)
            tee["idx"] = os.open(path + ".idx", flags, 0o600)
            tee["off"] = os.fstat(tee["pty"]).st_size
            tee["stamp"] = 0.0  # forces the first write to this file to be indexed
        except OSError as e:
            tee_fail("open", e)

    def tee_rotate() -> None:
        # the DAEMON rotates because it is the only writer: it holds the O_APPEND fd, so
        # a rename by anyone else would leave it writing to a detached inode while the
        # new `.pty` stayed empty forever. `.idx` rotates in lockstep — its offsets are
        # into the current `.pty`, so the two must never straddle a rotation.
        for k in ("pty", "idx"):
            os.close(tee[k])
            tee[k] = -1
        for suffix in (".pty", ".idx"):
            os.replace(path + suffix, path + suffix + ".1")
        tee_open()

    def tee_write(data: bytes) -> None:
        if tee["pty"] < 0:
            return
        try:
            if tee["off"] >= PTY_MAX:
                tee_rotate()
                if tee["pty"] < 0:
                    return
            # `.pty` first: a crash between the two costs this chunk's TIMESTAMP, which a
            # reader can interpolate. The reverse would leave `.idx` pointing past EOF.
            off, now = tee["off"], time.time()
            write_all(tee["pty"], data)
            tee["off"] = off + len(data)
            if now - tee["stamp"] >= IDX_GAP:
                write_all(tee["idx"], IDX.pack(off, now))
                tee["stamp"] = now
        except OSError as e:
            tee_fail("write", e)

    tee_open()

    # the latency proxy. Its setting lives in `<sock>.latency` so an in-place upgrade
    # (which re-execs this image and closes its sockets) puts it back; a fresh daemon
    # starts without one (engine_run_daemon deletes it) and `run` applies the config.
    proxy = DelayProxy()
    try:
        with open(path + ".latency") as f:
            saved = f.read().split()
        if len(saved) == 3:
            got = proxy.set(int(saved[0]), int(saved[1]), int(saved[2]))
            if got.startswith("error"):
                with open(path + ".log", "a") as f:
                    f.write(f"[latency proxy not restored: {got}]\n")
    except (OSError, ValueError):
        pass

    def safe(c: dict, t: int, data: bytes = b"") -> bool:
        # client socks are non-blocking for the select read loop, but a frame can be
        # large (a 256KB ring snapshot) and sendall on a non-blocking sock raises
        # EAGAIN once the send buffer fills — which would drop the client mid-frame
        # and hang it. Send blocking with a cap instead; a genuinely stuck client
        # trips the timeout and gets dropped.
        s = c["sock"]
        try:
            s.setblocking(True)
            s.settimeout(15)
            send_frame(s, t, data)
            return True
        except OSError:
            return False
        finally:
            try:
                s.settimeout(None)
                s.setblocking(False)
            except OSError:
                pass

    def drop(fd: int) -> None:
        c = clients.pop(fd, None)
        if not c:
            return
        try:
            sel.unregister(c["sock"])
        except KeyError:
            pass
        try:
            c["sock"].close()
        except OSError:
            pass

    def broadcast(data: bytes) -> None:
        for fd in list(clients):
            if clients[fd]["attached"] and not safe(clients[fd], S_DATA, data):
                drop(fd)

    def shutdown(text: str) -> None:
        # persist the tail of the pty ring to the log BEFORE unlinking the socket, so
        # a failed boot's reason survives (e.g. vere's own "pier is already running"
        # lock refusal). `run` reads this back to tell the user WHY it didn't come up
        # — relying on vere's message, not reinventing a lock check.
        try:
            with open(path + ".log", "a") as f:
                f.write(f"\n[daemon shutdown: {text}]\n---- last pty output ----\n")
                f.write(bytes(ring[-4000:]).decode("utf-8", "replace"))
                f.write("\n---- end ----\n")
        except OSError:
            pass
        for fd in list(clients):
            safe(clients[fd], S_EXIT, text.encode())
            drop(fd)
        for p in (path, path + ".latency"):
            try:
                os.unlink(p)
            except OSError:
                pass

    while True:
        for key, _ in sel.select(timeout=1.0):
            tag = key.data
            if tag == "master":
                try:
                    data = os.read(master, 65536)
                except OSError:
                    data = b""  # EIO when the child is gone
                if not data:
                    try:
                        _, st = os.waitpid(pid, 0)
                    except OSError:
                        st = 0
                    shutdown(f"child exited (status {st})")
                    return
                tee_write(data)  # durable, raw, before the ring gets to evict anything
                ring += data
                total += len(data)
                if len(ring) > RING_MAX:
                    del ring[:len(ring) - RING_MAX]
                broadcast(bytes(data))
            elif tag == "listen":
                conn, _ = listen.accept()
                conn.setblocking(False)
                clients[conn.fileno()] = {"sock": conn, "reader": FrameReader(), "attached": False}
                sel.register(conn, selectors.EVENT_READ, "client")
            else:
                fd = key.fileobj.fileno()
                c = clients.get(fd)
                if not c:
                    continue
                try:
                    chunk = key.fileobj.recv(65536)
                except OSError:
                    chunk = b""
                if not chunk:
                    drop(fd)
                    continue
                for t, payload in c["reader"].feed(chunk):
                    if t == C_PING:
                        safe(c, S_PONG, f"{os.getpid()} {pid} {VERSION}".encode())
                    elif t == C_ATTACH:
                        # payload: 8-byte big-endian cap on how much scrollback to replay.
                        # A terminal only wants the screen it is about to sit in front of
                        # (see ATTACH_TAIL).
                        cap = struct.unpack("!Q", payload[:8])[0]
                        safe(c, S_SNAPSHOT, bytes(ring[len(ring) - min(cap, len(ring)):]))
                        c["attached"] = True
                    elif t == C_CAPTURE_AT:
                        # payload: 8-byte big-endian watermark (a prior `total`). Return
                        # the current total + only ring bytes at/after that offset. If the
                        # watermark predates the ring (output outran RING_MAX), clamp to
                        # the ring start.
                        frm = struct.unpack("!Q", payload[:8])[0]
                        base = total - len(ring)
                        start = min(max(0, frm - base), len(ring))
                        safe(c, S_SNAPSHOT_AT, struct.pack("!Q", total) + bytes(ring[start:]))
                    elif t == C_LATENCY:
                        got = proxy.control(payload.decode("utf-8", "replace"))
                        if payload and not got.startswith("error"):
                            try:
                                if got == "none":
                                    os.unlink(path + ".latency")
                                else:
                                    with open(path + ".latency", "w") as f:
                                        f.write(got + "\n")
                            except OSError:
                                pass
                        safe(c, S_LATENCY, got.encode())
                    elif t == C_DATA:
                        try:
                            os.write(master, payload)
                        except OSError:
                            pass
                    elif t == C_WINCH and len(payload) == WINSZ.size:
                        try:
                            fcntl.ioctl(master, termios.TIOCSWINSZ, payload)
                        except OSError:
                            pass
                    elif t == C_KILL:
                        # urbit forkpty child is a session leader (forkpty setsid'd
                        # it), so signal the whole PROCESS GROUP — king + serf — not
                        # just the king. urbit may ignore/slow-walk SIGTERM, so wait a
                        # bounded grace then escalate to SIGKILL; never block forever on
                        # a waitpid (a non-exiting urbit would wedge the daemon, leaving
                        # the socket up but unanswered).
                        try:
                            os.killpg(pid, signal.SIGTERM)
                        except OSError:
                            pass
                        gone = False
                        for _ in range(80):  # ~8s grace for a clean snapshot
                            try:
                                if os.waitpid(pid, os.WNOHANG)[0] == pid:
                                    gone = True
                                    break
                            except OSError:
                                gone = True
                                break
                            time.sleep(0.1)
                        if not gone:
                            try:
                                os.killpg(pid, signal.SIGKILL)
                                os.waitpid(pid, 0)
                            except OSError:
                                pass
                        shutdown("killed by client")
                        return
                    elif t == C_UPGRADE:
                        # in-place engine swap: re-exec THIS process (same PID) into the
                        # freshly-pushed tool, handing over the pty master, the listen
                        # socket, and the urbit child. urbit NEVER restarts — only the
                        # python image changes, so there is no boot, no lock dance, no
                        # downtime. Ring scrollback crosses via a sidecar file; attached
                        # clients are dropped (the listen socket survives the exec, so
                        # they reconnect against the new image). sys.argv[0] is this
                        # tool's path, whose bytes ensure_self just refreshed — so the
                        # exec runs the NEW code.
                        try:
                            with open(path + ".ring", "wb") as rf:
                                rf.write(bytes(ring))
                        except OSError:
                            pass
                        for cfd in list(clients):
                            drop(cfd)
                        try:
                            os.set_inheritable(master, True)
                            os.set_inheritable(listen.fileno(), True)
                            os.execv(sys.executable,
                                     [sys.executable, sys.argv[0], "__daemon", "--sock", path,
                                      "--adopt", f"{master},{pid},{listen.fileno()}"])
                        except OSError as e:
                            # exec failed: stay alive on the OLD code (the ship keeps
                            # running). The client's version poll sees no change and
                            # falls back to a full restart.
                            try:
                                os.unlink(path + ".ring")
                            except OSError:
                                pass
                            sys.stderr.write(f"engine: in-place upgrade exec failed: {e}\n")


def engine_daemon(sock: str, cmd: list[str], foreground: bool) -> None:
    if engine_ping(sock):
        die(f"daemon already running at {sock}")
    if os.path.exists(sock):
        os.unlink(sock)  # stale socket from a crashed daemon
    if not cmd:
        die("__daemon needs a command after --")
    # ALWAYS give the pty a non-zero window size. urbit's terminal renderer blits
    # the dojo to the screen at boot and BAILS on a 0x0 pty (crud %coup / "bailing
    # out") — which is exactly the headless case (booted by `up` with no tty). Use
    # the booting client's size if it has one, else a sane 24x80 default; attaching
    # clients later send their real size via C_WINCH.
    winsz = engine_winsize(1) if sys.stdout.isatty() else WINSZ.pack(24, 80, 0, 0)
    if not foreground:
        engine_daemonize(sock + ".log")
    engine_run_daemon(sock, cmd, winsz)


def attach_snapshot(ring: bytes) -> bytes:
    # trim a C_ATTACH snapshot to the last ATTACH_TAIL bytes, for a terminal to replay.
    # The daemon already cut the transfer down to size, but at a raw byte offset; this is
    # where the replay is made safe to blit. See ATTACH_SLACK for why it always lands here.
    if len(ring) <= ATTACH_TAIL:
        return ring
    tail = ring[-ATTACH_TAIL:]
    # start on a line boundary: an arbitrary cut lands inside an escape sequence about
    # as often as not, and half a `\x1b[6144;1H` renders as visible garbage.
    cut = tail.find(b"\n")
    if cut >= 0:
        tail = tail[cut + 1:]
    # soft reset + attributes off: the skipped bytes may have set a scroll region, an
    # origin mode or an SGR run that this tail never closes, and inheriting half of one
    # paints the rest of the session wrong. The C_WINCH sent right after attach makes
    # dill repaint the prompt itself, so nothing here has to reconstruct it.
    return b"\x1b[!p\x1b[0m\r\n" + tail


EOT = b"\x04"


def engine_attach(sock: str, detach_byte: int) -> None:
    if not sys.stdin.isatty():
        die("__attach needs a tty on stdin")
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        s.connect(sock)
    except OSError:
        die(f"no daemon at {sock}")
    detach = bytes([detach_byte])
    fd = sys.stdin.fileno()
    old = termios.tcgetattr(fd)
    fr = FrameReader()

    def push_winch(*_):
        try:
            send_frame(s, C_WINCH, engine_winsize(1))
        except OSError:
            pass

    try:
        tty.setraw(fd)
        send_frame(s, C_ATTACH, struct.pack("!Q", ATTACH_TAIL + ATTACH_SLACK))
        push_winch()
        signal.signal(signal.SIGWINCH, push_winch)
        sel = selectors.DefaultSelector()
        sel.register(fd, selectors.EVENT_READ, "in")
        sel.register(s, selectors.EVENT_READ, "sock")
        while True:
            for key, _ in sel.select():
                if key.data == "in":
                    data = os.read(fd, 4096)
                    if not data or detach in data:
                        os.write(1, b"\r\n[detached]\r\n")
                        return
                    if EOT in data:
                        # Ctrl-D is EOF to vere, and vere exits on it: the reflex key for
                        # leaving a terminal would shut the ship down.
                        data = data.replace(EOT, b"")
                        os.write(1, b"\r\n[Ctrl-D would shut the ship down: not sent. "
                                    b"Ctrl-\\ detaches; `exit` stops the ship]\r\n")
                        if not data:
                            continue
                    send_frame(s, C_DATA, data)
                else:
                    chunk = s.recv(65536)
                    if not chunk:
                        os.write(1, b"\r\n[connection closed]\r\n")
                        return
                    for t, payload in fr.feed(chunk):
                        if t == S_SNAPSHOT:
                            os.write(1, attach_snapshot(payload))
                        elif t == S_DATA:
                            os.write(1, payload)
                        elif t == S_EXIT:
                            os.write(1, b"\r\n[" + payload + b"]\r\n")
                            return
    finally:
        termios.tcsetattr(fd, termios.TCSADRAIN, old)
        s.close()


def engine_send(sock: str) -> None:
    if not sock_send(sock, sys.stdin.buffer.read()):
        die(f"no daemon at {sock}")


def sock_capture_at(sock: str, offset: int) -> tuple[int, bytes] | None:
    # (current total, ring bytes past `offset`), or None when no daemon answers.
    got = sock_request(sock, C_CAPTURE_AT, struct.pack("!Q", offset & 0xFFFFFFFFFFFFFFFF),
                       want=S_SNAPSHOT_AT)
    if got is None:
        return None
    return (struct.unpack("!Q", got[:8])[0], got[8:])


def sock_send(sock: str, data: bytes) -> bool:
    # inject bytes into the pty. False when no daemon took them — a SILENT failure
    # here reads downstream as "the dojo refused the line", which sends people
    # hunting the line editor for what is really a dead socket.
    return sock_request(sock, C_DATA, data) is not None


def engine_capture_at(sock: str, offset: int) -> None:
    # ring bytes past `offset` (a prior `total` watermark; 0 = the whole ring). stdout is
    # a 16-hex-digit `total` + "\n" header, then the raw tail; empty when no daemon answers.
    got = sock_capture_at(sock, offset)
    if got is None:
        return
    sys.stdout.write("%016x\n" % got[0])
    sys.stdout.flush()
    sys.stdout.buffer.write(got[1])
    sys.stdout.buffer.flush()


def engine_status(sock: str) -> None:
    pong = engine_ping(sock)
    sys.stdout.write(f"up {pong[0]} {pong[1]} {pong[2]}\n" if pong else "down\n")


def sock_latency(sock: str, msg: str = "") -> str | None:
    # the proxy's state after `msg` (see C_LATENCY), or None when no daemon answers
    got = sock_request(sock, C_LATENCY, msg.encode(), want=S_LATENCY, timeout=10.0)
    return None if got is None else got.decode("utf-8", "replace")


def engine_latency(sock: str, msg: str) -> None:
    got = sock_latency(sock, msg)
    if got is None:
        die(f"no daemon at {sock}")
    sys.stdout.write(got + "\n")


def engine_kill(sock: str) -> None:
    sock_request(sock, C_KILL)


def engine_upgrade(sock: str) -> None:
    # ask the daemon to swap its code in place (re-exec the freshly-pushed tool while
    # keeping urbit + the pty alive)
    sock_request(sock, C_UPGRADE)


def engine_pty_read(sock: str, offset: int) -> None:
    # ship `.pty` bytes past `offset`, plus the `.idx` records covering them.
    #
    # This talks to the FILES, not the daemon: the tee's whole point is that the console
    # survives the process, so a slog from a ship that crashed on the way up is exactly
    # the one worth reading. No socket, no frames, no liveness requirement.
    #
    # stdout is a text header line — `<inode> <size> <nrecs>` — then `nrecs` decimal
    # `<offset> <time>` lines, then the raw pty tail. The index goes as TEXT on purpose:
    # the frontend decodes this pipe with errors="replace" (see local_exec), which would
    # quietly corrupt the arbitrary bytes of a packed f64.
    #
    # inode lets the frontend notice rotation: same inode + larger size = plain growth;
    # a changed inode means `.pty` rotated under it and its watermark is meaningless.
    try:
        st = os.stat(sock + ".pty")
    except OSError:
        sys.stdout.write("0 0 0\n")  # no tee: never booted under this daemon
        return
    recs = b""
    try:
        with open(sock + ".idx", "rb") as f:
            recs = f.read()
    except OSError:
        pass
    # Records at/after `offset`, PLUS the last one before it: the chunk's leading bytes
    # were written at that earlier record's time, and without it they get attributed to
    # the next record and stamped LATER than they happened. That drift is invisible in a
    # rebuild (which starts at 0 and has every record) and shows up only as an
    # incremental cook disagreeing with a rebuilt one.
    prev: str | None = None
    lines: list[str] = []
    for i in range(0, len(recs) - IDX.size + 1, IDX.size):
        off, when = IDX.unpack_from(recs, i)
        if off < offset:
            prev = f"{off} {when:.6f}"
        else:
            lines.append(f"{off} {when:.6f}")
    if prev is not None:
        lines.insert(0, prev)
    data = b""
    if offset < st.st_size:
        try:
            with open(sock + ".pty", "rb") as f:
                f.seek(offset)
                data = f.read()
        except OSError:
            pass
    out = sys.stdout.buffer
    out.write(f"{st.st_ino} {st.st_size} {len(lines)}\n".encode())
    for l in lines:
        out.write(l.encode() + b"\n")
    out.write(data)
    out.flush()


ENGINE_SUBS = {"__daemon", "__attach", "__send", "__capture-at",
               "__status", "__kill", "__upgrade", "__pty-read", "__latency"}


def engine_main(argv: list[str]) -> None:
    # argv[0] = "__<sub>"; the rest carry "--sock <path>" plus per-sub extras.
    sub, rest = argv[0], argv[1:]
    if "--sock" not in rest:
        die(f"{sub}: --sock <path> required")
    i = rest.index("--sock")
    sock = rest[i + 1]
    rest = rest[:i] + rest[i + 2:]
    if sub == "__daemon":
        # adopt mode (post in-place-upgrade exec): inherit the pty master, urbit child,
        # and listen socket from the previous image instead of booting fresh.
        if "--adopt" in rest:
            spec = rest[rest.index("--adopt") + 1]
            master_s, pid_s, listen_s = spec.split(",")
            return engine_adopt(sock, int(master_s), int(pid_s), int(listen_s))
        fg = "--foreground" in rest
        rest = [a for a in rest if a != "--foreground"]
        cmd = rest[1:] if (rest and rest[0] == "--") else rest
        return engine_daemon(sock, cmd, fg)
    if sub == "__attach":
        detach = 0x1c
        if "--detach" in rest:
            detach = int(rest[rest.index("--detach") + 1], 0)
        return engine_attach(sock, detach)
    if sub == "__send":
        return engine_send(sock)
    if sub == "__pty-read":
        return engine_pty_read(sock, int(rest[0]) if rest else 0)
    if sub == "__capture-at":
        return engine_capture_at(sock, int(rest[0]) if rest else 0)
    if sub == "__status":
        return engine_status(sock)
    if sub == "__kill":
        return engine_kill(sock)
    if sub == "__upgrade":
        return engine_upgrade(sock)
    if sub == "__latency":
        return engine_latency(sock, " ".join(rest))
    die(f"unknown engine subcommand {sub!r}")


# ── dispatch (CLI mode only) ──────────────────────────────────────────────────
def main() -> None:
    argv = sys.argv[1:]
    first = argv[0] if argv else None
    # bare `admiral` → the help menu.
    if first is None:
        return help_menu()
    # engine mode: hidden host-local pty subcommands own argv[0]. No config load.
    if first in ENGINE_SUBS:
        return engine_main(argv)
    if first == "help":
        return cmd_help(argv[1] if len(argv) > 1 else None)
    if first in ("-h", "--help"):
        return help_menu()
    # hidden completion subcommand (not in the menu): it owns argv[0].
    if first == "__complete":
        return cmd_complete(argv[1:])
    # commands that take no ship (enrich, unenrich) own argv[0] too; they get no config.
    shipless = by_name(first)
    if shipless and not shipless.ship:
        flags, pos = parse_args(shipless, argv[1:])
        return shipless.run(Parsed(cmd=shipless, selector=None, cfg=None, flags=flags, pos=pos))

    if first == "status":
        # `admiral status` with no ship: every ship in the config.
        status = by_name("status")
        flags, pos = parse_args(status, argv[1:])
        return status.run(Parsed(cmd=status, selector=None, cfg=load_config(), flags=flags, pos=pos))

    selector = argv[0]
    if by_name(selector):
        raise UsageError(None, f"`{selector}` needs a ship first: {INVOKE} <ship> {' '.join(argv)}")
    # no command after the selector → status (the default command).
    subcmd = argv[1] if len(argv) > 1 else "status"
    args = argv[2:]
    if subcmd == "help":
        return cmd_help(args[0] if args else None)
    cmd = by_name(subcmd)
    if not cmd or not cmd.ship:
        subs = "|".join(c.name for c in COMMANDS if c.ship)
        raise UsageError(None, f'Unknown subcommand "{subcmd}" ({subs})  —  try: {INVOKE} help')
    cfg = load_config()
    flags, pos = parse_args(cmd, args)
    if cmd.pier and resolve_ship(selector, cfg).pier is None:
        raise no_pier(resolve_ship(selector, cfg), f"`{cmd.name}`")
    return cmd.run(Parsed(cmd=cmd, selector=selector, cfg=cfg, flags=flags, pos=pos))


def _interrupt(*_: Any) -> None:
    raise KeyboardInterrupt


if __name__ == "__main__":
    # SIGTERM unwinds like Ctrl-C, so a killed dojo drive aborts its command on the
    # way out instead of leaving it running for the next caller.
    signal.signal(signal.SIGTERM, _interrupt)
    try:
        main()
    except KeyboardInterrupt:
        sys.stderr.write("interrupted\n")
        sys.exit(EXIT_INTERRUPTED)
    except subprocess.TimeoutExpired as e:
        sys.stderr.write(f"TIMEOUT after {e.timeout:g}s: {' '.join(map(str, e.cmd or []))[:200]}\n")
        sys.exit(EXIT_TIMEOUT)
    except Exception as e:
        sys.stderr.write(str(e) + "\n")
        sys.exit(getattr(e, "exit_code", EXIT_FAIL))
