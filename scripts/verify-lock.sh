#!/usr/bin/env bash
# Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Benjamin Stanley Frohman
#
# Truth Gate for hypercube-gassmann-lean. Checks that
#  * every theorem-like environment of the paper that carries a label has a lock entry, and every
#    entry's Lean theorems exist in the source;
#  * each paper_claim in HypercubeGassmann/Semantics.lean is an independent transcription (it never mentions
#    formal_claim, the proof-side constants of the development, or the correspondence) carrying the paper path,
#    sha256 and quotes that occur verbatim in the paper;
#  * each intended_correspondence is two-directional and not Iff.rfl / rfl;
#  * each public paper_claim_<id>_holds is (intended_correspondence_<id>).mp formal_claim_<id>_holds, and the
#    formal_claim_<id>_holds proof uses the entry's Lean theorems;
#  * every hash in truth-gate.lock.json matches, including the paper's sha256;
#  * no sorry/admit/native_decide/axiom; lake build passes; only standard axioms are used.
# Never edit Semantics.lean or the lock to make this pass. Exit 0 = pass, 1 = reject.
#   --require-approval   additionally fail unless the lock records an approval.
set -uo pipefail
REQUIRE_APPROVAL=0
[ "${1:-}" = "--require-approval" ] && REQUIRE_APPROVAL=1
cd "$(dirname "$0")/.."
reject() { echo "TRUTH GATE: REJECT $1"; exit 1; }
stage() { echo "== $1"; }
LOCK=truth-gate.lock.json; SEM=HypercubeGassmann/Semantics.lean
[ -f "$LOCK" ] || reject missing-lock
[ -f "$SEM" ] || reject missing-semantics

stage "static checks (independence, no rfl correspondence, provenance, completeness, hashes)"
python3 - "$LOCK" "$SEM" <<'PY' || exit 1
import glob, hashlib, json, re, sys
lock = json.load(open(sys.argv[1], encoding="utf-8")); sem = open(sys.argv[2], encoding="utf-8").read()
def die(m): print("TRUTH GATE: REJECT " + m); sys.exit(1)
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m: die("missing-%s-%s" % (kind, name))
    return m.group(1).rstrip() + "\n"
def strip(s):
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)
helpers = "".join(block("def", n) for n in ["cycDiffs", "sa", "sb"])
if sha(helpers) != lock["transcriptionHelpersSha256"]: die("hash-transcription-helpers")
# the transcription may use Mathlib, core and the paper's own objects (matchings, splices, return map,
# alternating walk, bit-spectrum counts), but never a proof-side constant or the formal statement
FORBIDDEN = [r"formal_claim", r"intended_correspondence", r"_holds", r"_locked", r"\bSemantics\b", r"bcds_H1",
             r"q4Cycle", r"orbit4", r"\bg4\b", r"q4Transitions", r"reflectedGray4", r"final4", r"fiveSplicesPair",
             r"kSpec", r"dihedralSubgroup", r"Stage2", r"Stage3", r"balancedCycle", r"isQ4Edge", r"isQ2Edge", r"xor2"]
paper = lock["paper"]
pbytes = open(paper["path"], "rb").read()
if hashlib.sha256(pbytes).hexdigest() != paper["sha256"]: die("paper-sha256-mismatch")
tex = pbytes.decode("utf-8")
flat = lambda s: re.sub(r"\s+", " ", s)
src = {p: open(p, encoding="utf-8").read() for p in glob.glob("HypercubeGassmann.lean") + glob.glob("HypercubeGassmann/*.lean")}
ids = set(); labels = set()
for e in lock["entries"]:
    i = e["id"]; pub = e["publicTheorem"].split(".")[-1]
    if i in ids: die("duplicate-id-" + i)
    ids.add(i)
    if pub != "paper_claim_%s_holds" % i: die("public-theorem-name-" + i)
    for t in e["leanTheorems"]:
        if not any(re.search(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+(?:[\w.]*\.)?%s\b" % re.escape(t), s, re.M)
                   for p, s in src.items() if not p.endswith("Semantics.lean")):
            die("lean-theorem-not-in-source-" + t)
    pc, fc = block("def", "paper_claim_" + i), block("def", "formal_claim_" + i)
    ic, tl = block("theorem", "intended_correspondence_" + i), block("theorem", pub)
    fh = block("theorem", "formal_claim_%s_holds" % i)
    code = strip(pc)
    for bad in FORBIDDEN:
        if re.search(bad, code): die("alias: paper_claim_%s mentions %s" % (i, bad))
    if not re.search(r"theorem intended_correspondence_%s\s*:\s*formal_claim_%s\s*↔\s*paper_claim_%s\s*:=" % (i, i, i), ic):
        die("correspondence-type-" + i)
    body = ic.split(":=", 1)[1]
    if re.search(r"\bIff\.rfl\b|^\s*rfl\s*$|by\s+rfl\b|by\s+exact\s+rfl\b|\bIff\.of_eq\b|⟨id, id⟩|Iff\.intro id id|\bIff\.refl\b", body, re.M):
        die("rfl-correspondence-" + i)
    if "constructor" not in body: die("correspondence-not-two-directional-" + i)
    if not re.search(r"theorem %s\s*:\s*paper_claim_%s\s*:=\s*intended_correspondence_%s\.mp\s+formal_claim_%s_holds\b" % (pub, i, i, i), tl):
        die("public-theorem-not-via-mp-" + i)
    if not re.search(r"theorem formal_claim_%s_holds\s*:\s*formal_claim_%s\s*:=" % (i, i), fh): die("formal-holds-type-" + i)
    for t in e["leanTheorems"]:
        if not re.search(r"(?<![\w.])(?:[\w.]*\.)?%s\b" % re.escape(t), fh.split(":=", 1)[1]):
            die("formal-holds-does-not-use-%s-in-%s" % (t, i))
    if re.search(r"\bpaper_claim_%s\b" % i, fc): die("formal-claim-mentions-paper-claim-" + i)
    if flat(pc.split(":=", 1)[1]) == flat(fc.split(":=", 1)[1]): die("paper-claim-equals-formal-claim-" + i)
    if sha(pc) != e["paperClaimSha256"]: die("hash-paperClaim-" + i)
    if sha(fc) != e["formalClaimSha256"]: die("hash-formalClaim-" + i)
    if sha(ic) != e["correspondenceSha256"]: die("hash-correspondence-" + i)
    if sha(tl) != e["publicTheoremSha256"]: die("hash-publicTheorem-" + i)
    docm = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    if not docm: die("missing-provenance-doc-" + i)
    doc = docm.group(1)
    if "@paper: " + paper["path"] not in doc: die("provenance-paper-" + i)
    if "@sha256: " + paper["sha256"] not in doc: die("provenance-sha-" + i)
    if not e["quotes"]: die("no-quote-" + i)
    for q in e["quotes"]:
        if '@quote: "%s"' % q not in doc: die("quote-not-in-Semantics-%s: %s" % (i, q))
        if q not in tex: die("quote-not-in-paper-%s: %s" % (i, q))
    for l in e["paperLabels"]:
        if "\\label{%s}" % l not in tex: die("paper-label-missing-" + l)
        labels.add(l)
# completeness: every theorem/lemma/proposition/corollary of the paper that carries a label is locked
stated = set(re.findall(r"\\begin\{(?:theorem|corollary|proposition|lemma)\}[^\n]*\n\\label\{([^}]+)\}", tex))
if not stated: die("paper-statement-list-not-found")
missing = sorted(stated - labels)
if missing: die("paper-states-theorem-but-no-lock-entry: " + ", ".join(missing))
print("static checks: PASS (%d entries; %d labelled theorem-like statements in the paper, all locked)" % (len(lock["entries"]), len(stated)))
print("paper sha256: " + paper["sha256"])
print("approval status: " + lock["approval"]["status"])
PY

if [ "$REQUIRE_APPROVAL" = 1 ]; then
  stage "require-approval: the lock must record an approval"
  python3 - "$LOCK" <<'PY2' || reject approval-not-recorded
import json, sys
lock = json.load(open(sys.argv[1], encoding="utf-8"))
st = lock["approval"]["status"]
if not st.startswith("APPROVED"):
    print("approval status is not APPROVED: " + st); sys.exit(1)
for e in lock["entries"]:
    if not e["approval"].startswith("APPROVED"):
        print("entry not approved: " + e["id"]); sys.exit(1)
print("approval recorded: " + st + " (%d entries)" % len(lock["entries"]))
PY2
fi

stage "scan: sorry / admit / native_decide / axiom in every tracked .lean file (comment-aware)"
python3 certificates/tools/sorry_scan.py || reject forbidden-token

stage "lake build (Mathlib from cache)"
lake exe cache get || reject mathlib-cache-failed
lake build 2>&1 | tee /tmp/hg_lake_build.log
[ "${PIPESTATUS[0]}" -eq 0 ] || reject lake-build-failed
if grep -Eq "declaration uses 'sorry'|error:" /tmp/hg_lake_build.log; then reject lake-build-reported-error-or-sorry; fi

stage "axiom audit of every locked theorem and correspondence"
lake env lean scripts/TruthGateAudit.lean > /tmp/hg_truthgate_axioms.txt 2>&1 || { cat /tmp/hg_truthgate_axioms.txt; reject axiom-audit-failed; }
python3 - /tmp/hg_truthgate_axioms.txt "$LOCK" <<'PY3' || reject nonstandard-axioms
import json, re, sys
text = open(sys.argv[1], encoding="utf-8").read()
lock = json.load(open(sys.argv[2], encoding="utf-8"))
ok = re.compile(r"depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*)?\]$|does not depend on any axioms$")
lines = []
for l in text.splitlines():
    if lines and l[:1].isspace(): lines[-1] += " " + l.strip()
    else: lines.append(l)
lines = [l for l in lines if l.strip()]
bad = [l for l in lines if not ok.search(l)]
names = {e["publicTheorem"] for e in lock["entries"]}
names |= {"HypercubeGassmann.Semantics.intended_correspondence_" + e["id"] for e in lock["entries"]}
seen = {m.group(1) for l in lines for m in [re.match(r"'([^']+)' ", l)] if m}
print(f"axiom audit: {len(lines)} reports, {len(bad)} not a standard-axiom report")
for l in lines: print("  " + l)
for b in bad: print("BAD:", b)
if "sorryAx" in text: print("sorryAx present"); sys.exit(1)
if names - seen: print("missing reports for:", sorted(names - seen)); sys.exit(1)
sys.exit(1 if bad else 0)
PY3
echo "TRUTH GATE PASS at $(git rev-parse HEAD) toolchain $(cat lean-toolchain)"
