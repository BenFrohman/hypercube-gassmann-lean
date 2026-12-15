#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Benjamin Stanley Frohman
"""Regenerate truth-gate.lock.json from HypercubeGassmann/Semantics.lean and the paper.

Run only when a locked statement or the paper changes (TRUTH_GATE.md); approval is recorded under the
standing rule of 2026-12-15. Never run it to make a red gate green: a hash mismatch means a statement
or the paper changed.
"""
import hashlib, json, re, subprocess, sys

SEM_PATH = "HypercubeGassmann/Semantics.lean"
PAPER = "paper/hypercube-gassmann.tex"
NS = "HypercubeGassmann.Semantics."
D = json.load(open("scripts/lock_data.json", encoding="utf-8"))
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open(SEM_PATH, encoding="utf-8").read()


def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"


def quotes(i):
    m = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    return re.findall(r'@quote: "(.*)"', m.group(1))


helpers = "".join(block("def", n) for n in ["cycDiffs", "sa", "sb"])
try:
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"]).decode().strip()
except Exception:
    commit = "unknown"
lock = {
    "schema": 2,
    "repo": "BenFrohman/hypercube-gassmann-lean",
    "toolchain": open("lean-toolchain").read().strip(),
    "semantics": SEM_PATH,
    "generatedAtCommit": commit,
    "approval": {
        "status": "APPROVED UNDER STANDING RULE OF 2026-12-15",
        "approver": "Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)",
        "rule": "Standing rule of 2026-12-15 (4:44 PM CT): no paper waits on a separate own-words approval; a "
                "paper_claim is recorded as approved once the paper is verified to match the repo's proven Lean "
                "statements.",
        "verifiedAgainst": "f19f1396 (Truth Gate run 49668699705, Lean CI run 49668699846, Paper PDF run "
                           "49668699902) and the full-strength lock PR on top of it; the paper file is unchanged "
                           "(sha256 below)",
        "note": "The kernel certifies only that the Lean development inhabits the locked, independently "
                "transcribed statements.",
    },
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read())},
    "transcriptionHelpersSha256": sha(helpers.encode()),
    "entries": [],
}
for i in D["order"]:
    lock["entries"].append({
        "id": i, "approval": "APPROVED UNDER STANDING RULE OF 2026-12-15",
        "leanTheorems": D["LT"][i], "publicTheorem": NS + "paper_claim_%s_holds" % i,
        "paperLabels": D["LABELS"][i], "status": D["NOTES"][i], "quotes": quotes(i),
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "publicTheoremSha256": sha(block("theorem", "paper_claim_%s_holds" % i).encode()),
    })
with open("truth-gate.lock.json", "w", encoding="utf-8") as f:
    json.dump(lock, f, indent=2, ensure_ascii=False)
    f.write("\n")
print("wrote truth-gate.lock.json with %d entries" % len(lock["entries"]))
