"""Replay the proof embedded in the supplied PDF, then the external checks.
Python 3.12, pypdf 6.10.0. Give the path of the Lean 4.19.0 executable
as the first argument if it is not on PATH. No network access required.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from pypdf import PdfReader

root = Path(__file__).resolve().parent
paper = root.parent
lean = sys.argv[1] if len(sys.argv) > 1 else "lean"
pdf = paper / "To-Recognize-One.pdf"
src = "ToRecognizeOne.lean"

def check(b, msg):
    if not b:
        raise RuntimeError(msg)

def digest(b):
    return hashlib.sha256(b).hexdigest()

check(digest(pdf.read_bytes()) == "48448ae7430062bacbf0e777b9cbbf7c611226b10c0194db9825c173526885c9", "PDF hash")
doc = PdfReader(pdf)
check(len(doc.pages) == 1 and list(doc.attachments) == [src], "PDF structure")
data, = doc.attachments[src]
anns = [x.get_object() for x in doc.pages[0]["/Annots"]]
note, = [a["/FS"] for a in anns if a["/Subtype"] == "/FileAttachment"]
check(note["/F"] == src and note["/EF"]["/F"].get_data() == data == (paper/src).read_bytes(), "proof differs")
check(digest(data) == "1c4a1263299a5d45b7cef0299a8b5de100415397ba716dd8dac45a1b6709dda6", "Lean hash")
print("One page. Proof annotation = named attachment = standalone Lean file.", flush=True)
print("Attachment:", len(data), "bytes", digest(data), flush=True)
reports = {"ToRecognizeOne":322, "Domain":4, "Logic":4, "Paper":9, "Units":2, "Groups":3, "RankOne":7, "FiniteAudit":6, "SharpCases":6, "Infinite":16, "Symmetry":6, "Joint":4, "Exact":7, "Small":9, "QuantifierAudit":6, "UnitAudit":6, "TableAudit":1, "Printed":10}
allowed = {"propext", "Classical.choice", "Quot.sound"}

with TemporaryDirectory(prefix="rank-audit-") as d:
    work = Path(d)
    env = dict(os.environ, LEAN_PATH=d)
    def run(*args):
        result = subprocess.run([lean, *args], cwd=work, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        check(result.returncode == 0, result.stdout)
        return result.stdout.strip()
    version = run("--version")
    print(version, flush=True)
    check("version 4.19.0," in version, "Use Lean 4.19.0")
    (work/src).write_bytes(data)
    deps = run("--deps", src).splitlines()
    check(len(deps) == 1 and Path(deps[0]).name == "Init.olean", "unexpected import")
    for mod,count in reports.items():
        fn = mod+".lean"
        if fn != src:
            (work/fn).write_bytes((root/fn).read_bytes())
        out = run("-j1", "-t0", "-DwarningAsError=true", "-o", mod+".olean", fn)
        lines = out.splitlines()
        check(len(lines) == count, out)
        used, names = set(), set()
        for line in lines:
            match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
            check(match is not None, line)
            names.add(match[1])
            if match[2]:
                used.update(match[2].split(", "))
        check(used <= allowed, used)
        if mod == "ToRecognizeOne":
            check({"ToRecognizeOne."+i for i in ("recognition","obstruction","recovery","sharp","finiteRecognition","twoOnThree","rankFour","spectrum","exactRank","quantifiers","joint23","three","seven")} <= names, names)
        if mod == "QuantifierAudit":
            check({"QuantifierAudit.display", "QuantifierAudit.printedMinima"} <= names, names)
        if mod == "Printed":
            check({"Printed.bounds","Printed.threeLetters","Printed.sevenLetters","Printed.model",
                   "Printed.joint23","Printed.renameBest","Printed.adjoined"}<=names,names)
        if mod == "TableAudit":
            check(names=={"TableAudit.table"},names)
        if mod == "UnitAudit":
            check({"UnitAudit.recognition", "UnitAudit.seven", "UnitAudit.meaning"} <= names, names)
        if mod == "Paper":
            check({"PaperAudit."+i for i in ("recognition","recovery","bad_table")} <= names, names)
        print(fn, len(lines), "reports,", len(names), "names,", sorted(used), flush=True)
        print("  SHA256",digest((work/fn).read_bytes()),flush=True)
    (work/"Kernel.lean").write_bytes((root/"Kernel.lean").read_bytes())
    replay = run("-j1", "-t0", "-DwarningAsError=true", "--run", "Kernel.lean", lean)
    print(replay, flush=True)
    check(replay.endswith("Kernel replay passed."), replay)

    # Reject changed claims on an ephemeral copy. The proof of rank five
    # should not accidentally survive a replacement of five by four.
    # The ten original mutations concern a hash-pinned prefix only.
    # The complete attachment was replayed above.
    prefix = data.decode("utf-8").split("/-! A rank-two test separating idempotent letters",1)[0].rstrip()+"\n"
    check(digest(prefix.encode()) == "bc8fe13b7f0f493b68dee52ac28c318199d7c7f261b489a44761042ae4c9ccec",
          "prefix differs")
    lines = prefix.splitlines()
    last = next(i for i,t in enumerate(lines) if t == "namespace ToRecognizeOne")
    targets = []
    for old, new in [
        ("X.val i * Y.val j", "X.val i + Y.val j"),
        ("φ.depth = 5","φ.depth = 4"),
        ("φ.depth = 4","φ.depth = 3"),
        ("φ.depth = 4","φ.depth = 3"),
        ("4 ≤ k → RankJump.identifies k θ", "3 ≤ k → RankJump.identifies k θ"),
        ("φ.depth = 2","φ.depth = 1"),
        ("x.val i = 1","x.val i = 2"),
        ("2 ≤ k → ∃ (p", "1 ≤ k → ∃ (p"),
        ("→ 2 ≤ q.depth :=", "→ 3 ≤ q.depth :=")]:
        row = next(i for i,t in enumerate(lines) if i+1 not in targets and old in t and (i>last or old.startswith("X.val")))
        targets.append(row+1)
        lines[row] = lines[row].replace(old,new)
    (work/"Mutant.lean").write_bytes(("\n".join(lines)+"\n").encode())
    failed = subprocess.run([lean,"-j1","-t0","-DwarningAsError=true","Mutant.lean"],
                            cwd=work, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    loc = re.findall(r"Mutant\.lean:(\d+):\d+: error:", failed.stdout)
    # Each altered statement has a specific failing proof step in this pinned source.
    expected = [row + delta for row, delta in zip(sorted(targets), [0, 5, 3, 9, 1, 7, 4, 12, 2], strict=True)]
    # Changing the rank-one threshold in spectrum also breaks exactRank.
    use = next(i+1 for i,t in enumerate(lines) if "(hθ k g)" in t)
    expected.append(use)
    check(failed.returncode != 0 and sorted(set(map(int, loc))) == expected, failed.stdout)
    print("Mutated claim lines:", sorted(targets), flush=True)
    print("Negative control rejected at:", ", ".join(loc), flush=True)
    # Corrupt only the final equivalence with all its dependencies intact.
    main = prefix
    old = "(4 ≤ k ∧ 1 ≤ r) := by"
    check(main.count(old) == 1, old)
    (work/"BadMinimum.lean").write_bytes(main.replace(old, "(4 ≤ k ∧ 2 ≤ r) := by").encode())
    rejected = subprocess.run([lean,"-j1","-t0","-DwarningAsError=true","BadMinimum.lean"],
                              cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8")
    step = next(i+1 for i,t in enumerate(lines) if t == "    split at bound <;> omega")
    check(rejected.returncode != 0 and f"BadMinimum.lean:{step}:" in rejected.stdout
          and "omega" in rejected.stdout, rejected.stdout)
    print("Stronger minimum alone rejected on line", step, flush=True)
    # Keep all compiled dependencies and alter the independent typed statements.
    unit = (work/"UnitAudit.lean").read_text("utf8")
    check(unit.count("full.rank = 3")==unit.count("→ 2 ≤ p.rank")==1, "unit targets")
    bad = unit.replace("full.rank = 3","full.rank = 2").replace("→ 2 ≤ p.rank","→ 3 ≤ p.rank")
    (work/"BadUnit.lean").write_bytes(bad.encode())
    rejected = subprocess.run([lean,"-j1","-t0","-DwarningAsError=true","BadUnit.lean"],
                              cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8")
    loc = re.findall(r"BadUnit\.lean:(\d+):\d+: error:", rejected.stdout)
    check(rejected.returncode != 0 and sorted(set(map(int,loc))) == [35,55,99], rejected.stdout)
    print("Two altered unit/monoid bounds rejected at:", ", ".join(loc), flush=True)
    printed = (work/"Printed.lean").read_text("utf8")
    edits = [("best s (fun k => k=4 ∨ k=5) 1 2","best s (fun k => k=4 ∨ k=5) 1 1"),
             ("best Seven.s (fun k => k=2 ∨ k=3) 2 2","best Seven.s (fun k => k=2 ∨ k=3) 1 2")]
    for left,right in edits:
        check(printed.count(left)==1,left)
        printed=printed.replace(left,right)
    (work/"BadPrinted.lean").write_bytes(printed.encode())
    rejected = subprocess.run([lean,"-j1","-t0","-DwarningAsError=true","BadPrinted.lean"],
                              cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8")
    loc = re.findall(r"BadPrinted\.lean:(\d+):\d+: error:", rejected.stdout)
    # Changing sevenLetters also breaks its use in adjoined.
    check(rejected.returncode != 0 and sorted(set(map(int,loc))) == [140,165,166,262],rejected.stdout)
    print("Two altered simultaneous minima rejected at:", ", ".join(loc), flush=True)
    # Mutate the two new statements independently of the original controls.
    printed = (work/"Printed.lean").read_text("utf8")
    for claim in ("best RankLower.s (fun k => k = 2 ∨ k = 3) 2 2",
                  "best TableAudit.times (fun k => k=2 ∨ k=3) 2 2"):
        check(printed.count(claim) == 1, claim)
        printed = printed.replace(claim, claim[:-1]+"1")
    (work/"BadTransport.lean").write_bytes(printed.encode())
    rejected = subprocess.run([lean,"-j1","-t0","-DwarningAsError=true","BadTransport.lean"],
                              cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8")
    loc = re.findall(r"BadTransport\.lean:(\d+):\d+: error:", rejected.stdout)
    check(rejected.returncode != 0 and sorted(set(map(int,loc))) == [176,182,262], rejected.stdout)
    print("Two altered joint counts rejected at:", ", ".join(loc), flush=True)
print("All Lean checks passed.", flush=True)
subprocess.run([sys.executable, "-B", "-X", "utf8", str(root/"finite.py")], check=True)
subprocess.run([sys.executable, "-B", "-X", "utf8", str(root/"additional.py")], check=True)
subprocess.run([sys.executable, "-B", "-X", "utf8", str(root/"seven.py")], check=True)
print("All checks passed.", flush=True)
