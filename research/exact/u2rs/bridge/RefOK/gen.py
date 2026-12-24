#!/usr/bin/env python3
"""Write RefOK/K<i>/D<d>.lean (the cells), RefOK/K<i>.lean (target i assembled) for every prime target."""
import pathlib, re
here = pathlib.Path(__file__).resolve().parent
t = (here.parents[2] / "lean44" / "L42" / "Targets.lean").read_text(encoding="utf-8")
body = t[t.index("def targets"):t.index("def rcMain")]
targets = re.findall(r'⟨"([^"]+)",\s*(\d+), (\[.*?\]), (true|false)⟩', body)

def inverse(M, p):
    k = len(M)
    a = [[M[i][j] % p for j in range(k)] + [int(i == j) for j in range(k)] for i in range(k)]
    for c in range(k):
        r = next(r for r in range(c, k) if a[r][c] % p)
        a[c], a[r] = a[r], a[c]
        v = pow(a[c][c], -1, p)
        a[c] = [x * v % p for x in a[c]]
        for r in range(k):
            if r != c:
                a[r] = [(x - a[r][c] * y) % p for x, y in zip(a[r], a[c])]
    return [row[k:] for row in a]

HEAD = "set_option autoImplicit false\nset_option maxRecDepth 100000\n\nnamespace RefOK\n"
for i, (name, L, quandles, prime) in enumerate(targets):
    if prime != "true":
        continue
    (here / f"K{i}").mkdir(exist_ok=True)
    for d in range(6):
        s = f"import RefOK.Core\n\n{HEAD}"
        for j in range(6):
            s += f"theorem c_{i}_{d}_{j} : cell {i} {d} {8 * j} = true := by decide +kernel\n"
        (here / f"K{i}" / f"D{d}.lean").write_text(s + "\nend RefOK\n", encoding="utf-8")
    s = "".join(f"import RefOK.K{i}.D{d}\n" for d in range(6))
    s += f"\n/-! {name}: its reference polygon passes the quandle check (`U2rsBridge.RefOK`, unfolded). -/\n\n{HEAD}"
    s += f"open Lean42 Lean42.Spec Lean42.MathPath L42 L42.Col\n\n"
    s += f"theorem cells_{i} : ∀ d, d < 6 → ∀ j, j < 6 → cell {i} d (8 * j) = true := by\n  intro d hd j hj\n  match d, j, hd, hj with\n"
    for d in range(6):
        for j in range(6):
            s += f"  | {d}, {j}, _, _ => exact c_{i}_{d}_{j}\n"
    qs = re.findall(r"⟨(\d+), (\d+), (\[\[.*?\]\])⟩, \[(\d+(?:, \d+)*)\]", quandles)
    valid = []
    for n, (p, k, rows, allowed) in enumerate(qs):
        p, k = int(p), int(k)
        S = inverse(eval(rows), p)
        lit = ", ".join("![" + ", ".join(f"({x} : ZMod {p})" for x in r) + "]" for r in S)
        al = f"[{allowed}]"
        q = f"⟨{p}, {k}, {rows}⟩"
        s += (f"\ntheorem valid_{i}_{n} : LQValid {q} ∧ ∀ v ∈ {al}, {p} ^ {k} < v :=\n"
              f"  ⟨⟨by decide, ![{lit}], by decide⟩, by decide⟩\n")
        valid.append((q, al, n))
    s += (f"\ntheorem ref_{i} : ∀ qa ∈ (knot {i}).qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 (word {i}) = true ∧\n"
          f"    ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v := by\n"
          f"  intro qa hqa\n  have hc := refCheck_of_cells {i} cells_{i} qa hqa\n"
          f"  have e : (knot {i}).qs = [{', '.join(f'({q}, {al})' for q, al, _ in valid)}] := rfl\n"
          f"  rw [e] at hqa\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa\n"
          f"  rcases hqa with {' | '.join(['rfl'] * len(valid))}\n")
    for q, al, n in valid:
        s += f"  · exact ⟨valid_{i}_{n}.1, hc, valid_{i}_{n}.2⟩\n"
    s += f"\n#print axioms ref_{i}\n\nend RefOK\n"
    (here / f"K{i}.lean").write_text(s, encoding="utf-8")
