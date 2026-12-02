import L42.Targets
open L42

/-- usage: check42 N R [P]
    With P = 1 the configuration is `rcPlane` (the DMON9 plane test on; bounds from these runs assume
    Lemma 3).  With P = 2 it is `rcAotp` (the per-plane travel test, no hypothesis), with P = 3 it is
    `rcPlaneAotp` (both; assumes Lemma 3).  Otherwise it is `rcMain`:
    runs part R of the search for length N with the configuration `rcMain` (that is, `runPart rcMain N R`),
    prints the returned words, and for every target t with N < t.L prints the value of
    `checkPart2 t rcMain N R` (= `(runPart rcMain N R).out.all (sepW t)`, by definition) as
      RESULT n=N r=R m=M target=K ok=B
    followed by a line with the node count. -/
def main (args : List String) : IO UInt32 := do
  let args := args.map String.toNat!
  let (args, rc, nm) := match args with
    | [N, R, 1] => ([N, R], rcPlane, "rcPlane")
    | [N, R, 2] => ([N, R], rcAotp, "rcAotp")
    | [N, R, 3] => ([N, R], rcPlaneAotp, "rcPlaneAotp")
    | a => (a, rcMain, "rcMain")
  match args with
  | [N, R] =>
    IO.eprintln s!"CFG {nm}"
    let acc := runPart rc N R
    for w in acc.out.reverse do
      IO.println (String.mk (w.map fun d => "ewnsud".toList.getD d (Char.ofNat 63)))
    for t in targets do
      if N < t.L then
        let ok := acc.out.all (sepW t)          -- = checkPart2 t rc N R
        IO.eprintln s!"RESULT n={N} r={R} m={rc.parts N} target={t.name} ok={ok}"
    IO.eprintln s!"N={N} part={R}/{rc.parts N} nodes={acc.nodes} words={acc.out.length} gwCalls={acc.gwCalls} gwDead={acc.gwDead} gwStates={acc.gwStates}"
    return 0
  | _ => IO.eprintln "usage: check42 N R [1|2|3]"; return 2
