import L42.Targets
open L42

/-- usage: check42 N R
    Runs part R of the search for length N with the configuration `rcMain` (that is, `runPart rcMain N R`),
    prints the returned words, and for every target t with N < t.L prints the value of
    `checkPart2 t rcMain N R` (= `(runPart rcMain N R).out.all (sepW t)`, by definition) as
      RESULT n=N r=R m=M target=K ok=B
    followed by a line with the node count. -/
def main (args : List String) : IO UInt32 := do
  match args.map String.toNat! with
  | [N, R] =>
    let acc := runPart rcMain N R
    for w in acc.out.reverse do
      IO.println (String.mk (w.map fun d => "ewnsud".toList.getD d (Char.ofNat 63)))
    for t in targets do
      if N < t.L then
        let ok := acc.out.all (sepW t)          -- = checkPart2 t rcMain N R
        IO.eprintln s!"RESULT n={N} r={R} m={rcMain.parts N} target={t.name} ok={ok}"
    IO.eprintln s!"N={N} part={R}/{rcMain.parts N} nodes={acc.nodes} words={acc.out.length} gwCalls={acc.gwCalls} gwDead={acc.gwDead} gwStates={acc.gwStates}"
    return 0
  | _ => IO.eprintln "usage: check42 N R"; return 2
