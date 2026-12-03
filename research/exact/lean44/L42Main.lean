import L42.Search

/-- usage: search42 N split M r [gwLo gwHi gwLim plane(0/1) aotp(0/1) face(0/1)]; prints the words (letters e w n s u d), then the node
    count on stderr -/
def main (args : List String) : IO Unit := do
  let a := args.map String.toNat!
  let g := fun i d => a.getD i d
  let cfg : L42.Cfg := ⟨g 0 0, g 1 0, g 2 1, g 3 0, g 4 1000, g 5 0, g 6 100000, g 7 0 == 1, g 8 0 == 1, g 9 0 == 1⟩
  let acc := L42.searchPart cfg
  for w in acc.out.reverse do
    IO.println (String.mk (w.map fun d => "ewnsud".toList.getD d (Char.ofNat 63)))
  IO.eprintln s!"N={cfg.N} part={cfg.r}/{cfg.M} nodes={acc.nodes} words={acc.out.length} gwCalls={acc.gwCalls} gwDead={acc.gwDead} gwStates={acc.gwStates}"
