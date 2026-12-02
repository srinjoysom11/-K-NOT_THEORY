import L42.Search

/-!
# Splitting one part of the search into subtrees

The volunteer page runs one part of the search (`searchPart`) on several threads at once.  To do
that it cuts the part's search tree at a depth `d` and shares the subtrees below the cut between the
threads.  This file gives the two runs that do it; `searchPart` and `dfs` are not changed.

* `enumPart cfg d` walks part `cfg.r` exactly like `searchPart cfg`, but it does not go below depth
  `d` (depth = number of letters placed, `H + T`).  It returns the counters of the nodes it visited
  and, in search order, the key of every node at depth `d` that the search would go into.
* `subRun cfg d k` rebuilds the node with key `k` by replaying its letters from the root, then runs
  the search below it exactly as `dfs` would.

Why the result is the same as one run of the whole part.  The words are found at depth `N - 1`
(`closeLeaf`), below the cut when `d ≤ N - 2`, so every word is found inside one subtree.  `dfs` visits
the subtrees one after the other, in the order `enumPart` lists them, so the words, listed subtree
after subtree, come in the same order as in `searchPart`.  Every node is counted once: by `enumPart`
if its depth is at most `d`, by the `subRun` of its subtree otherwise; the same holds for the GW3
counters.  The volunteer page adds the counters and joins the word lists; the result is checked
against the native run of the whole part (the audit of every finished batch).

How a node is rebuilt from its key.  The key lists the head letters (newest first), a 6, then the
tail letters (newest first), as the digits of a number in base 7 (`key`).  It does not say in which
order head and tail steps alternated.  That order is not needed: at every node the search extends
the side that `chooseSide` picks, and `chooseSide` depends only on the node.  So the replay starts at
the root, asks `chooseSide` which side to extend, and takes the next letter of that side.  Each step
is checked with the same tests as in `dfs` (the step tests, the part filter at the split depth, and
GW3), so a key that the search would not reach is refused.
-/

namespace L42

/-- the result of `enumPart`: the counters of the nodes down to the cut, and the keys at the cut
    (newest first) -/
structure Enum where
  acc : Acc
  keys : List Nat

/-- `dfs` that stops at depth `d`: a node at depth `d` that `dfs` would go into is counted and its
    key recorded, and the search does not go below it.  Otherwise the same as `dfs`, line by line. -/
def dfsE (cfg : Cfg) (d : Nat) : (fuel : Nat) → (occ : Array Bool) → (s : St) → (e : Enum) → Array Bool × Enum
  | 0, occ, _, e => (occ, e)
  | fuel + 1, occ, s, e =>
    if fuel == 0 then (occ, { e with acc := closeLeaf occ s e.acc })
    else
      let R := fuel + 1
      let side := chooseSide occ cfg.N s R
      if side == 2 then (occ, e)
      else
        [0, 1, 2, 3, 4, 5].foldl (fun (sa : Array Bool × Enum) (dd : Nat) =>
          let occ := sa.1
          let e := sa.2
          match (if side == 0 then headStep occ cfg.N s dd R cfg.plane cfg.aotp else tailStep occ cfg.N s dd R cfg.plane cfg.aotp) with
          | none => (occ, e)
          | some s' =>
            let nx := if side == 0 then s'.hdE else s'.tlE
            let e := { e with acc := { e.acc with nodes := e.acc.nodes + 1 } }
            if s'.H + s'.T == cfg.split && key s' % cfg.M != cfg.r then (occ, e)
            else if s'.H + s'.T == d then (occ, { e with keys := key s' :: e.keys })
            else
              let occ1 := occ.set! nx true
              let acc := e.acc
              let res :=
                if cfg.gwLo ≤ fuel && fuel ≤ cfg.gwHi then
                  let g := gwOk occ1 s' fuel cfg.gwLim
                  let acc := { acc with gwCalls := acc.gwCalls + 1, gwStates := acc.gwStates + g.2,
                                        gwDead := acc.gwDead + (if g.1 then 0 else 1) }
                  if !g.1 then (occ1, { e with acc := acc }) else dfsE cfg d fuel occ1 s' { e with acc := acc }
                else dfsE cfg d fuel occ1 s' e
              (res.1.set! nx false, res.2)) (occ, e)

def occInit : Array Bool := (Array.replicate NS false).set! ORG true
def stInit : St := ⟨0, 0, [ORG], [], [ORG], [], ⟨0, 0, 0⟩, [], 0⟩

/-- the counters of part `cfg.r` down to depth `d`, and the keys of its subtrees at depth `d`, in the
    order in which `searchPart cfg` visits them -/
def enumPart (cfg : Cfg) (d : Nat) : Enum :=
  let e := (dfsE cfg d cfg.N occInit stInit { acc := { nodes := 0, out := [] }, keys := [] }).2
  { e with keys := e.keys.reverse }

/-- the `n` lowest base-7 digits of `k`, lowest first -/
def digits7 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => k % 7 :: digits7 n (k / 7)

/-- the head letters and the tail letters of a node at depth `d` with key `k`, each in the order in
    which they were placed; `none` if `k` is not the key of a node at depth `d` -/
def lettersOfKey (d k : Nat) : Option (List Nat × List Nat) :=
  if k ≥ 7 ^ (d + 1) then none
  else
    let ds := digits7 (d + 1) k
    match ds.idxOf? 6 with
    | none => none
    | some i =>
      let hd := ds.take i
      let td := ds.drop (i + 1)
      if td.any (· == 6) then none else some (hd.reverse, td.reverse)

/-- replay: from the node `s` (occupancy `occ`), place the letters `hs` at the head and `ts` at the
    tail in the order `chooseSide` asks for, with the tests of `dfs`.  Returns the occupancy (the last
    new vertex not yet marked, as in `dfs` before `occ.set!`), the node, and its last new vertex.
    The counters are not kept: those nodes are counted by `enumPart`. -/
def replay (cfg : Cfg) : (steps : Nat) → (occ : Array Bool) → (s : St) → (hs ts : List Nat) →
    Option (Array Bool × St × Nat)
  | 0, _, _, _, _ => none
  | steps + 1, occ, s, hs, ts =>
    let fuel := cfg.N - (s.H + s.T)          -- `dfs` is at this node with `fuel` letters missing
    if fuel ≤ 1 then none
    else
      let R := fuel
      let side := chooseSide occ cfg.N s R
      let next : Option (St × List Nat × List Nat) :=
        if side == 0 then
          match hs with
          | [] => none
          | h :: hs' => (headStep occ cfg.N s h R cfg.plane cfg.aotp).map (·, hs', ts)
        else if side == 1 then
          match ts with
          | [] => none
          | t :: ts' => (tailStep occ cfg.N s t R cfg.plane cfg.aotp).map (·, hs, ts')
        else none
      match next with
      | none => none
      | some (s', hs', ts') =>
        let nx := if side == 0 then s'.hdE else s'.tlE
        if s'.H + s'.T == cfg.split && key s' % cfg.M != cfg.r then none
        else if hs'.isEmpty && ts'.isEmpty then some (occ, s', nx)
        else
          let occ1 := occ.set! nx true
          let f := fuel - 1
          if cfg.gwLo ≤ f && f ≤ cfg.gwHi && !(gwOk occ1 s' f cfg.gwLim).1 then none
          else replay cfg steps occ1 s' hs' ts'

/-- the search below the node with key `k` at depth `d` of part `cfg.r`, exactly as `dfs` runs it
    there (the node itself is counted by `enumPart`, not here); `none` if the search does not reach
    such a node -/
def subRun (cfg : Cfg) (d k : Nat) : Option Acc :=
  if d == 0 || d + 2 > cfg.N then none
  else
    match lettersOfKey d k with
    | none => none
    | some (hs, ts) =>
      match replay cfg d occInit stInit hs ts with
      | none => none
      | some (occ, s', nx) =>
        if key s' != k then none
        else
          let fuel := cfg.N - d
          let occ1 := occ.set! nx true
          let acc : Acc := { nodes := 0, out := [] }
          -- from here on, what `dfs` does with the child `s'` after counting it
          if cfg.gwLo ≤ fuel && fuel ≤ cfg.gwHi then
            let g := gwOk occ1 s' fuel cfg.gwLim
            let acc := { acc with gwCalls := acc.gwCalls + 1, gwStates := acc.gwStates + g.2,
                                  gwDead := acc.gwDead + (if g.1 then 0 else 1) }
            if !g.1 then some acc else some (dfs cfg fuel occ1 s' acc).2
          else some (dfs cfg fuel occ1 s' acc).2

end L42
