import U2rs.Proofs.Geometry
import U2rs.Proofs.Basic
import L42.Search
/-! # The abstraction relation `Rel` and the invariant `Inv`

`Inv s` is a property of the Rust state `s : Search` alone: array lengths, ranges of the counters, positions
inside the table, epoch counters of the walk that do not wrap.

`Rel s occ st` says that the Rust state `s` is a faithful picture of the L42 state `st` and the L42 occupancy
array `occ`.  L42 lists are newest first.  The Rust arrays `pb` (positions) and `lb` (letters) are indexed
from the origin of the word, at offset `OFS = 60`: head index `k` (`0 <= k <= H`) is at `60 + k`; tail index
`k` (`0 <= k <= T`, counted back from the origin) is at `60 - k`.
-/
open Aeneas Aeneas.Std Result

namespace U2rs

abbrev Srch := u2rs.search.Search

/-- `Inv s`: what must hold of every Rust state that the search visits (no L42 object is mentioned). -/
structure Inv (s : Srch) : Prop where
  /-- the tables `occ`, `cinf`, `allowed` have `NS = 131072` entries -/
  occ_len : s.occ.val.length = 131072
  cinf_len : s.cinf.val.length = 131072
  allowed_len : s.allowed.val.length = 131072
  /-- `N <= 48` (and `N >= 2`), so no `i32` overflows: all coordinates are in `[-48, 48]` -/
  n_rng : 2 ≤ s.c.n.val ∧ s.c.n.val ≤ 48
  /-- head and tail letter counts -/
  nh_rng : 0 ≤ s.nh.val
  nt_rng : 0 ≤ s.nt.val
  nht_rng : s.nh.val + s.nt.val ≤ s.c.n.val
  /-- the per-axis letter counts -/
  cnt_rng : ∀ j (h : j < s.cnt.val.length), 0 ≤ (s.cnt.val[j]).val ∧ (s.cnt.val[j]).val ≤ 1000
  /-- every placed position is a valid table index -/
  pos_rng : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val →
    0 ≤ (s.pb.val[(60 + k).toNat]!).val ∧ (s.pb.val[(60 + k).toNat]!).val < 131072
  /-- the obligation tables stay inside their arrays -/
  nobs_rng : s.nobs.val ≤ 224
  npend_rng : ∀ j (h : j < s.npend.val.length), (s.npend.val[j]).val ≤ 224
  /-- the epoch counters of the walk do not wrap -/
  ep_rng : s.gw.gh_ep.val + 2 < 4294967296 ∧ s.gw.wg_epc.val + 2 < 4294967296

/-- Letter `a` of an L42 list, as an integer (default 7 outside the list, as `getD _ 7` in L42). -/
def lgb (l : List Nat) (i : Nat) : Int := (l[i]! : Nat)

/-- `Rel s occ st`: the Rust state `s` shows the L42 state `st` and occupancy `occ`.  `N` is the length. -/
structure Rel (s : Srch) (occ : Array Bool) (st : L42.St) (N : Nat) : Prop where
  hN : s.c.n.val = N
  hH : s.nh.val = st.H
  hT : s.nt.val = st.T
  /-- shapes of the L42 lists -/
  hp_len : st.hp.length = st.H + 1
  tp_len : st.tp.length = st.T + 1
  hd_len : st.hd.length = st.H
  td_len : st.td.length = st.T
  /-- head positions: `pb[60 + k] = v_k` (`hp = v_H, ..., v_0`) -/
  hp : ∀ k, k ≤ st.H → (s.pb.val[60 + k]!).val = (st.hp[st.H - k]! : Nat)
  /-- tail positions: `pb[60 - k] = v_{n-k}` (`tp = v_{n-T}, ..., v_n`) -/
  tp : ∀ k, k ≤ st.T → (s.pb.val[60 - k]!).val = (st.tp[st.T - k]! : Nat)
  /-- head letters: `lb[60 + k] = w_k` (`hd = w_{H-1}, ..., w_0`) -/
  hd : ∀ k, k < st.H → (s.lb.val[60 + k]!).val = (st.hd[st.H - 1 - k]! : Nat)
  /-- tail letters: `lb[60 - k] = w_{n-k}` (`td = w_{n-T}, ..., w_{n-1}`) -/
  td : ∀ k, 1 ≤ k → k ≤ st.T → (s.lb.val[60 - k]!).val = (st.td[st.T - k]! : Nat)
  /-- the letter counts per axis -/
  cx : (s.cnt.val[0]!).val = (st.c.x : Int)
  cy : (s.cnt.val[1]!).val = (st.c.y : Int)
  cz : (s.cnt.val[2]!).val = (st.c.z : Int)
  /-- occupancy -/
  occR : ∀ p, p < 131072 → ((s.occ.val[p]!).val ≠ 0 ↔ occ.getD p false = true)
  /-- the table of allowed points -/
  alw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ L42.allowed p = true)
  /-- bit 7 of `cinf` is the flag "blocked": occupied or not allowed -/
  cinfR : ∀ p, p < 131072 → (((s.cinf.val[p]!).val &&& 128) ≠ 0 ↔ ((s.occ.val[p]!).val ≠ 0 ∨ (s.allowed.val[p]!).val = 0))

end U2rs
