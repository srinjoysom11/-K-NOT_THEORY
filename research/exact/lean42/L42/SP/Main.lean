/-
  L42.SP.Main — the search for length N finds a shortest polygon of every knot type.

  `exists_survivor` (the normal form, PanDMONium with DMON1-DMON7) gives, for a word w0 of a knot class T,
  a word w of T that is not longer and has length 4 or `Survive`.  `search_complete` puts every `Survive`
  word of length N <= 46 into the output of one of the M parts of the search for length N.  The premise
  `GwSound` (GW3 accepts every node of a `Survive` word) is proved in `L42.SP.GW`.
-/
import L42.SP.Dfs
import L42.NormalForm

namespace L42.SP
open Lean42.Spec L42

/-- the search configuration for length N, part r of M, split depth `split`, GW3 window [lo, hi] and
    state budget lim -/
def cfgOf (N split M r lo hi lim : Nat) : Cfg := ⟨N, split, M, r, lo, hi, lim⟩

theorem shortest_found (T : List Nat → Prop) (hT : KnotClass T) (split M lo hi lim : Nat) (hM : 0 < M)
    (hgw : ∀ w, Survive w → w.length ≤ 46 → GwSound lim w)
    (w0 : List Nat) (h0 : T w0) (hlen : w0.length ≤ 46) :
    ∃ w, T w ∧ w.length ≤ w0.length ∧
      (w.length = 4 ∨ ∃ r, r < M ∧ w ∈ (searchPart (cfgOf w.length split M r lo hi lim)).out) := by
  obtain ⟨w, hTw, hle, h4 | hS⟩ := exists_survivor T hT w0 h0
  · exact ⟨w, hTw, hle, Or.inl h4⟩
  · have hN : w.length ≤ 46 := by omega
    obtain ⟨r, hr, hmem⟩ := search_complete hS hN (cfgOf w.length split M 0 lo hi lim) hM rfl
      (hgw w hS hN)
    exact ⟨w, hTw, hle, Or.inr ⟨r, hr, hmem⟩⟩

end L42.SP
