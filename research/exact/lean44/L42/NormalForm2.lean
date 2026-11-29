/-
  L42.NormalForm2 — the normal form of the second paper: every class `T` satisfying `KnotClass` contains,
  at its least length, a square (length 4) or a word with `Survive2` (DMON1-DMON8).

  The proof is that of `exists_survivor` (L42/NormalForm.lean, the 5_2 paper) with one more step.
  1-3. As there: least length m, sorted axis counts, least psi_Z, then least psi_Y; G is the class of the
     minimisers.  G is closed under rotation and reversal (as there) and under the x-reflection sigma:
     sigma keeps the knot class (a lattice symmetry), the length, the axis counts and psi_Z, psi_Y (they
     see only z and y).
  4. (new) Among the words of G in canonical position (the lowest vertex first, DMON4) take one with least
     `key`.  If its bottom row is the initial run of e letters, `tauWord w` is again a canonical word of G
     (L42/NF/Tau.lean), so key w <= key (tauWord w): this is `TauOK`.
  5. The curtain and corner conditions hold for every word of G (as there).
-/
import L42.NormalForm
import L42.NF.Tau

namespace Lean42.Spec

theorem exists_survivor2 (T : List Nat → Prop) (hT : KnotClass T) (w0 : List Nat) (h0 : T w0) :
    ∃ w, T w ∧ w.length ≤ w0.length ∧ (∀ u, T u → w.length ≤ u.length) ∧ (w.length = 4 ∨ Survive2 w) := by
  -- a word of least length
  obtain ⟨w1, hT1, hmin1⟩ := exists_min T List.length w0 h0
  have hle1 : w1.length ≤ w0.length := hmin1 w0 h0
  have hp1 := hT.polygon w1 hT1
  by_cases h4 : w1.length = 4
  · exact ⟨w1, hT1, hle1, hmin1, Or.inl h4⟩
  have h6 : 6 ≤ w1.length := by
    have := isPolygon_length_even w1 hp1; have := hp1.1; omega
  -- sorted axis counts
  let Ord : List Nat → Prop := fun w =>
    countAxis 2 w ≤ countAxis 1 w ∧ countAxis 1 w ≤ countAxis 0 w
  obtain ⟨w2, hT2, hl2, ho2⟩ := sort_axes T hT w1 hT1
  -- minimise the potentials
  let A : List Nat → Prop := fun w => T w ∧ w.length = w1.length ∧ Ord w
  obtain ⟨w3, hA3, hmin3⟩ := exists_min A (psiW (fun v => v.z)) w2 ⟨hT2, hl2, ho2⟩
  let B : List Nat → Prop := fun w => A w ∧ psiW (fun v => v.z) w = psiW (fun v => v.z) w3
  obtain ⟨w4, hB4, hmin4⟩ := exists_min B (psiW (fun v => v.y)) w3 ⟨hA3, rfl⟩
  let G : List Nat → Prop := fun w => B w ∧ psiW (fun v => v.y) w = psiW (fun v => v.y) w4
  have hGpoly : ∀ w, G w → IsPolygon w := fun w hw => hT.polygon w hw.1.1.1
  have hGrot : ∀ w, G w → G (rotate1 w) := by
    intro w ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩
    have hp := hT.polygon w hTw
    have hn : 1 ≤ w.length := by have := hp.1; omega
    have hc : Closed w := hp.2.2.1
    refine ⟨⟨⟨hT.rot w hTw, by rw [length_rotate1]; exact hlw, ?_⟩, ?_⟩, ?_⟩
    · show countAxis 2 (rotate1 w) ≤ countAxis 1 (rotate1 w) ∧
        countAxis 1 (rotate1 w) ≤ countAxis 0 (rotate1 w)
      rw [countAxis_rotate1, countAxis_rotate1, countAxis_rotate1]; exact how
    · rw [psiW_rotate1 _ isCoord_z w hn hc]; exact hzw
    · rw [psiW_rotate1 _ isCoord_y w hn hc]; exact hyw
  have hGrev : ∀ w, G w → G (revWord w) := by
    intro w ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩
    have hp := hT.polygon w hTw
    have hc : Closed w := hp.2.2.1
    refine ⟨⟨⟨hT.reverse w hTw, by rw [length_revWord]; exact hlw, ?_⟩, ?_⟩, ?_⟩
    · show countAxis 2 (revWord w) ≤ countAxis 1 (revWord w) ∧
        countAxis 1 (revWord w) ≤ countAxis 0 (revWord w)
      rw [countAxis_revWord, countAxis_revWord, countAxis_revWord]; exact how
    · rw [psiW_revWord _ w hp.2.1 hc]; exact hzw
    · rw [psiW_revWord _ w hp.2.1 hc]; exact hyw
  have hGsgx : ∀ w, G w → G (w.map sgx) := by
    intro w ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩
    have h6w := (hT.polygon w hTw).2.1
    refine ⟨⟨⟨hT.sym sgx w isSym_sgx hTw, by rw [List.length_map]; exact hlw, ?_⟩, ?_⟩, ?_⟩
    · show countAxis 2 (w.map sgx) ≤ countAxis 1 (w.map sgx) ∧
        countAxis 1 (w.map sgx) ≤ countAxis 0 (w.map sgx)
      rw [countAxis_sgx _ _ h6w, countAxis_sgx _ _ h6w, countAxis_sgx _ _ h6w]; exact how
    · rw [psiW_map_sgx _ (fun _ => rfl) w h6w]; exact hzw
    · rw [psiW_map_sgx _ (fun _ => rfl) w h6w]; exact hyw
  -- canonical words of G, and one with least key
  let Can : List Nat → Prop := fun w => G w ∧ (∀ i, 1 ≤ i → i < w.length → LexPos (vtx w i)) ∧
    dir w 0 < rev (dir w (w.length - 1))
  obtain ⟨wc, hGc, hlexc, horc⟩ := canonical G hGpoly hGrot hGrev w4 ⟨hB4, rfl⟩
  obtain ⟨w, ⟨hG, hlex, hor⟩, hminK⟩ := exists_min Can key wc ⟨hGc, hlexc, horc⟩
  have hτ : TauOK w := by
    intro hray
    have hp := hGpoly w hG
    refine hminK (tauWord w) ⟨tau_closed G hGrot hGrev hGsgx w hG, ?_, ?_⟩
    · rw [length_tauWord]; exact tau_lex w hp hlex hray
    · rw [length_tauWord]; exact tau_orient w hp hlex hor hray
  obtain ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩ := hG
  refine ⟨w, hTw, by omega, fun u hu => by rw [hlw]; exact hmin1 u hu,
    Or.inr ⟨⟨hT.polygon w hTw, hlex, hor, how, ?_, ?_⟩, hτ⟩⟩
  · exact curtainOK_of_min T hT w hTw (by omega) (fun y hy => by rw [hlw]; exact hmin1 y hy)
  · apply cornerOK_of_min T hT w hTw how
    · intro y hy hly hoy
      rw [hzw]; exact hmin3 y ⟨hy, by omega, hoy⟩
    · intro y hy hly hoy hzy
      rw [hyw]; exact hmin4 y ⟨⟨hy, by omega, hoy⟩, by omega⟩

end Lean42.Spec
