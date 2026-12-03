/-
  L42.NF.Tau — DMON8 in the normal form: if w is a canonical word of the class G of potential minimisers
  and its bottom row is the initial run of e letters (`RayFree`), then `tauWord w`, the canonical word of
  the x-mirror image, is again a canonical word of G.  So the least canonical word of G (in the order
  `key`) satisfies `TauOK`.

  Steps.
  1. The x-reflection sigma = `sgx` is a lattice symmetry; it negates the x-coordinate of every vertex
     (`vtx_map_sgx`) and keeps the axis counts and the potentials psi_Z, psi_Y.
  2. The first k = `leadE w` letters are e, so v_i = (i, 0, 0) for i <= k (`vtx_leadE`).
  3. The vertices of `tauWord w` are the mirror images of the vertices of w, translated so that the image
     of v_k is the origin (`vtx_tau`).  A vertex p of w other than v_k has (z, y, k - x) lexicographically
     positive: p is above the origin in (z, y, x) order, and if p is on the row y = z = 0 then x <= k by
     `RayFree` and x != k because p != v_k.  So `tauWord w` starts at its lowest vertex.
  4. Orientation: `tauWord w` starts with e (k >= 1) and ends with the reverse of sigma w_k, where w_k is
     neither e (k is maximal) nor w (that would be a reversal), so DMON4 holds.  For k = 0 neither the
     first nor the last letter of w is an x-letter, and sigma changes nothing at the ends.
-/
import L42.Spec2
import L42.NF.Moves

namespace Lean42.Spec

/-! ## the x-reflection -/

theorem six_cases (d : Nat) (h : d < 6) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega

theorem sgx_lt (d : Nat) (h : d < 6) : sgx d < 6 := by
  rcases six_cases d h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem sgx_sgx (d : Nat) : sgx (sgx d) = d := by
  unfold sgx; by_cases h0 : d = 0
  · subst h0; decide
  · by_cases h1 : d = 1
    · subst h1; decide
    · simp [h0, h1]

theorem axis_sgx (d : Nat) (h : d < 6) : axis (sgx d) = axis d := by
  rcases six_cases d h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rev_sgx (d : Nat) (h : d < 6) : rev (sgx d) = sgx (rev d) := by
  rcases six_cases d h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem isSym_sgx : IsSym sgx := by
  refine isSym_of _ sgx_lt ?_ (fun d hd => (rev_sgx d hd).symm)
  intro a ha b hb e
  have := congrArg sgx e
  rwa [sgx_sgx, sgx_sgx] at this

/-- the mirror image of a point in the plane x = 0 -/
def mx (v : V3) : V3 := ⟨-v.x, v.y, v.z⟩

theorem unit_sgx (d : Nat) (h : d < 6) : unit (sgx d) = mx (unit d) := by
  rcases six_cases d h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem dir_map (f : Nat → Nat) (w : List Nat) (j : Nat) (hj : j < w.length) :
    dir (w.map f) j = f (dir w j) := by
  unfold dir
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj]
  rfl

theorem vtx_map_sgx (w : List Nat) (h6 : ∀ d ∈ w, d < 6) :
    ∀ j, j ≤ w.length → vtx (w.map sgx) j = mx (vtx w j) := by
  intro j0 hj0
  refine vtx_eq_of_rec (w.map sgx) (fun j => mx (vtx w j)) ?_ ?_ j0 (by simp; omega)
  · show mx (vtx w 0) = 0
    rw [vtx_zero]; rfl
  · intro j hj
    simp only [List.length_map] at hj
    rw [dir_map _ _ _ hj, unit_sgx _ (dir_lt w h6 _ hj)]
    try dsimp only
    rw [vtx_succ w j hj]
    unfold mx; apply V3.ext' <;> simp <;> omega

theorem closed_map_sgx (w : List Nat) (h6 : ∀ d ∈ w, d < 6) (hc : Closed w) : Closed (w.map sgx) := by
  unfold Closed at *
  rw [List.length_map, vtx_map_sgx w h6 _ (Nat.le_refl _), hc]; rfl

theorem map_sgx_lt (w : List Nat) (h6 : ∀ d ∈ w, d < 6) : ∀ d ∈ w.map sgx, d < 6 := by
  intro d hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  exact sgx_lt a (h6 a ha)

theorem psiW_map_sgx (f : V3 → Int) (hf : ∀ v, f (mx v) = f v) (w : List Nat) (h6 : ∀ d ∈ w, d < 6) :
    psiW f (w.map sgx) = psiW f w := by
  unfold psiW
  rw [List.length_map]
  exact psiOf_congr _ _ _ (fun j hj => by rw [vtx_map_sgx w h6 j (by omega), hf])

theorem countAxis_sgx (A : Nat) (w : List Nat) (h6 : ∀ d ∈ w, d < 6) :
    countAxis A (w.map sgx) = countAxis A w :=
  countAxis_map sgx A A (fun d hd => by rw [axis_sgx d hd]) w h6

/-! ## the leading run of e letters -/

theorem leadE_le (w : List Nat) : leadE w ≤ w.length := by
  induction w with
  | nil => simp [leadE]
  | cons d ds ih => unfold leadE; split <;> simp <;> omega

theorem dir_lt_leadE (w : List Nat) : ∀ i, i < leadE w → dir w i = 0 := by
  induction w with
  | nil => intro i h; simp [leadE] at h
  | cons d ds ih =>
    intro i h
    unfold leadE at h
    by_cases hd : d = 0
    · rw [if_pos hd] at h
      cases i with
      | zero => simp [dir, hd]
      | succ i => have := ih i (by omega); simpa [dir] using this
    · rw [if_neg hd] at h; omega

theorem dir_leadE (w : List Nat) (h : leadE w < w.length) : dir w (leadE w) ≠ 0 := by
  induction w with
  | nil => simp at h
  | cons d ds ih =>
    unfold leadE at h ⊢
    by_cases hd : d = 0
    · rw [if_pos hd] at h ⊢
      have := ih (by simp at h; omega)
      simpa [dir] using this
    · rw [if_neg hd]; simpa [dir] using hd

theorem vtx_leadE (w : List Nat) : ∀ i, i ≤ leadE w → vtx w i = ⟨i, 0, 0⟩ := by
  intro i
  induction i with
  | zero => intro _; rw [vtx_zero]; rfl
  | succ i ih =>
    intro h
    rw [vtx_succ w i (by have := leadE_le w; omega), ih (by omega), dir_lt_leadE w i (by omega)]
    apply V3.ext' <;> simp [unit]

theorem leadE_lt (w : List Nat) (hn : 1 ≤ w.length) (hc : Closed w) : leadE w < w.length := by
  have h := leadE_le w
  apply Classical.byContradiction
  intro hlt
  have e : leadE w = w.length := by omega
  have := vtx_leadE w w.length (by omega)
  unfold Closed at hc
  rw [hc] at this
  have := congrArg V3.x this
  simp at this; omega

theorem leadE_zero_dir (w : List Nat) (hn : 1 ≤ w.length) (h : leadE w = 0) : dir w 0 ≠ 0 := by
  have := dir_leadE w (by omega)
  rwa [h] at this

/-! ## rotation -/

theorem rotate1_rotT (t : Nat) (w : List Nat) (ht : t < w.length) :
    rotate1 (rotT t w) = rotT (t + 1) w := by
  unfold rotT
  rw [List.drop_eq_getElem_cons ht]
  simp only [rotate1, List.cons_append, List.append_assoc]
  rw [List.take_succ, List.getElem?_eq_getElem ht]
  simp

theorem rotN_rotT (t : Nat) (w : List Nat) (ht : t ≤ w.length) : rotN t w = rotT t w := by
  induction t with
  | zero => simp [rotN, rotT]
  | succ t ih => rw [rotN, ih (by omega), rotate1_rotT t w (by omega)]

theorem psiW_rotN (f : V3 → Int) (hf : IsCoord f) (t : Nat) (w : List Nat) (hn : 1 ≤ w.length)
    (hc : Closed w) : psiW f (rotN t w) = psiW f w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotN, psiW_rotate1 f hf _ (by simp; omega) (closed_rotN t w hn hc), ih]

theorem countAxis_rotN (A t : Nat) (w : List Nat) : countAxis A (rotN t w) = countAxis A w := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rotN, countAxis_rotate1, ih]

theorem rotN_lt (t : Nat) (w : List Nat) (h6 : ∀ d ∈ w, d < 6) : ∀ d ∈ rotN t w, d < 6 := by
  induction t with
  | zero => exact h6
  | succ t ih =>
    intro d hd
    rw [rotN] at hd
    have hmem : ∀ l : List Nat, ∀ x ∈ rotate1 l, x ∈ l := by
      intro l x hx
      cases l with
      | nil => simp [rotate1] at hx
      | cons a l => simp [rotate1] at hx; rcases hx with h | h <;> simp [h]
    exact ih d (hmem _ d hd)

/-! ## the class G is closed under tau -/

theorem tau_closed (G : List Nat → Prop) (hrot : ∀ w, G w → G (rotate1 w))
    (hrev : ∀ w, G w → G (revWord w)) (hsgx : ∀ w, G w → G (w.map sgx)) (w : List Nat) (hw : G w) :
    G (tauWord w) := by
  unfold tauWord
  by_cases h0 : leadE w = 0
  · rw [if_pos h0]; exact hsgx w hw
  · rw [if_neg h0, ← rotN_rotT _ _ (leadE_le w)]
    apply hrev; apply hsgx
    have : ∀ t, G (rotN t w) := by
      intro t; induction t with
      | zero => exact hw
      | succ t ih => exact hrot _ ih
    exact this _

@[simp] theorem length_tauWord (w : List Nat) : (tauWord w).length = w.length := by
  unfold tauWord
  split
  · simp
  · rw [← rotN_rotT _ _ (leadE_le w)]; simp

/-! ## the vertices of tauWord -/

theorem lexPos_mx_shift (p : V3) (k : Nat) (hp : p = 0 ∨ LexPos p) (hk : 1 ≤ k)
    (hray : p.y = 0 → p.z = 0 → p.x ≤ (k : Int)) (hne : p ≠ ⟨k, 0, 0⟩) :
    LexPos (mx (p - ⟨k, 0, 0⟩)) := by
  unfold LexPos mx
  simp only [V3.sub_x, V3.sub_y, V3.sub_z]
  rcases hp with rfl | hp
  · right; refine ⟨by simp, Or.inr ⟨by simp, by simp; omega⟩⟩
  · unfold LexPos at hp
    rcases hp with hz | ⟨hz, hy | ⟨hy, hx⟩⟩
    · left; simpa using hz
    · right; exact ⟨by simpa using hz, Or.inl (by simpa using hy)⟩
    · right
      refine ⟨by simpa using hz, Or.inr ⟨by simpa using hy, ?_⟩⟩
      have h1 := hray hy hz
      have h2 : p.x ≠ (k : Int) := by
        intro e; apply hne; apply V3.ext' <;> simp [e, hy, hz]
      simp; omega

section
variable (w : List Nat) (hp : IsPolygon w) (hlex : ∀ i, 1 ≤ i → i < w.length → LexPos (vtx w i))
  (hor : dir w 0 < rev (dir w (w.length - 1))) (hray : RayFree w)
include hp hlex hor hray

omit hor in
theorem tau_lex : ∀ i, 1 ≤ i → i < w.length → LexPos (vtx (tauWord w) i) := by
  obtain ⟨hn4, h6, hc, hnd⟩ := hp
  rw [nodup_vset] at hnd
  have hc' : Closed w := hc
  intro i hi1 hi
  unfold tauWord
  by_cases h0 : leadE w = 0
  · rw [if_pos h0, vtx_map_sgx w h6 i (by omega)]
    have hl := hlex i hi1 hi
    have hr := hray i hi
    rw [h0] at hr
    unfold LexPos at hl ⊢; unfold mx
    rcases hl with hz | ⟨hz, hy | ⟨hy, hx⟩⟩
    · left; simpa using hz
    · right; exact ⟨by simpa using hz, Or.inl (by simpa using hy)⟩
    · have := hr hy hz; simp at this; omega
  · rw [if_neg h0, ← rotN_rotT _ _ (leadE_le w)]
    have hk := leadE_lt w (by omega) hc'
    have hray' := hray
    unfold RayFree at hray'
    have hle := Nat.le_refl (leadE w)
    have hlt := dir_lt_leadE w
    have hdl := dir_leadE w hk
    have hvl := vtx_leadE w
    generalize hkd : leadE w = k at hk hray' hle hlt hdl hvl h0 ⊢
    have hu6 := map_sgx_lt _ (rotN_lt k w h6)
    have huc : Closed ((rotN k w).map sgx) :=
      closed_map_sgx _ (rotN_lt k w h6) (closed_rotN k w (by omega) hc')
    rw [vtx_revWord_closed _ hu6 huc i (by simp; omega)]
    simp only [List.length_map, length_rotN]
    rw [vtx_map_sgx _ (rotN_lt k w h6) _ (by simp),
      vtx_rotN k w (by omega) hc' _ (by omega), Nat.mod_eq_of_lt hk, hvl k hle]
    have hm := mod_lt' (w.length - i + k) w.length (by omega)
    have hne : (w.length - i + k) % w.length ≠ k := mod_ne_self w.length (w.length - i) k (by omega)
      (by omega) hk
    apply lexPos_mx_shift _ k _ (by omega)
    · intro hy hz; exact hray' _ hm hy hz
    · intro e
      rw [← hvl k hle] at e
      exact hne (hnd _ _ hm hk e)
    · by_cases hm0 : (w.length - i + k) % w.length = 0
      · left; rw [hm0, vtx_zero]
      · right; exact hlex _ (by omega) hm

theorem tau_orient : dir (tauWord w) 0 < rev (dir (tauWord w) (w.length - 1)) := by
  obtain ⟨hn4, h6, hc, hnd⟩ := hp
  rw [nodup_vset] at hnd
  have hc' : Closed w := hc
  unfold tauWord
  by_cases h0 : leadE w = 0
  · rw [if_pos h0, dir_map _ _ _ (by omega), dir_map _ _ _ (by omega)]
    -- neither end letter is an x-letter
    have hd0 := dir_lt w h6 0 (by omega)
    have hdl := dir_lt w h6 (w.length - 1) (by omega)
    have a0 : dir w 0 ≠ 0 := leadE_zero_dir w (by omega) h0
    have a1 : dir w 0 ≠ 1 := by
      intro e
      have := hlex 1 (Nat.le_refl _) (by omega)
      rw [vtx_one w (by omega), e] at this
      unfold LexPos at this; simp [unit] at this
    have hvl : vtx w (w.length - 1) + unit (dir w (w.length - 1)) = 0 := by
      have := vtx_succ w (w.length - 1) (by omega)
      rw [show w.length - 1 + 1 = w.length by omega] at this
      unfold Closed at hc'; rw [← this, hc']
    have b0 : dir w (w.length - 1) ≠ 0 := by
      intro e
      have hl := hlex (w.length - 1) (by omega) (by omega)
      rw [e] at hvl
      have hx := congrArg V3.x hvl; have hy := congrArg V3.y hvl; have hz := congrArg V3.z hvl
      simp [unit] at hx hy hz
      unfold LexPos at hl; omega
    have b1 : dir w (w.length - 1) ≠ 1 := by
      intro e
      rw [e] at hvl
      have hx := congrArg V3.x hvl; have hy := congrArg V3.y hvl; have hz := congrArg V3.z hvl
      simp [unit] at hx hy hz
      have := hray (w.length - 1) (by omega) (by omega) (by omega)
      rw [h0] at this; simp at this; omega
    have s0 : sgx (dir w 0) = dir w 0 := by unfold sgx; simp [a0, a1]
    have s1 : sgx (dir w (w.length - 1)) = dir w (w.length - 1) := by unfold sgx; simp [b0, b1]
    rw [s0, s1]; exact hor
  · rw [if_neg h0, ← rotN_rotT _ _ (leadE_le w)]
    have hk := leadE_lt w (by omega) hc'
    have hle := Nat.le_refl (leadE w)
    have hlt := dir_lt_leadE w
    have hdl := dir_leadE w hk
    have hvl := vtx_leadE w
    generalize hkd : leadE w = k at hk hle hlt hdl hvl h0 ⊢
    have hlen : ((rotN k w).map sgx).length = w.length := by simp
    rw [dir_revWord _ 0 (by omega), dir_revWord _ _ (by omega), hlen,
      show w.length - 1 - (w.length - 1) = 0 by omega, Nat.sub_zero,
      dir_map _ _ _ (by simp; omega), dir_map _ _ _ (by simp; omega),
      dir_rotN _ _ _ (by omega), dir_rotN _ _ _ (by omega), rev_rev]
    rw [show (w.length - 1 + k) % w.length = k - 1 by
      rw [show w.length - 1 + k = (k - 1) + w.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)], show (0 + k) % w.length = k by
      rw [Nat.zero_add, Nat.mod_eq_of_lt hk]]
    rw [hlt (k - 1) (by omega)]
    have a0 : dir w k ≠ 0 := hdl
    have hdk := dir_lt w h6 k hk
    have a1 : dir w k ≠ 1 := by
      intro e
      have v1 := vtx_succ w k hk
      rw [e, hvl k hle] at v1
      have vk1 := hvl (k - 1) (by omega)
      by_cases hk1 : k + 1 < w.length
      · have : vtx w (k + 1) = vtx w (k - 1) := by
          rw [v1, vk1]; apply V3.ext' <;> simp [unit] <;> omega
        have := hnd _ _ hk1 (by omega) this; omega
      · have hkn : k + 1 = w.length := by omega
        unfold Closed at hc'
        rw [hkn, hc'] at v1
        have := congrArg V3.x v1; simp [unit] at this
        omega
    have s1 : sgx (dir w k) = dir w k := by unfold sgx; simp [a0, a1]
    rw [s1]
    show rev (sgx 0) < dir w k
    have : rev (sgx 0) = 0 := by decide
    rw [this]; omega

end

end Lean42.Spec
