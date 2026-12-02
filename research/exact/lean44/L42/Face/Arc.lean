/-
  L42.Face.Arc -- the face rule F1 (DMON2.md, section 1) for words.

  Setting.  w is a polygon word of a class T.  An arc of w is the stretch of letters i, ..., j - 1, with
  vertices v_i, ..., v_j (i < j <= n, j - i < n so that v_i != v_j).  The arc is a *face arc* if all its
  vertices lie in the lowest level z0 of the polygon (every vertex has z >= z0) and its length j - i is
  at least 4 more than the Manhattan distance of its end points: `FaceArc`.

  Lemma F1 (`faceHyp_of`).  If T has the fields of `KnotClass` and is closed under the inverse of the
  U-turn removal (`UIns`), a word of T with a face arc is not of least length in T.

  Proof.  Write w = pre ++ m ++ post, m the letters of the arc.  We read m letter by letter and keep a
  word of T of the shape   pre ++ 5 :: (γ ++ 4 :: (the unread letters of m ++ post))   where γ is a
  geodesic word (no letter is the reverse of another letter) with the same total step as the letters
  read so far.  The word goes down one level at A = v_i, runs along γ in the level z0 - 1 (which has no
  other vertex), and comes back up at the vertex that the read part of the arc reaches.
  * Start (k = 1): the first letter l becomes 5, l, 4 (`step_in`).
  * Next letter l, and rev l is not a letter of γ: one flip (4, l) -> (l, 4) appends l to γ (`step_app`).
  * Next letter l, and rev l is a letter of γ: move the last such letter x = rev l to the end of γ by
    flips (`step_bub`); then x, 4, l is a U-turn and is removed (`step_cancel`).  γ loses the letter x.
  At the end the word is   pre ++ 5 :: (γ ++ 4 :: post)   with γ a geodesic word between the end
  points of the arc.  A geodesic word has as many letters as the Manhattan distance of the points it
  joins, so the new word has at most (j - i) - 4 + 2 letters in place of the j - i of the arc.
-/
import L42.Face.Insert
import L42.NF.Canon

namespace L42.Face
open Lean42.Spec

/-- the Manhattan distance of two points -/
def l1 (a b : V3) : Nat := (b.x - a.x).natAbs + (b.y - a.y).natAbs + (b.z - a.z).natAbs

/-- `FaceArc w i j`: the letters i, ..., j - 1 of the polygon word w form an arc in the lowest level of
    w, at least 4 longer than the distance of its end points. -/
def FaceArc (w : List Nat) (i j : Nat) : Prop :=
  i < j ∧ j ≤ w.length ∧ j - i < w.length ∧
  (∀ k, k < w.length → (vtx w i).z ≤ (vtx w k).z) ∧
  (∀ k, i ≤ k → k ≤ j → (vtx w k).z = (vtx w i).z) ∧
  4 + l1 (vtx w i) (vtx w j) ≤ j - i

/-- the face rule for the class T: a word with a face arc is not of least length in T -/
def FaceHyp (T : List Nat → Prop) : Prop :=
  ∀ w i j, T w → FaceArc w i j → ∃ w', T w' ∧ w'.length < w.length

/-! ## Small facts -/

theorem split_last {x : Nat} : ∀ {γ : List Nat}, x ∈ γ → ∃ γ1 γ2, γ = γ1 ++ x :: γ2 ∧ x ∉ γ2
  | [], h => absurd h (by simp)
  | y :: γ, h => by
    by_cases hx : x ∈ γ
    · obtain ⟨γ1, γ2, e, hn⟩ := split_last hx
      exact ⟨y :: γ1, γ2, by simp [e], hn⟩
    · have : x = y := by simpa [hx] using h
      subst this
      exact ⟨[], γ, rfl, hx⟩

theorem unit_rev_add {l : Nat} (hl : l < 6) : unit (rev l) + unit l = 0 := by
  rcases six l hl with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- a geodesic word has as many letters as the Manhattan length of its total step -/
theorem geo_len : ∀ {γ : List Nat}, Geo γ → γ.length = l1 0 (sumV γ)
  | [], _ => by simp [l1]
  | d :: γ, h => by
    have hd := h d (by simp)
    have hg : Geo γ := fun p hp => by
      have := h p (by simp [hp])
      exact ⟨this.1, fun q hq => this.2 q (by simp [hq])⟩
    have ih := geo_len hg
    have hno : NoRev d γ := fun x hx => ⟨by have := (h x (by simp [hx])).1; omega, by
      intro e
      exact hd.2 x (by simp [hx]) e⟩
    have hs := dot_sumV_nonneg (by omega : d < 6) hno
    simp only [List.length_cons, l1, sumV_cons, V3.add_x, V3.add_y, V3.add_z, V3.zero_x, V3.zero_y,
      V3.zero_z, Int.sub_zero] at ih ⊢
    have h4 := hd.1
    rcases six d (by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [dot, unit] at hs ⊢ <;> omega

theorem geo_nil : Geo [] := fun p hp => absurd hp (by simp)

theorem geo_single {l : Nat} (hl : l < 4) : Geo [l] := by
  intro p hp
  have : p = l := by simpa using hp
  subst this
  refine ⟨hl, fun q hq => ?_⟩
  have : q = p := by simpa using hq
  subst this
  rcases six q (by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rev]

theorem geo_app {γ : List Nat} {l : Nat} (hg : Geo γ) (hl : l < 4) (hrv : rev l ∉ γ) : Geo (γ ++ [l]) := by
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | hp
  · refine ⟨(hg p hp).1, fun q hq => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | hq
    · exact (hg p hp).2 q hq
    · intro e
      apply hrv
      have hp6 : p < 6 := by have := (hg p hp).1; omega
      have : p = rev l := by rw [← hq, e, rev_rev hp6]
      rw [← this]; exact hp
  · rw [hp]
    refine ⟨hl, fun q hq => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | hq
    · intro e; apply hrv; rw [← e]; exact hq
    · rw [hq]
      rcases six l (by omega) with h | h | h | h | h | h <;> rw [h] <;> decide

theorem geo_sub {γ1 γ2 : List Nat} {x : Nat} (hg : Geo (γ1 ++ x :: γ2)) : Geo (γ1 ++ γ2) := by
  have hm : ∀ p, p ∈ γ1 ++ γ2 → p ∈ γ1 ++ x :: γ2 := by
    intro p hp
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    rcases hp with h | h <;> simp [h]
  intro p hp
  exact ⟨(hg p (hm p hp)).1, fun q hq => (hg p (hm p hp)).2 q (hm q hq)⟩

theorem lt4_of_unit_z {d : Nat} (hd : d < 6) (h : (unit d).z = 0) : d < 4 := by
  rcases six d hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [unit]

theorem faceHyp_of {T : List Nat → Prop} (hT : KnotClass T) : FaceHyp T := by
  have hU : UIns T := uins_of hT
  intro w i j hw hf
  obtain ⟨hij, hjn, hjin, hlow, hlev, hex⟩ := hf
  have hpoly := hT.polygon w hw
  have hlet : ∀ d ∈ w, d < 6 := hpoly.2.1
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = w.take i := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (w.drop i).take (j - i) := ⟨_, rfl⟩
  obtain ⟨post, hpost⟩ : ∃ post, post = w.drop j := ⟨_, rfl⟩
  have hwe : w = pre ++ m ++ post := by
    rw [hpre, hm, hpost, List.append_assoc]
    have : (w.drop i).drop (j - i) = w.drop j := by
      rw [List.drop_drop]; congr 1; omega
    rw [← this, List.take_append_drop, List.take_append_drop]
  have hlpre : pre.length = i := by rw [hpre]; simp; omega
  have hlm : m.length = j - i := by rw [hm]; simp; omega
  have hlpost : post.length = w.length - j := by rw [hpost]; simp
  have hsp : sumV pre = vtx w i := by
    rw [vtx_eq_sumV_take w i (by omega), hpre]
  have hall : ∀ x ∈ vset w, (sumV pre).z ≤ x.z := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (mem_vset w x).1 hx
    rw [hsp]; exact hlow t ht
  have hsplit : ∀ k, w = pre ++ (m.take k ++ (m.drop k ++ post)) := by
    intro k
    rw [hwe, List.append_assoc, ← List.append_assoc (m.take k), List.take_append_drop]
  have hdec : ∀ k, vset w = vsetFrom 0 pre ++ (vsetFrom (sumV pre) (m.take k) ++
      vsetFrom (sumV pre + sumV (m.take k)) (m.drop k ++ post)) := by
    intro k
    rw [hsplit k, vset_eq, vsetFrom_append, v3_zero_add, vsetFrom_append]
  have hpre' : ∀ x ∈ vsetFrom 0 pre, (sumV pre).z ≤ x.z := by
    intro x hx; apply hall; rw [hdec 0]; simp [hx]
  have hrestk : ∀ k, ∀ x ∈ vsetFrom (sumV pre + sumV (m.take k)) (m.drop k ++ post),
      (sumV pre).z ≤ x.z := by
    intro k x hx; apply hall; rw [hdec k]; simp [hx]
  have hhor : ∀ x ∈ m, x < 4 := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_iff_getElem.1 hx
    have hlt : i + t < j := by omega
    have hwt : i + t < w.length := by omega
    have hmt : m[t] = w[i + t] := by
      subst hm
      simp [List.getElem_take, List.getElem_drop]
    have hd : dir w (i + t) = x := by
      rw [dir, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwt]
      simp [← hxt, hmt]
    have h1 := vtx_succ w (i + t) hwt
    have z1 := hlev (i + t) (by omega) (by omega)
    have z2 := hlev (i + t + 1) (by omega) (by omega)
    rw [h1, V3.add_z, hd] at z2
    have hx6 : x < 6 := hlet x (by rw [← hd, dir, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwt]; simp)
    exact lt4_of_unit_z hx6 (by omega)
  have hmain : ∀ k, 1 ≤ k → k ≤ m.length → ∃ γ, Geo γ ∧ sumV γ = sumV (m.take k) ∧
      T (pre ++ 5 :: (γ ++ 4 :: (m.drop k ++ post))) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨l, mr, hml⟩ : ∃ l mr, m = l :: mr := by
          cases m with
          | nil => simp at hlm; omega
          | cons l mr => exact ⟨l, mr, rfl⟩
        have hl4 : l < 4 := hhor l (by simp [hml])
        have hw1 : T (pre ++ l :: (mr ++ post)) := by
          have : w = pre ++ l :: (mr ++ post) := by rw [hwe, hml]; simp
          rw [← this]; exact hw
        have hr := hrestk 1
        simp only [hml, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          sumV_cons, sumV_nil, v3_add_zero] at hr
        have h1 := step_in hT hU hl4 hpre' hr hw1
        refine ⟨[l], geo_single hl4, ?_, ?_⟩
        · simp [hml]
        · simpa [hml] using h1
      · obtain ⟨γ, hg, hs, hT'⟩ := ih (by omega) (by omega)
        have hkm : k < m.length := by omega
        have hdrop : m.drop k = m[k] :: m.drop (k + 1) := List.drop_eq_getElem_cons hkm
        have htake : m.take (k + 1) = m.take k ++ [m[k]] := by
          rw [List.take_succ, List.getElem?_eq_getElem hkm]; rfl
        have hl4 : m[k] < 4 := hhor _ (List.getElem_mem hkm)
        generalize m[k] = l at hdrop htake hl4
        generalize hRd : m.drop (k + 1) ++ post = R
        have hmk : m.drop k ++ post = l :: R := by rw [hdrop, ← hRd]; rfl
        have hsum' : sumV (m.take (k + 1)) = sumV γ + unit l := by
          rw [htake, sumV_append, ← hs]; simp [v3_add_zero]
        have hγ4 : ∀ x ∈ γ, x < 4 := fun x hx => (hg x hx).1
        have hrk := hrestk k
        rw [hmk, ← hs] at hrk
        rw [hmk] at hT'
        have hl6 : l < 6 := by omega
        by_cases hrv : rev l ∈ γ
        · obtain ⟨γ1, γ2, hγe, hn⟩ := split_last hrv
          subst hγe
          have hb := step_bub hT hpre' γ2 γ1 hg hn hrk (by simpa using hT')
          have hlen : 6 ≤ (pre ++ 5 :: (((γ1 ++ γ2) ++ [rev l]) ++ 4 :: l :: R)).length := by
            have hp := hT.polygon _ hb
            have hev := isPolygon_length_even' _ hp
            have h4 := hp.1
            have hRl : post.length ≤ R.length := by rw [← hRd]; simp
            simp only [List.length_append, List.length_cons, List.length_nil] at hev h4 ⊢
            omega
          have hc := step_cancel hT hl4 hlen hb
          refine ⟨γ1 ++ γ2, geo_sub hg, ?_, ?_⟩
          · rw [hsum']
            have hx : (unit (rev l)).x + (unit l).x = 0 := by
              have := congrArg V3.x (unit_rev_add hl6); simpa using this
            have hy : (unit (rev l)).y + (unit l).y = 0 := by
              have := congrArg V3.y (unit_rev_add hl6); simpa using this
            have hz : (unit (rev l)).z + (unit l).z = 0 := by
              have := congrArg V3.z (unit_rev_add hl6); simpa using this
            apply V3.ext' <;> simp [sumV_append] <;> omega
          · rw [← hRd] at hc ⊢; exact hc
        · refine ⟨γ ++ [l], geo_app hg hl4 hrv, ?_, ?_⟩
          · rw [hsum', sumV_append]; simp [v3_add_zero]
          · have := step_app hT hl4 hγ4 hrv hpre' hrk hT'
            rw [← hRd] at this ⊢; exact this
  obtain ⟨γ, hg, hs, hTw⟩ := hmain m.length (by omega) (Nat.le_refl _)
  refine ⟨_, hTw, ?_⟩
  have hgl := geo_len hg
  rw [hs, List.take_length] at hgl
  have hj : vtx w j = sumV pre + sumV m := by
    rw [vtx_eq_sumV_take w j hjn]
    have : w.take j = pre ++ m := by
      rw [hwe]; exact List.take_left' (by simp [hlpre, hlm]; omega)
    rw [this, sumV_append]
  have hx := congrArg V3.x hj
  have hy := congrArg V3.y hj
  have hz := congrArg V3.z hj
  have hlz := hlev j (by omega) (Nat.le_refl _)
  rw [hsp] at hx hy hz
  simp only [V3.add_x, V3.add_y, V3.add_z] at hx hy hz
  simp only [l1, V3.zero_x, V3.zero_y, V3.zero_z, Int.sub_zero] at hgl hex
  simp only [List.length_append, List.length_cons, List.drop_length, List.length_nil]
  omega

end L42.Face
