/-
  L42.SP.GW.Walk — the walks that GW3 searches for, and the admissibility of its lower bound `GW.h`.

  GW3 asks whether the gap of the node can be closed by a walk from the head end a to the tail end b
  of the right length that steps only on free allowed cells, makes no U-turn and no U of width one (also
  at both ends of the gap), and steps on a site of every chosen obligation. `RW` is this relaxation: it
  does not ask the walk to avoid itself. The search state is (q, mask, l1, l2): the cell, the obligations
  met so far, and the last two letters.

  `GWInv` lists what the search needs to know about the data g built by `gwOk`: the obligations are
  numbered 0, ..., K - 1 with bits 2^i and site lists S i; every cell from which a walk can make its last
  step into b is an entry cell; and every entry hk[M, i] of the Held-Karp table is a lower bound
  (`Adm`) on the length of every path of cells that starts on a site of obligation i, meets every
  obligation not in M and ends on an entry cell. From these, `h_adm`: GW.h q mask is at most the length
  of every relaxed walk from (q, mask).
-/
import L42.SP.GW.Leg

namespace L42.SP
open Lean42.Spec L42

def mkSite (g : GW) (c : Nat) : Site := ⟨c, ux c, uy c, uz c, g.toEnd (ux c) (uy c) (uz c)⟩
def mkObl (g : GW) (S : Nat → List Nat) (i : Nat) : Obl := ⟨bit i, i, ((S i).map (mkSite g)).toArray⟩

/-- the cells from which a walk may start or step: the head end a, or a free allowed cell -/
def Src (occ : Array Bool) (a q : Nat) : Prop := q = a ∨ (occAt occ q = false ∧ allowed q = true)

/-- the relaxed walks of n letters from the state (q, mask, l1, l2) to b, as `gwDfs` explores them -/
inductive RW (occ : Array Bool) (g : GW) : Nat → Nat → Nat → Nat → Nat → Prop
  | close {q mask l1 l2 dd : Nat} : dd < 6 → dd ≠ rv l1 → dd ≠ rv l2 → mv q dd = g.b → mask = g.full →
      dd ≠ rv g.t0 → l1 ≠ rv g.t0 → dd ≠ rv g.t1 → RW occ g q mask l1 l2 1
  | step {q mask l1 l2 dd n : Nat} : dd < 6 → dd ≠ rv l1 → dd ≠ rv l2 → mv q dd ≠ g.b →
      occAt occ (mv q dd) = false → allowed (mv q dd) = true →
      RW occ g (mv q dd) (g.hits (mv q dd) mask) dd l1 n → RW occ g q mask l1 l2 (n + 1)

/-- a cell the walk may step on before b: free, allowed and not b -/
def Fr (occ : Array Bool) (g : GW) (c : Nat) : Prop := freeC occ g.b c = true

/-- a path of cells c_0, ..., c_{m-1} of a walk to b: cells of the box, consecutive cells adjacent, the
    cells after the first free, the last one an entry cell and (when m >= 2) the one before it a cell
    two letters before b -/
structure Path (occ : Array Bool) (g : GW) (cs : List Nat) : Prop where
  ne : cs ≠ []
  box : ∀ c ∈ cs, Box c
  adj : ∀ t, t + 1 < cs.length → mdist (cs.getD t 0) (cs.getD (t + 1) 0) = 1
  fr : ∀ t, 1 ≤ t → t < cs.length → Fr occ g (cs.getD t 0)
  last : (⟨ux (cs.getD (cs.length - 1) 0), uy (cs.getD (cs.length - 1) 0), uz (cs.getD (cs.length - 1) 0)⟩ : C3)
    ∈ g.ent.toList
  last2 : 2 ≤ cs.length →
    (⟨ux (cs.getD (cs.length - 2) 0), uy (cs.getD (cs.length - 2) 0), uz (cs.getD (cs.length - 2) 0)⟩ : C3)
      ∈ g.e2.toList

/-- v is a lower bound on the letters of every path that starts on a free site of obligation i and
    meets every obligation not in M -/
def Adm (occ : Array Bool) (g : GW) (K : Nat) (S : Nat → List Nat) (M i v : Nat) : Prop :=
  ∀ cs, Path occ g cs → Fr occ g (cs.getD 0 0) → cs.getD 0 0 ∈ S i →
    (∀ j, j < K → M.testBit j = false → ∃ c ∈ cs, c ∈ S j) → v ≤ cs.length

structure GWInv (occ : Array Bool) (g : GW) (a K : Nat) (S : Nat → List Nat) : Prop where
  hK : K ≤ 6
  full : g.full = 2 ^ K - 1
  obs : g.obs.toList = (List.range K).map (mkObl g S)
  ent : ∀ c k, Box c → k < 6 → mv c k = g.b → k ≠ rv g.t0 → k ≠ rv g.t1 → Src occ a c →
    (⟨ux c, uy c, uz c⟩ : C3) ∈ g.ent.toList
  e2 : ∀ c2 c k k2, Box c2 → Box c → k < 6 → k2 < 6 → mv c k = g.b → k ≠ rv g.t0 → k ≠ rv g.t1 →
    Src occ a c → mv c2 k2 = c → k ≠ rv k2 → k2 ≠ rv g.t0 → Src occ a c2 →
    (⟨ux c2, uy c2, uz c2⟩ : C3) ∈ g.e2.toList
  hk : ∀ M i, i < K → M.testBit i = true → MaskOf K M → Adm occ g K S M i (g.hk.getD (M * 8 + i) 1000)

/-! ## Folds of minima -/

theorem u32_min_le_left (a b : UInt32) : (min a b).toNat ≤ a.toNat := by
  show (if a ≤ b then a else b).toNat ≤ _
  split
  · exact Nat.le_refl _
  · rename_i h
    have : ¬ a.toNat ≤ b.toNat := fun h' => h (UInt32.le_iff_toNat_le.2 h')
    omega

theorem u32_min_le_right (a b : UInt32) : (min a b).toNat ≤ b.toNat := by
  show (if a ≤ b then a else b).toNat ≤ _
  split
  · rename_i h; exact UInt32.le_iff_toNat_le.1 h
  · exact Nat.le_refl _

theorem foldl_min_u32 {α : Type} (f : α → UInt32) {x : α} :
    ∀ (L : List α) (init : UInt32), x ∈ L → (L.foldl (fun m e => min m (f e)) init).toNat ≤ (f x).toNat
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, init, h => by
    rw [List.foldl_cons]
    have mono : ∀ (L : List α) (i : UInt32), (L.foldl (fun m e => min m (f e)) i).toNat ≤ i.toNat := by
      intro L
      induction L with
      | nil => intro i; exact Nat.le_refl _
      | cons z zs ih => intro i; rw [List.foldl_cons]; exact Nat.le_trans (ih _) (u32_min_le_left _ _)
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_trans (mono ys _) (u32_min_le_right _ _)
    · exact foldl_min_u32 f ys _ h

theorem foldl_cond_min {α : Type} (c : α → Bool) (F : α → Nat) {x : α} (hx : c x = false) :
    ∀ (L : List α) (init : Nat), x ∈ L →
      L.foldl (fun acc o => if c o = true then acc else min acc (F o)) init ≤ F x
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, init, h => by
    rw [List.foldl_cons]
    have mono : ∀ (L : List α) (i : Nat),
        L.foldl (fun acc o => if c o = true then acc else min acc (F o)) i ≤ i := by
      intro L
      induction L with
      | nil => intro i; exact Nat.le_refl _
      | cons z zs ih =>
        intro i; rw [List.foldl_cons]
        refine Nat.le_trans (ih _) ?_
        split
        · exact Nat.le_refl _
        · exact Nat.min_le_left _ _
    rcases List.mem_cons.1 h with rfl | h
    · refine Nat.le_trans (mono ys _) ?_
      rw [if_neg (by simp [hx])]; exact Nat.min_le_right _ _
    · exact foldl_cond_min c F hx ys _ h

/-! ## Paths -/

theorem path_dist {occ : Array Bool} {g : GW} {cs : List Nat} (hP : Path occ g cs) :
    ∀ t, t < cs.length → mdist (cs.getD 0 0) (cs.getD t 0) ≤ t
  | 0, _ => by rw [mdist_self]; exact Nat.le_refl _
  | t + 1, h => by
    have := path_dist hP t (by omega)
    have := hP.adj t h
    have := mdist_tri (cs.getD 0 0) (cs.getD t 0) (cs.getD (t + 1) 0)
    omega

theorem path_dist' {occ : Array Bool} {g : GW} {cs : List Nat} (hP : Path occ g cs) (s : Nat) :
    ∀ t, s + t < cs.length → mdist (cs.getD s 0) (cs.getD (s + t) 0) ≤ t
  | 0, _ => by rw [Nat.add_zero, mdist_self]; exact Nat.le_refl _
  | t + 1, h => by
    have := path_dist' hP s t (by omega)
    have := hP.adj (s + t) (by omega)
    have := mdist_tri (cs.getD s 0) (cs.getD (s + t) 0) (cs.getD (s + t + 1) 0)
    rw [show s + (t + 1) = s + t + 1 by omega]
    omega

theorem getD_mem {cs : List Nat} {t : Nat} (h : t < cs.length) : cs.getD t 0 ∈ cs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem endD_le {occ : Array Bool} {g : GW} {cs : List Nat} (hP : Path occ g cs) :
    (g.toEnd (ux (cs.getD 0 0)) (uy (cs.getD 0 0)) (uz (cs.getD 0 0))).toNat ≤ cs.length := by
  have hl : 0 < cs.length := List.length_pos_iff.2 hP.ne
  have hb0 := box_lt (hP.box _ (getD_mem hl))
  unfold GW.toEnd endD
  split
  · have : (1 : UInt32).toNat = 1 := rfl
    rw [this]; omega
  · rename_i hany
    have h2 : 2 ≤ cs.length := by
      refine Classical.byContradiction fun h1 => hany ?_
      have e : cs.length - 1 = 0 := by omega
      have hl0 := hP.last
      rw [e] at hl0
      rw [Array.any_eq_true']
      refine ⟨_, Array.mem_toList_iff.1 hl0, ?_⟩
      simp only
      rw [show d3 (ux (cs.getD 0 0)) (uy (cs.getD 0 0)) (uz (cs.getD 0 0)) (ux (cs.getD 0 0))
          (uy (cs.getD 0 0)) (uz (cs.getD 0 0)) = 0 from by
        apply UInt32.toNat_inj.1
        rw [d3_toNat hb0 hb0, mdist_self]; rfl]
      rfl
    have h1 := foldl_min_u32 (fun (e : C3) =>
        d3 (ux (cs.getD 0 0)) (uy (cs.getD 0 0)) (uz (cs.getD 0 0)) e.x e.y e.z + 2)
      g.e2.toList 1000 (hP.last2 h2)
    rw [← Array.foldl_toList]
    refine Nat.le_trans h1 ?_
    have hb2 := box_lt (hP.box _ (getD_mem (show cs.length - 2 < cs.length by omega)))
    have hd := d3_toNat hb0 hb2
    have hdist := path_dist hP (cs.length - 2) (by omega)
    simp only
    rw [UInt32.toNat_add, hd]
    have : (2 : UInt32).toNat = 2 := rfl
    rw [this, Nat.mod_eq_of_lt (by unfold mdist absd; split <;> split <;> split <;> omega)]
    omega

theorem path_drop {occ : Array Bool} {g : GW} {cs : List Nat} (hP : Path occ g cs) {t : Nat}
    (ht : t < cs.length) : Path occ g (cs.drop t) where
  ne := by intro h; have := congrArg List.length h; simp at this; omega
  box := fun c hc => hP.box c (List.mem_of_mem_drop hc)
  adj := by
    intro u hu
    simp only [List.length_drop] at hu
    have := hP.adj (t + u) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_drop,
      show t + (u + 1) = t + u + 1 by omega]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
    exact this
  fr := by
    intro u hu1 hu2
    simp only [List.length_drop] at hu2
    have := hP.fr (t + u) (by omega) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [List.getD_eq_getElem?_getD] at this
    exact this
  last := by
    have := hP.last
    rw [List.length_drop, List.getD_eq_getElem?_getD, List.getElem?_drop,
      show t + (cs.length - t - 1) = cs.length - 1 by omega]
    rw [List.getD_eq_getElem?_getD] at this
    exact this
  last2 := by
    intro h2
    simp only [List.length_drop] at h2
    have := hP.last2 (by omega)
    rw [List.length_drop, List.getD_eq_getElem?_getD, List.getElem?_drop,
      show t + (cs.length - t - 2) = cs.length - 2 by omega]
    rw [List.getD_eq_getElem?_getD] at this
    exact this

/-! ## The obligations met by a step -/

theorem testBit_hits {occ : Array Bool} {g : GW} {a K : Nat} {S : Nat → List Nat} (hI : GWInv occ g a K S)
    (r mask j : Nat) :
    (g.hits r mask).testBit j = (mask.testBit j || (decide (j < K) && decide (r ∈ S j))) := by
  unfold GW.hits
  rw [← Array.foldl_toList, hI.obs, List.foldl_map]
  have key : ∀ (L : List Nat) (m : Nat), (L.foldl (fun m i =>
      if (mask &&& (mkObl g S i).bit != 0) = true then m
      else if (mkObl g S i).sites.any (fun st => st.c == r) = true then m ||| (mkObl g S i).bit else m) m).testBit j
      = (m.testBit j || (decide (j ∈ L) && !mask.testBit j && decide (r ∈ S j))) := by
    intro L
    induction L with
    | nil => intro m; simp
    | cons i is ih =>
      intro m
      rw [List.foldl_cons, ih]
      have hany : (mkObl g S i).sites.any (fun st => st.c == r) = decide (r ∈ S i) := by
        unfold mkObl
        simp only [List.any_toArray, List.any_map]
        by_cases h : r ∈ S i
        · rw [decide_eq_true h, List.any_eq_true]
          exact ⟨r, h, by simp [mkSite]⟩
        · rw [decide_eq_false h, List.any_eq_false]
          intro c hc; simp only [mkSite, Function.comp, beq_iff_eq]; intro he; subst he; exact h hc
      have hbit : (mkObl g S i).bit = 1 <<< i := bit_eq i
      rw [hany, hbit, and_shift_ne]
      by_cases hij : i = j
      · subst hij
        by_cases hm : mask.testBit i = true
        · rw [if_pos hm]; simp [hm]
        · have hm' : mask.testBit i = false := by simpa using hm
          rw [if_neg hm]
          by_cases hr : r ∈ S i
          · rw [if_pos (by simpa using hr), Nat.testBit_or, testBit_shift]; simp [hm', hr]
          · rw [if_neg (by simpa using hr)]; simp [hm', hr]
      · have hji : j ≠ i := fun h => hij h.symm
        have hmem : decide (j ∈ i :: is) = decide (j ∈ is) := by simp [hji]
        rw [hmem]
        split
        · rfl
        · split
          · rw [Nat.testBit_or, testBit_shift, decide_eq_false hij, Bool.or_false]
          · rfl
  rw [key]
  by_cases hj : j < K
  · by_cases hm : mask.testBit j = true
    · simp [hm]
    · simp [List.mem_range, hj, hm]
  · simp [List.mem_range, hj]

theorem mask_hits {occ : Array Bool} {g : GW} {a K : Nat} {S : Nat → List Nat} (hI : GWInv occ g a K S)
    {mask : Nat} (hm : MaskOf K mask) (r : Nat) : MaskOf K (g.hits r mask) := by
  intro j hj
  rw [testBit_hits hI] at hj
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
  rcases hj with h | h
  · exact hm j h
  · exact h.1

/-! ## A relaxed walk gives a path -/

theorem rw_pos' {occ : Array Bool} {g : GW} {q mask l1 l2 n : Nat} (h : RW occ g q mask l1 l2 n) :
    1 ≤ n := by
  cases h <;> omega

theorem rw_path {occ : Array Bool} {g : GW} {a K : Nat} {S : Nat → List Nat} (hI : GWInv occ g a K S) :
    ∀ {q mask l1 l2 n : Nat}, RW occ g q mask l1 l2 n → Box q → Src occ a q → MaskOf K mask →
      ∃ cs, Path occ g cs ∧ cs.length = n ∧ cs.getD 0 0 = q ∧
        ∀ j, j < K → mask.testBit j = false → ∃ t, 1 ≤ t ∧ t < n ∧ cs.getD t 0 ∈ S j := by
  intro q mask l1 l2 n hw
  induction hw with
  | @close q mask l1 l2 dd hd6 _ _ hb hfull ht0 _ ht1 =>
    intro hq hsrc hm
    refine ⟨[q], ⟨by simp, by simpa using hq, by simp, by intro t h1 h2; simp at h2; omega, ?_,
      by intro h; simp at h⟩, rfl, rfl, ?_⟩
    · exact hI.ent q dd hq hd6 hb ht0 ht1 hsrc
    · intro j hj hmj
      rw [hfull, hI.full] at hmj
      rw [Nat.testBit_two_pow_sub_one] at hmj
      simp [hj] at hmj
  | @step q mask l1 l2 dd n hd6 _ _ hnb hfree hal hw' ih =>
    intro hq hsrc hm
    have hr : Box (mv q dd) := allowed_box hal
    obtain ⟨cs, hP, hlen, h0, hhit⟩ := ih hr (Or.inr ⟨hfree, hal⟩) (mask_hits hI hm _)
    have hl : 0 < cs.length := List.length_pos_iff.2 hP.ne
    have hfr1 : Fr occ g (mv q dd) := by
      unfold Fr freeC
      simp [hnb, hfree, hal]
    refine ⟨q :: cs, ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩, by simp [hlen], rfl, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hq
      · exact hP.box c hc
    · intro t ht
      cases t with
      | zero =>
        show mdist q (cs.getD 0 0) = 1
        rw [h0, mdist_mv hq hd6]
      | succ t =>
        show mdist (cs.getD t 0) (cs.getD (t + 1) 0) = 1
        exact hP.adj t (by simp at ht; omega)
    · intro t h1 h2
      cases t with
      | zero => omega
      | succ t =>
        show Fr occ g (cs.getD t 0)
        cases t with
        | zero => rw [h0]; exact hfr1
        | succ t => exact hP.fr (t + 1) (by omega) (by simp at h2; omega)
    · have := hP.last
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [show cs.length = (cs.length - 1) + 1 by omega]
      exact this
    · intro h2
      simp only [List.length_cons] at h2 ⊢
      by_cases h1 : cs.length = 1
      · -- the walk from mv q dd closes at once: q is two letters before b
        rw [h1]
        show (⟨ux q, uy q, uz q⟩ : C3) ∈ g.e2.toList
        rw [h1] at hlen
        subst hlen
        cases hw' with
        | close hd6' hn1 hn2 hb' _ ht0' hl' ht1' =>
          exact hI.e2 q (mv q dd) _ dd hq hr hd6' hd6 hb' ht0' ht1' (Or.inr ⟨hfree, hal⟩) rfl hn1 hl' hsrc
        | step _ _ _ _ _ _ hw'' => exact absurd (rw_pos' hw'') (by omega)
      · have := hP.last2 (by omega)
        rw [show cs.length + 1 - 2 = (cs.length - 2) + 1 by omega]
        exact this
    · intro j hj hmj
      by_cases hh : (g.hits (mv q dd) mask).testBit j = true
      · rw [testBit_hits hI, hmj] at hh
        simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hh
        exact ⟨1, Nat.le_refl _, by omega, by show cs.getD 0 0 ∈ S j; rw [h0]; exact hh.2⟩
      · obtain ⟨t, ht1, ht2, ht3⟩ := hhit j hj (by simpa using hh)
        exact ⟨t + 1, by omega, by omega, ht3⟩

/-! ## The lower bound is admissible -/

theorem toEnd_adm {occ : Array Bool} {g : GW} {a K : Nat} {S : Nat → List Nat} (hI : GWInv occ g a K S)
    {q mask l1 l2 n : Nat} (hw : RW occ g q mask l1 l2 n) (hq : Box q) (hsrc : Src occ a q)
    (hm : MaskOf K mask) : (g.toEnd (ux q) (uy q) (uz q)).toNat ≤ n := by
  obtain ⟨cs, hP, hlen, h0, _⟩ := rw_path hI hw hq hsrc hm
  have := endD_le hP; rw [h0, hlen] at this; exact this

theorem hObl_adm {occ : Array Bool} {g : GW} {a K : Nat} {S : Nat → List Nat} (hI : GWInv occ g a K S)
    {q mask l1 l2 n : Nat} (hw : RW occ g q mask l1 l2 n) (hq : Box q) (hsrc : Src occ a q)
    (hm : MaskOf K mask) : g.hObl q mask ≤ n := by
  obtain ⟨cs, hP, hlen, h0, hhit⟩ := rw_path hI hw hq hsrc hm
  have hl : 0 < cs.length := List.length_pos_iff.2 hP.ne
  unfold GW.hObl
  split
  · exact Nat.zero_le _
  · rename_i hne
    -- some obligation is not met yet; take the first index t0 at which the path meets one
    have hfull : ¬ ∀ j, j < K → mask.testBit j = true := by
      intro h; apply hne; rw [hI.full]; exact (mask_eq_full hm).2 h
    let p : Nat → Bool := fun t =>
      (List.range K).any fun j => !mask.testBit j && decide (cs.getD t 0 ∈ S j)
    obtain ⟨f1, f2, f3, f4⟩ := firstFrom_spec p (n - 1) 1
    have hex : ∃ j, j < K ∧ mask.testBit j = false := by
      refine Classical.byContradiction fun hc => hfull fun j hj => ?_
      cases hb : mask.testBit j
      · exact absurd ⟨j, hj, hb⟩ hc
      · rfl
    obtain ⟨j1, hj1, hmj1⟩ := hex
    obtain ⟨t1, ht1, ht1n, ht1s⟩ := hhit j1 hj1 hmj1
    have hpt1 : p t1 = true := by
      simp only [p, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      exact ⟨j1, hj1, hmj1, ht1s⟩
    generalize firstFrom p 1 (n - 1) = t0 at f1 f2 f3 f4
    have ht0 : t0 ≤ t1 := by
      refine Classical.byContradiction fun hc => ?_
      have := f3 t1 (by omega) (by omega); rw [hpt1] at this; exact absurd this (by simp)
    have hp0 := f4 (by omega)
    simp only [p, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hp0
    obtain ⟨j0, hj0, hmj0, hs0⟩ := hp0
    -- the bound through obligation j0
    simp only
    rw [← Array.foldl_toList, hI.obs, List.foldl_map]
    refine Nat.le_trans (foldl_cond_min _ _ (x := j0) ?_ _ _ (List.mem_range.2 hj0)) ?_
    · show (mask &&& bit j0 != 0) = false; rw [bit_eq, and_shift_ne]; exact hmj0
    show ((mkObl g S j0).sites.foldl (fun m (st : Site) => min m (d3 (ux q) (uy q) (uz q) st.x st.y st.z)) 1000).toNat
      + g.hk.getD ((mask ||| bit j0) * 8 + j0) 1000 ≤ n
    rw [bit_eq]
    have hdq : ((mkObl g S j0).sites.foldl
        (fun m (st : Site) => min m (d3 (ux q) (uy q) (uz q) st.x st.y st.z)) 1000).toNat ≤ t0 := by
      unfold mkObl
      simp only
      rw [← Array.foldl_toList, List.toList_toArray, List.foldl_map]
      refine Nat.le_trans (foldl_min_u32 (fun c => d3 (ux q) (uy q) (uz q) (mkSite g c).x (mkSite g c).y
        (mkSite g c).z) (S j0) 1000 hs0) ?_
      simp only [mkSite]
      rw [d3_toNat (box_lt hq) (box_lt (hP.box _ (getD_mem (by omega))))]
      have := path_dist hP t0 (by omega)
      rw [h0] at this; exact this
    have hM : MaskOf K (mask ||| 1 <<< j0) := by
      intro j hj
      rw [Nat.testBit_or, testBit_shift] at hj
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hj
      rcases hj with h | h
      · exact hm j h
      · omega
    have hbit : (mask ||| 1 <<< j0).testBit j0 = true := by
      rw [Nat.testBit_or, testBit_shift]; simp
    have hfr0 : Fr occ g ((cs.drop t0).getD 0 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, ← List.getD_eq_getElem?_getD]
      exact hP.fr t0 (by omega) (by omega)
    have hk := hI.hk _ j0 hj0 hbit hM (cs.drop t0) (path_drop hP (by omega)) hfr0
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero,
        ← List.getD_eq_getElem?_getD]; exact hs0)
      (by
        intro j hj hmj
        rw [Nat.testBit_or, testBit_shift] at hmj
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hmj
        obtain ⟨t, ht1', ht2', ht3'⟩ := hhit j hj hmj.1
        have htt : t0 ≤ t := by
          refine Classical.byContradiction fun hc => ?_
          have := f3 t (by omega) (by omega)
          simp only [p, List.any_eq_false, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq] at this
          exact this j hj ⟨hmj.1, ht3'⟩
        refine ⟨cs.getD t 0, ?_, ht3'⟩
        rw [show cs.getD t 0 = (cs.drop t0).getD (t - t0) 0 from by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
            show t0 + (t - t0) = t by omega]]
        exact getD_mem (by simp; omega))
    simp only [List.length_drop] at hk
    omega

/-- the pruning test is sound: if it fires, every relaxed walk from the state is too long -/
theorem prune_adm {occ : Array Bool} {g : GW} {a K : Nat} {S : Nat → List Nat} (hI : GWInv occ g a K S)
    {k q mask l1 l2 n : Nat} (hw : RW occ g q mask l1 l2 n) (hq : Box q) (hsrc : Src occ a q)
    (hm : MaskOf K mask) (hp : g.prune k q mask = true) : g.R < k + n := by
  have h1 := hObl_adm hI hw hq hsrc hm
  have h2 := toEnd_adm hI hw hq hsrc hm
  unfold GW.prune at hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hp
  omega

end L42.SP
