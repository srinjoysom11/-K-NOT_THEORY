/-
  L42.SP.GW.Build — the data that `gwOk` builds satisfy `GWInv`, and the gap of w is a relaxed walk.

  The definitions gEnt, ..., gG name the `let`s of `gwOk` (same code); `gwOk_eq` restates `gwOk` with them.
-/
import L42.SP.GW.Dfs

namespace L42.SP
open Lean42.Spec L42

section
variable (occ : Array Bool) (s : St) (R : Nat)

def gSrcB (c : Nat) : Bool := c == s.hdE || (!occAt occ c && allowed c)

def gEntK : List Nat := [0, 1, 2, 3, 4, 5].filter fun k =>
  !(k == rv (s.fwdL.headD 7) || k == rv (s.fwdL.getD 1 7)) && gSrcB occ s (back s.tlE k)

def gEnt : List (UInt32 × UInt32 × UInt32) := (gEntK occ s).map fun k => let c := back s.tlE k; (ux c, uy c, uz c)

def gE2L : List Nat :=
  ((gEntK occ s).flatMap fun k => ([0, 1, 2, 3, 4, 5].filter fun k2 =>
    !(k2 == rv k || k2 == rv (s.fwdL.headD 7)) && gSrcB occ s (back (back s.tlE k) k2)).map
      fun k2 => back (back s.tlE k) k2).foldl addU []

def gE2 : Array (UInt32 × UInt32 × UInt32) := ((gE2L occ s).map fun c => (ux c, uy c, uz c)).toArray

def gToEnd (c : Nat) : UInt32 := endD (gEnt occ s).toArray (gE2 occ s) (ux c) (uy c) (uz c)

def gGood (c : Nat) : Bool :=
  decide (mdist s.hdE c + (gToEnd occ s c).toNat ≤ R) && decide (2 ≤ avail occ s.hdE s.hdE s.tlE c)

def gCand : List (List Nat) := s.pend.map fun ob => ob.filter (gGood occ s R)

def keepStep (ks : List (List Nat)) (o : List Nat) : List (List Nat) :=
  if ks.any (fun k => k.all (fun c => o.contains c)) then ks else ks ++ [o]

def gChosen : List (List Nat) :=
  (((gCand occ s R).mergeSort (fun o1 o2 => decide (o1.length ≤ o2.length))).foldl keepStep []).take 6

def gK : Nat := (gChosen occ s R).length
def gFull : Nat := bit (gK occ s R) - 1

def gOa : Array Obl :=
  (((List.range (gK occ s R)).zip (gChosen occ s R)).map fun (i, o) =>
      ({ bit := bit i, idx := i,
         sites := (o.map fun c => ({ c := c, x := ux c, y := uy c, z := uz c, toEnd := gToEnd occ s c } : Site)).toArray } : Obl)).toArray

def gSiteAt (i : Nat) : Array Site := ((gOa occ s R).getD i ⟨0, 0, #[]⟩).sites

def gSF : Array (Array (Nat × Nat)) :=
  ((gChosen occ s R).map fun o => (o.map fun c => (c, fmask occ s.tlE c)).toArray).toArray

def gDO (i j : Nat) : Nat := ((gSF occ s R).getD i #[]).foldl (fun m (u : Nat × Nat) => (((gSF occ s R).getD j #[]).foldl
    (fun m (v : Nat × Nat) => min m (legD u.1 u.2 v.1 v.2)) m)) 1000

def gEO (i : Nat) : Nat := ((gSiteAt occ s R i).foldl (fun m (u : Site) => min m u.toEnd) 1000).toNat

def gDa : Array Nat := ((List.range (gK occ s R * 8)).map fun ij => gDO occ s R (ij / 8) (ij % 8)).toArray

def gVal (t : Array Nat) (mask i : Nat) : Nat :=
  if mask == gFull occ s R then gEO occ s R i
  else (List.range (gK occ s R)).foldl (fun m j =>
    if mask &&& bit j != 0 then m
    else min m ((gDa occ s R).getD (i * 8 + j) 1000 + t.getD ((mask ||| bit j) * 8 + j) 1000)) 1000

def gStep (t : Array Nat) (mask : Nat) : Array Nat :=
  (List.range (gK occ s R)).foldl (fun (t : Array Nat) i =>
    if mask &&& bit i == 0 then t else t.set! (mask * 8 + i) (gVal occ s R t mask i)) t

def gHk : Array Nat :=
  (List.range (gFull occ s R + 1)).reverse.foldl (gStep occ s R)
    (Array.replicate ((gFull occ s R + 1) * 8) 1000)

def gG : GW := ⟨s.tlE, R, gFull occ s R, s.fwdL.headD 7, s.fwdL.getD 1 7, gOa occ s R, (gEnt occ s).toArray,
  gE2 occ s, gHk occ s R⟩

theorem gwOk_eq (lim : Nat) : gwOk occ s R lim =
    if (gEnt occ s).isEmpty || (gCand occ s R).any List.isEmpty then (false, 0)
    else if (gG occ s R).prune 0 s.hdE 0 then (false, 0)
    else let r := gwDfs occ (gG occ s R) lim R s.hdE 0 (s.backL.headD 7) (s.backL.getD 1 7) 0 {} 0
      (r.1, r.2.2) := by
  rfl

end

/-! ## Arrays and folds -/

theorem getD_set (t : Array Nat) (p v q d : Nat) :
    (t.set! p v).getD q d = if p = q ∧ p < t.size then v else t.getD q d := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    Array.getD_eq_getD_getElem?]
  by_cases h1 : p = q
  · by_cases h2 : p < t.size
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]; rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), ← h1, Array.getElem?_eq_none (by omega)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

theorem size_set' (t : Array Nat) (p v : Nat) : (t.set! p v).size = t.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem foldl_nested {α β : Type} (f : α → β → UInt32) (B : List β) {u0 : α} {v0 : β} (hv : v0 ∈ B) :
    ∀ (A : List α) (init : UInt32), u0 ∈ A →
      (A.foldl (fun m u => B.foldl (fun m v => min m (f u v)) m) init).toNat ≤ (f u0 v0).toNat := by
  have inner : ∀ (u : α) (L : List β) (m : UInt32), (L.foldl (fun m v => min m (f u v)) m).toNat ≤ m.toNat := by
    intro u L
    induction L with
    | nil => intro m; exact Nat.le_refl _
    | cons z zs ih => intro m; rw [List.foldl_cons]; exact Nat.le_trans (ih _) (u32_min_le_left _ _)
  have outer : ∀ (A : List α) (m : UInt32),
      (A.foldl (fun m u => B.foldl (fun m v => min m (f u v)) m) m).toNat ≤ m.toNat := by
    intro A
    induction A with
    | nil => intro m; exact Nat.le_refl _
    | cons z zs ih => intro m; rw [List.foldl_cons]; exact Nat.le_trans (ih _) (inner _ _ _)
  intro A
  induction A with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons u us ih =>
    intro init h
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_trans (outer _ _) (foldl_min_u32 (f u0) B _ hv)
    · exact ih _ h

theorem testBit_false_of_lt {m K j : Nat} (h : m < 2 ^ K) (hj : K ≤ j) : m.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj))

theorem maskOf_of_le {K m : Nat} (h : m ≤ 2 ^ K - 1) : MaskOf K m := by
  intro j hj
  refine Classical.byContradiction fun hc => ?_
  have := testBit_false_of_lt (m := m) (K := K) (j := j)
    (by have := Nat.one_le_two_pow (n := K); omega) (by omega)
  rw [this] at hj; exact absurd hj (by simp)

theorem le_full_of_maskOf {K m : Nat} (h : MaskOf K m) : m ≤ 2 ^ K - 1 := by
  have : m < 2 ^ K := Nat.lt_pow_two_of_testBit m fun i hi => by
    cases hb : m.testBit i
    · rfl
    · have := h i hb; omega
  omega

theorem lt_or_bit {m j : Nat} (h : m.testBit j = false) : m < m ||| 1 <<< j := by
  have h1 : m ≤ m ||| 1 <<< j := Nat.left_le_or
  have h2 : m ≠ m ||| 1 <<< j := by
    intro he
    have := congrArg (fun x => x.testBit j) he
    simp only [Nat.testBit_or, testBit_shift, decide_true, Bool.or_true, h] at this
    exact absurd this (by simp)
  omega

/-! ## The obligations -/

section
variable {occ : Array Bool} {s : St} {R : Nat}

/-- the site list of obligation i -/
def gS (occ : Array Bool) (s : St) (R : Nat) (i : Nat) : List Nat := (gChosen occ s R).getD i []

theorem gK_le : gK occ s R ≤ 6 := by unfold gK gChosen; exact List.length_take_le _ _

theorem gFull_eq : gFull occ s R = 2 ^ gK occ s R - 1 := by
  unfold gFull; rw [bit_eq, Nat.shiftLeft_eq, Nat.one_mul]

theorem gOa_toList : (gOa occ s R).toList = (List.range (gK occ s R)).map (mkObl (gG occ s R) (gS occ s R)) := by
  unfold gOa
  rw [List.toList_toArray]
  apply List.ext_getElem
  · simp [gK]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    unfold mkObl mkSite gS
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [gK] at h2; exact h2)]
    rfl

theorem gOa_getD {i : Nat} (hi : i < gK occ s R) (d : Obl) :
    (gOa occ s R).getD i d = mkObl (gG occ s R) (gS occ s R) i := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, gOa_toList, List.getElem?_map,
    List.getElem?_range hi]
  rfl

theorem gSiteAt_eq {i : Nat} (hi : i < gK occ s R) :
    (gSiteAt occ s R i).toList = (gS occ s R i).map (mkSite (gG occ s R)) := by
  unfold gSiteAt; rw [gOa_getD hi]; unfold mkObl; simp

theorem srcB_of {c : Nat} (h : Src occ s.hdE c) : gSrcB occ s c = true := by
  unfold gSrcB
  rcases h with h | ⟨hf, ha⟩
  · simp [h]
  · simp [hf, ha]

theorem entK_mem {k : Nat} (hk : k < 6) (h0 : k ≠ rv (s.fwdL.headD 7)) (h1 : k ≠ rv (s.fwdL.getD 1 7))
    (hsrc : Src occ s.hdE (back s.tlE k)) : k ∈ gEntK occ s := by
  unfold gEntK
  refine List.mem_filter.2 ⟨by simp; omega, ?_⟩
  rw [srcB_of hsrc, Bool.and_true]
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨h0, h1⟩

/-- the entry cells: every cell from which the last letter can step into b -/
theorem gEnt_complete {c k : Nat} (hc : Box c) (hk : k < 6) (hb : mv c k = s.tlE)
    (h0 : k ≠ rv (s.fwdL.headD 7)) (h1 : k ≠ rv (s.fwdL.getD 1 7)) (hsrc : Src occ s.hdE c) :
    (ux c, uy c, uz c) ∈ gEnt occ s := by
  have hback : back s.tlE k = c := by rw [← hb]; exact mv_back hc hk
  unfold gEnt
  rw [List.mem_map]
  exact ⟨k, entK_mem hk h0 h1 (by rw [hback]; exact hsrc), by simp only [hback]⟩

theorem mem_addU (l : List Nat) (c x : Nat) : x ∈ addU l c ↔ x = c ∨ x ∈ l := by
  unfold addU
  by_cases h : l.contains c = true
  · rw [if_pos h]
    have hc : c ∈ l := List.elem_iff.1 h
    constructor
    · exact Or.inr
    · rintro (rfl | h'); exact hc; exact h'
  · rw [if_neg h]; simp

theorem mem_foldl_addU : ∀ (L : List Nat) (acc : List Nat) (x : Nat), x ∈ L ∨ x ∈ acc → x ∈ L.foldl addU acc
  | [], _, _, h => by simpa using h
  | c :: cs, acc, x, h => by
    rw [List.foldl_cons]
    refine mem_foldl_addU cs _ x ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr ((mem_addU _ _ _).2 (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr ((mem_addU _ _ _).2 (Or.inr h))

/-- the cells two letters before b: every cell from which the last two letters can reach b -/
theorem gE2_complete {c2 c k k2 : Nat} (hc2 : Box c2) (hc : Box c) (hk : k < 6) (hk2 : k2 < 6)
    (hb : mv c k = s.tlE) (h0 : k ≠ rv (s.fwdL.headD 7)) (h1 : k ≠ rv (s.fwdL.getD 1 7))
    (hsrc : Src occ s.hdE c) (hc2c : mv c2 k2 = c) (hkk : k ≠ rv k2) (h20 : k2 ≠ rv (s.fwdL.headD 7))
    (hsrc2 : Src occ s.hdE c2) : (ux c2, uy c2, uz c2) ∈ (gE2 occ s).toList := by
  have hback : back s.tlE k = c := by rw [← hb]; exact mv_back hc hk
  have hback2 : back c k2 = c2 := by rw [← hc2c]; exact mv_back hc2 hk2
  have hk2k : k2 ≠ rv k := by
    intro h; apply hkk; rw [h, rv_eq, rv_eq, rev_rev]
  unfold gE2
  rw [List.toList_toArray, List.mem_map]
  refine ⟨c2, ?_, rfl⟩
  unfold gE2L
  refine mem_foldl_addU _ _ _ (Or.inl ?_)
  rw [List.mem_flatMap]
  refine ⟨k, entK_mem hk h0 h1 (by rw [hback]; exact hsrc), ?_⟩
  rw [List.mem_map]
  refine ⟨k2, List.mem_filter.2 ⟨by simp; omega, ?_⟩, by rw [hback, hback2]⟩
  rw [hback, hback2, srcB_of hsrc2, Bool.and_true]
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨hk2k, h20⟩

theorem gSF_toList {i : Nat} (hi : i < gK occ s R) :
    ((gSF occ s R).getD i #[]).toList = (gS occ s R i).map (fun c => (c, fmask occ s.tlE c)) := by
  have hi' : i < (gChosen occ s R).length := hi
  unfold gSF gS
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  simp

theorem foldl_nested_nat {α β : Type} (f : α → β → Nat) (B : List β) {u0 : α} {v0 : β} (hv : v0 ∈ B) :
    ∀ (A : List α) (init : Nat), u0 ∈ A →
      A.foldl (fun m u => B.foldl (fun m v => min m (f u v)) m) init ≤ f u0 v0 := by
  have inner : ∀ (u : α) (L : List β) (m : Nat), L.foldl (fun m v => min m (f u v)) m ≤ m := by
    intro u L
    induction L with
    | nil => intro m; exact Nat.le_refl _
    | cons z zs ih => intro m; rw [List.foldl_cons]; exact Nat.le_trans (ih _) (Nat.min_le_left _ _)
  have inner2 : ∀ (u : α) (L : List β) (m : Nat), v0 ∈ L → L.foldl (fun m v => min m (f u v)) m ≤ f u v0 := by
    intro u L
    induction L with
    | nil => intro m h; exact absurd h List.not_mem_nil
    | cons z zs ih =>
      intro m h
      rw [List.foldl_cons]
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_trans (inner _ _ _) (Nat.min_le_right _ _)
      · exact ih _ h
  have outer : ∀ (A : List α) (m : Nat), A.foldl (fun m u => B.foldl (fun m v => min m (f u v)) m) m ≤ m := by
    intro A
    induction A with
    | nil => intro m; exact Nat.le_refl _
    | cons z zs ih => intro m; rw [List.foldl_cons]; exact Nat.le_trans (ih _) (inner _ _ _)
  intro A
  induction A with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons u us ih =>
    intro init h
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_trans (outer _ _) (inner2 _ _ _ hv)
    · exact ih _ h

/-! ## The Held-Karp table -/

/-- the table entries for masks above m are admissible -/
def AdmAbove (occ : Array Bool) (s : St) (R : Nat) (t : Array Nat) (m : Nat) : Prop :=
  ∀ M i, m < M → M ≤ gFull occ s R → i < gK occ s R → M.testBit i = true →
    Adm occ (gG occ s R) (gK occ s R) (gS occ s R) M i (t.getD (M * 8 + i) 1000)

theorem gDa_getD {i j : Nat} (hi : i < gK occ s R) (hj : j < 8) :
    (gDa occ s R).getD (i * 8 + j) 1000 = gDO occ s R i j := by
  unfold gDa
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [show (i * 8 + j) / 8 = i by omega, show (i * 8 + j) % 8 = j by omega]

/-- the value computed for the entry (m, i) is admissible -/
theorem gVal_adm {t : Array Nat} {m i : Nat} (hA : AdmAbove occ s R t m) (hm : m ≤ gFull occ s R)
    (hi : i < gK occ s R) (hmi : m.testBit i = true) :
    Adm occ (gG occ s R) (gK occ s R) (gS occ s R) m i (gVal occ s R t m i) := by
  have hK := gK_le (occ := occ) (s := s) (R := R)
  have hmK : MaskOf (gK occ s R) m := maskOf_of_le (by rw [← gFull_eq]; exact hm)
  intro cs hP hfr0 h0 hhit
  have hl : 0 < cs.length := List.length_pos_iff.2 hP.ne
  have hb0 := box_lt (hP.box _ (getD_mem hl))
  unfold gVal
  split
  · -- all obligations met: the bound to the end
    rename_i hfull
    unfold gEO
    rw [← Array.foldl_toList, gSiteAt_eq hi, List.foldl_map]
    refine Nat.le_trans (foldl_min_u32 (fun c => (mkSite (gG occ s R) c).toEnd) _ 1000 h0) ?_
    exact endD_le hP
  · rename_i hne
    have hex : ∃ j, j < gK occ s R ∧ m.testBit j = false := by
      refine Classical.byContradiction fun hc => hne ?_
      rw [gFull_eq]
      refine (mask_eq_full hmK).2 fun j hj => ?_
      cases hb : m.testBit j
      · exact absurd ⟨j, hj, hb⟩ hc
      · rfl
    let p : Nat → Bool := fun t =>
      (List.range (gK occ s R)).any fun j => !m.testBit j && decide (cs.getD t 0 ∈ gS occ s R j)
    obtain ⟨f1, f2, f3, f4⟩ := firstFrom_spec p cs.length 0
    obtain ⟨j1, hj1, hmj1⟩ := hex
    obtain ⟨c1, hc1, hc1s⟩ := hhit j1 hj1 hmj1
    obtain ⟨t1, ht1, ht1e⟩ := List.mem_iff_getElem.1 hc1
    have hpt1 : p t1 = true := by
      simp only [p, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      refine ⟨j1, hj1, hmj1, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1]; simp only [Option.getD_some, ht1e]
      exact hc1s
    generalize firstFrom p 0 cs.length = t0 at f1 f2 f3 f4
    have ht0 : t0 ≤ t1 := by
      refine Classical.byContradiction fun hc => ?_
      have := f3 t1 (by omega) (by omega); rw [hpt1] at this; exact absurd this (by simp)
    have hp0 := f4 (by omega)
    simp only [p, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hp0
    obtain ⟨j0, hj0, hmj0, hs0⟩ := hp0
    refine Nat.le_trans (foldl_cond_min _ _ (x := j0) ?_ _ _ (List.mem_range.2 hj0)) ?_
    · show (m &&& bit j0 != 0) = false; rw [bit_eq, and_shift_ne]; exact hmj0
    rw [gDa_getD hi (by omega), bit_eq]
    have hdo : gDO occ s R i j0 ≤ t0 := by
      unfold gDO
      simp only [← Array.foldl_toList, gSF_toList hi, gSF_toList hj0, List.foldl_map]
      refine Nat.le_trans (foldl_nested_nat (fun u v => legD u (fmask occ s.tlE u) v (fmask occ s.tlE v))
        (gS occ s R j0) hs0 (gS occ s R i) 1000 h0) ?_
      have := legD_le (occ := occ) (b := s.tlE) (c := fun t => cs.getD t 0) (s := 0) (t := t0)
        (fun t _ ht => hP.box _ (getD_mem (by omega))) (fun t _ ht => hP.adj t (by omega)) (Nat.zero_le _)
        (fun t _ ht => by
          cases t with
          | zero => exact hfr0
          | succ t => exact hP.fr (t + 1) (by omega) (by omega))
      simpa using this
    have hM : (m ||| 1 <<< j0) ≤ gFull occ s R := by
      rw [gFull_eq]
      apply le_full_of_maskOf
      intro j hj
      rw [Nat.testBit_or, testBit_shift] at hj
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hj
      rcases hj with h | h
      · exact hmK j h
      · omega
    have hbit : (m ||| 1 <<< j0).testBit j0 = true := by rw [Nat.testBit_or, testBit_shift]; simp
    have hfrt : Fr occ (gG occ s R) ((cs.drop t0).getD 0 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, ← List.getD_eq_getElem?_getD]
      cases t0 with
      | zero => exact hfr0
      | succ t => exact hP.fr (t + 1) (by omega) (by omega)
    have hk := hA _ j0 (lt_or_bit hmj0) hM hj0 hbit (cs.drop t0) (path_drop hP (by omega)) hfrt
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero,
        ← List.getD_eq_getElem?_getD]; exact hs0)
      (by
        intro j hj hmj
        rw [Nat.testBit_or, testBit_shift] at hmj
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hmj
        obtain ⟨c, hc, hcs⟩ := hhit j hj hmj.1
        obtain ⟨t, ht, hte⟩ := List.mem_iff_getElem.1 hc
        have hct : cs.getD t 0 = c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; simp only [Option.getD_some, hte]
        have htt : t0 ≤ t := by
          refine Classical.byContradiction fun hc' => ?_
          have := f3 t (by omega) (by omega)
          simp only [p, List.any_eq_false, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq] at this
          exact this j hj ⟨hmj.1, by rw [hct]; exact hcs⟩
        refine ⟨c, ?_, hcs⟩
        rw [← hct, show cs.getD t 0 = (cs.drop t0).getD (t - t0) 0 from by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
            show t0 + (t - t0) = t by omega]]
        exact getD_mem (by simp; omega))
    simp only [List.length_drop] at hk
    omega

/-- processing mask m sets the admissible entries (m, i) and keeps the entries above m -/
theorem gStep_adm {t : Array Nat} {m : Nat} (hA : AdmAbove occ s R t m) (hm : m ≤ gFull occ s R)
    (hsz : t.size = (gFull occ s R + 1) * 8) :
    (gStep occ s R t m).size = (gFull occ s R + 1) * 8 ∧ AdmAbove occ s R (gStep occ s R t m) m ∧
      ∀ i, i < gK occ s R → m.testBit i = true →
        Adm occ (gG occ s R) (gK occ s R) (gS occ s R) m i ((gStep occ s R t m).getD (m * 8 + i) 1000) := by
  have hK := gK_le (occ := occ) (s := s) (R := R)
  let P : Array Nat → List Nat → Prop := fun t' done =>
    t'.size = (gFull occ s R + 1) * 8 ∧ AdmAbove occ s R t' m ∧
      ∀ i ∈ done, m.testBit i = true →
        Adm occ (gG occ s R) (gK occ s R) (gS occ s R) m i (t'.getD (m * 8 + i) 1000)
  have h := foldl_inv (fun (t : Array Nat) i =>
      if m &&& bit i == 0 then t else t.set! (m * 8 + i) (gVal occ s R t m i)) P
    (List.range (gK occ s R)) (by
      intro t' done i hi ⟨h1, h2, h3⟩
      have hiK : i < gK occ s R := List.mem_range.1 hi
      show P (if (m &&& bit i == 0) = true then t' else t'.set! (m * 8 + i) (gVal occ s R t' m i)) (done ++ [i])
      by_cases hz : (m &&& bit i == 0) = true
      · rw [if_pos hz]
        refine ⟨h1, h2, fun i' hi' hb => ?_⟩
        rcases List.mem_append.1 hi' with hi' | hi'
        · exact h3 i' hi' hb
        · rw [List.mem_singleton] at hi'; subst hi'
          have : (m &&& bit i' != 0) = true := by rw [bit_eq, and_shift_ne]; exact hb
          simp only [bne_iff_ne, ne_eq] at this; simp only [beq_iff_eq] at hz; exact absurd hz this
      · rw [if_neg hz]
        have hv := gVal_adm h2 hm hiK
        have hidx : m * 8 + i < t'.size := by rw [h1]; omega
        refine ⟨by rw [size_set', h1], ?_, ?_⟩
        · intro M i' hM1 hM2 hi' hb
          rw [getD_set, if_neg (by omega)]
          exact h2 M i' hM1 hM2 hi' hb
        · intro i' hi' hb
          rw [getD_set]
          by_cases he : i = i'
          · subst he; rw [if_pos ⟨rfl, hidx⟩]; exact hv hb
          · rw [if_neg (by omega)]
            rcases List.mem_append.1 hi' with hi' | hi'
            · exact h3 i' hi' hb
            · rw [List.mem_singleton] at hi'; exact absurd hi'.symm he)
    t [] ⟨hsz, hA, fun i hi => absurd hi List.not_mem_nil⟩
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun i hi hb => h3 i (by simp [hi]) hb⟩

theorem gHk_fold : ∀ n (t : Array Nat), n ≤ gFull occ s R + 1 → t.size = (gFull occ s R + 1) * 8 →
    (∀ M i, n ≤ M → M ≤ gFull occ s R → i < gK occ s R → M.testBit i = true →
      Adm occ (gG occ s R) (gK occ s R) (gS occ s R) M i (t.getD (M * 8 + i) 1000)) →
    ∀ M i, M ≤ gFull occ s R → i < gK occ s R → M.testBit i = true →
      Adm occ (gG occ s R) (gK occ s R) (gS occ s R) M i
        (((List.range n).reverse.foldl (gStep occ s R) t).getD (M * 8 + i) 1000)
  | 0, t, _, _, hA => fun M i h1 h2 h3 => hA M i (Nat.zero_le _) h1 h2 h3
  | n + 1, t, hn, hsz, hA => by
    rw [List.range_succ, List.reverse_append, show [n].reverse = [n] from rfl, List.singleton_append,
      List.foldl_cons]
    obtain ⟨s1, s2, s3⟩ := gStep_adm (t := t) (m := n) (fun M i h1 h2 h3 h4 => hA M i (by omega) h2 h3 h4)
      (by omega) hsz
    refine gHk_fold n _ (by omega) s1 ?_
    intro M i h1 h2 h3 h4
    by_cases he : M = n
    · subst he; exact s3 i h3 h4
    · exact s2 M i (by omega) h2 h3 h4

theorem gHk_adm {M i : Nat} (h1 : M ≤ gFull occ s R) (h2 : i < gK occ s R) (h3 : M.testBit i = true) :
    Adm occ (gG occ s R) (gK occ s R) (gS occ s R) M i ((gHk occ s R).getD (M * 8 + i) 1000) :=
  gHk_fold _ _ (Nat.le_refl _) (by simp) (fun M i h _ _ _ => absurd h (by omega)) M i h1 h2 h3

/-- the data built by `gwOk` satisfy `GWInv` -/
theorem gInv : GWInv occ (gG occ s R) s.hdE (gK occ s R) (gS occ s R) where
  hK := gK_le
  full := gFull_eq
  obs := gOa_toList
  ent := fun c k hc hk hb h0 h1 hsrc => by
    show (ux c, uy c, uz c) ∈ (gEnt occ s).toArray.toList
    rw [List.toList_toArray]; exact gEnt_complete hc hk hb h0 h1 hsrc
  e2 := fun c2 c k k2 hc2 hc hk hk2 hb h0 h1 hsrc hcc hkk h20 hsrc2 =>
    gE2_complete hc2 hc hk hk2 hb h0 h1 hsrc hcc hkk h20 hsrc2
  hk := fun M i hi hb hm => gHk_adm (by rw [gFull_eq]; exact le_full_of_maskOf hm) hi hb

end

end L42.SP
