/-
  Lean42.Local -- the local layer of the fan (ideation/FAN_PLAN.md): from simple facts about one fan triangle
  (where the end points of each edge are drawn, which sides it may cross) to the strand hypotheses `hstr` of the case
  lemmas.  The tool is the classification of a segment against a triangle (SideCount.lean).
-/
import Lean42.SideCount
import Lean42.StepA1s
import Lean42.StepA1r
import Lean42.StepFBB
import Lean42.StepFBR
import Lean42.StepFRR
import Lean42.StepFX2
import Lean42.StepCFirst
import Lean42.StepCLast

set_option autoImplicit false

namespace Lean42

section strands
variable {α β : ℚ} {a b c tA tB tC : Pt}

theorem isSome_false_none {x : Option Xing} (h : x.isSome = false) : x = none := by
  cases x <;> simp_all

/-- **A strand with both ends drawn outside the triangle** that does not cross the side `L = (a, c)` is passive or
    misses the triangle (classification: it crosses no side or exactly two). -/
theorem strand_out (hO : Odet α β a b c ≠ 0) (e : Edge)
    (hu : ∃ k : Fin 3, cd α β a b c k e.1 < 0) (hv : ∃ k : Fin 3, cd α β a b c k e.2 < 0)
    (hc : NoCorner α β a b c e.1 e.2) (hL : (xing α β e (a, c)).isSome = false)
    (hnB : nonAdj e (a, b) = true) (hnR : nonAdj e (c, b) = true) (hfr : Free α β tA tB tC e.1 e.2) :
    ev1 α β e (a, c) = none ∧
      ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c tA tB tC e) := by
  obtain ⟨u, v⟩ := e
  refine ⟨ev1_none_of_xing α β _ _ (isSome_false_none hL), ?_⟩
  rcases two_sides hO u v hu hv hc with h0 | ⟨i, j, hij, hi, hj, -⟩
  · left
    have hB : xing α β (u, v) (a, b) = none := by
      have := h0 2; simp only [sideE] at this; exact Option.not_isSome_iff_eq_none.1 this
    have hR : xing α β (u, v) (c, b) = none := by
      have := h0 0; simp only [sideE] at this; exact Option.not_isSome_iff_eq_none.1 this
    exact ⟨ev1_none_of_xing α β _ _ hB, ev1_none_of_xing α β _ _ hR⟩
  · right
    have hL' : ∀ k : Fin 3, (xing α β (u, v) (sideE a b c k)).isSome = true → k ≠ 1 := by
      rintro k hk rfl; simp only [sideE] at hk; rw [hk] at hL; exact absurd hL (by simp)
    have hi1 := hL' i hi
    have hj1 := hL' j hj
    have hB : (xing α β (u, v) (a, b)).isSome = true := by
      fin_cases i <;> fin_cases j <;> simp_all [sideE]
    have hR : (xing α β (u, v) (c, b)).isSome = true := by
      fin_cases i <;> fin_cases j <;> simp_all [sideE]
    exact ⟨hnB, hnR, hB, hR, hfr⟩

/-! ### The triangle as its own plane -/

theorem hgt_self_a : hgt α β a b c a = 0 := by simp [hgt, zT, la_a, lb_a, lc_a]
theorem hgt_self_b (hO : Odet α β a b c ≠ 0) : hgt α β a b c b = 0 := by
  simp [hgt, zT, la_b hO, lb_b hO, lc_b]
theorem hgt_self_c (hO : Odet α β a b c ≠ 0) : hgt α β a b c c = 0 := by
  simp [hgt, zT, la_c hO, lb_c, lc_c hO]

/-! ### Kinds of edges in one fan triangle -/

/-- an edge that has no event with the three sides and is not drawn in the open triangle -/
def Inert (α β : ℚ) (a b c : Pt) (e : Edge) : Prop :=
  ev1 α β e (a, c) = none ∧ ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none ∧
    ∀ r : ℚ, 0 < r → r < 1 → ¬ ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 e.1 e.2 r)

/-- a strand of the case A0: free, both ends drawn outside, through no corner, not crossing `L` -/
def OutStrand (α β : ℚ) (a b c : Pt) (e : Edge) : Prop :=
  Free α β a b c e.1 e.2 ∧ (∃ k : Fin 3, cd α β a b c k e.1 < 0) ∧ (∃ k : Fin 3, cd α β a b c k e.2 < 0) ∧
    NoCorner α β a b c e.1 e.2 ∧ (xing α β e (a, c)).isSome = false ∧ nonAdj e (a, b) = true ∧
    nonAdj e (c, b) = true

theorem hstr_of_kind (hO : Odet α β a b c ≠ 0) (e : Edge) (h : Inert α β a b c e ∨ OutStrand α β a b c e) :
    ev1 α β e (a, c) = none ∧
      ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c a b c e) := by
  rcases h with ⟨h1, h2, h3, -⟩ | ⟨hfr, hu, hv, hc, hL, hnB, hnR⟩
  · exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
  · exact strand_out hO e hu hv hc hL hnB hnR hfr

/-- **The local case A0** (no critical point in the triangle): the configuration of `stepA0`. -/
theorem localA0 (hO : Odet α β a b c ≠ 0) (post : List Edge)
    (hnd : ((a, b) :: post).Nodup) (hRn : (c, b) ∉ (a, b) :: post)
    (hpd : ParDistinct α β ((a, b) :: post)) (hpd' : ParDistinct α β ((a, c) :: (c, b) :: post))
    (hk : ∀ e ∈ post, Inert α β a b c e ∨ OutStrand α β a b c e)
    (hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2) :
    A0Cfg α β a b c a b c [] post where
  hO := hO
  hnd := hnd
  hRn := hRn
  hpd := hpd
  hpd' := hpd'
  hpa := hgt_self_a
  hpb := hgt_self_b hO
  hpc := hgt_self_c hO
  hdr := fun _ h1 h2 h3 => ⟨h1, h2, h3⟩
  hstr := fun e he => hstr_of_kind hO e (hk e he)
  hNF := hNF

/-- a strand that crosses the side `L`: free, both ends drawn outside, through no corner -/
def LStrand (α β : ℚ) (a b c : Pt) (e : Edge) : Prop :=
  Free α β a b c e.1 e.2 ∧ (∃ k : Fin 3, cd α β a b c k e.1 < 0) ∧ (∃ k : Fin 3, cd α β a b c k e.2 < 0) ∧
    NoCorner α β a b c e.1 e.2 ∧ (xing α β e (a, c)).isSome = true ∧ nonAdj e (a, b) = true ∧
    nonAdj e (c, b) = true ∧ nonAdj e (a, c) = true

/-- a strand crossing `L` crosses exactly one of `B`, `R` -/
theorem lstrand_cases (hO : Odet α β a b c ≠ 0) (e : Edge) (h : LStrand α β a b c e) :
    CrossLB α β a b c a b c e ∨ CrossLR α β a b c a b c e := by
  obtain ⟨hfr, hu, hv, hc, hL, hnB, hnR, hnL⟩ := h
  obtain ⟨u, v⟩ := e
  rcases two_sides hO u v hu hv hc with h0 | ⟨i, j, hij, hi, hj, hk⟩
  · exact absurd hL (by have := h0 1; simpa [sideE] using this)
  · have hL1 := hk 1 (by simpa [sideE] using hL)
    have hB := hk 2
    have hR := hk 0
    rcases hL1 with rfl | rfl
    · fin_cases j
      · right
        refine ⟨hnL, hnR, hL, by simpa [sideE] using hj, ?_, hfr⟩
        apply ev1_none_of_xing
        have := mt hB (by decide)
        simpa [sideE] using this
      · exact absurd rfl hij
      · left
        refine ⟨hnB, hnL, by simpa [sideE] using hj, hL, ?_, hfr⟩
        apply ev1_none_of_xing
        have := mt hR (by decide)
        simpa [sideE] using this
    · fin_cases i
      · right
        refine ⟨hnL, hnR, hL, by simpa [sideE] using hi, ?_, hfr⟩
        apply ev1_none_of_xing
        have := mt hB (by decide)
        simpa [sideE] using this
      · exact absurd rfl hij
      · left
        refine ⟨hnB, hnL, by simpa [sideE] using hi, hL, ?_, hfr⟩
        apply ev1_none_of_xing
        have := mt hR (by decide)
        simpa [sideE] using this

/-- **The local case A1** (one strand crosses `L`, no other critical point): the step is A1s or A1r. -/
theorem localA1 (hO : Odet α β a b c ≠ 0) (post : List Edge) (e0 : Edge) (he0 : e0 ∈ post)
    (hnd : ((a, b) :: post).Nodup) (hRn : (c, b) ∉ (a, b) :: post) (hLn : (a, c) ∉ post)
    (hLB : (a, c) ≠ (a, b))
    (hpd : ParDistinct α β ((a, b) :: post)) (hpd' : ParDistinct α β ((a, c) :: (c, b) :: post))
    (h0 : LStrand α β a b c e0)
    (hk : ∀ e ∈ post, e ≠ e0 → Inert α β a b c e ∨ OutStrand α β a b c e)
    (hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2) :
    ColEq (gevs α β ((a, b) :: post)) (gevs α β ((a, c) :: (c, b) :: post)) := by
  rcases lstrand_cases hO e0 h0 with hs | hr
  · have := stepA1s (pre := []) (post := post) (e0 := e0)
      { hO := hO, hnd := hnd, hRn := hRn, hLn := hLn, hpd := hpd, hpd' := hpd', hpa := hgt_self_a,
        hpb := hgt_self_b hO, hpc := hgt_self_c hO, hdr := fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, he0 := he0, hcr := hs,
        hstr := fun e he hne => hstr_of_kind hO e (hk e he hne), hNF := hNF } hLB
    simpa using this
  · exact stepA1r
      { hO := hO, hnd := hnd, hRn := hRn, hLn := hLn, hpd := hpd, hpd' := hpd', hpa := hgt_self_a,
        hpb := hgt_self_b hO, hpc := hgt_self_c hO, hdr := fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, he0 := he0, hcr := hr,
        hstr := fun e he hne => hstr_of_kind hO e (hk e he hne), hNF := hNF }

theorem xing_isSome_rev (u v : Pt) (e' : Edge) :
    (xing α β (v, u) e').isSome ↔ (xing α β (u, v) e').isSome := by
  rw [xing_isSome_iff, xing_isSome_iff]
  simp only [lf, dP, dQ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem lerp3_rev (u v : Pt) (t : ℚ) : lerp3 v u t = lerp3 u v (1 - t) := by
  unfold lerp3; ext i; simp; ring

theorem noCorner_rev (u v : Pt) (h : NoCorner α β a b c u v) : NoCorner α β a b c v u := by
  intro t h0 h1 j k hjk hj
  rw [lerp3_rev] at hj ⊢
  exact h (1 - t) (by linarith) (by linarith) j k hjk hj

/-- `one_side` with the inner end first -/
theorem one_side' (hO : Odet α β a b c ≠ 0) (v w : Pt)
    (hv : ∀ k : Fin 3, 0 < cd α β a b c k v) (hw : ∃ k : Fin 3, cd α β a b c k w < 0)
    (hc : NoCorner α β a b c v w) :
    ∃ i : Fin 3, (xing α β (v, w) (sideE a b c i)).isSome ∧
      ∀ k : Fin 3, (xing α β (v, w) (sideE a b c k)).isSome → k = i := by
  obtain ⟨i, hi, hk⟩ := one_side hO w v hw hv (noCorner_rev v w hc)
  exact ⟨i, (xing_isSome_rev (α := α) (β := β) v w _).1 hi, fun k h => hk k ((xing_isSome_rev (α := α) (β := β) v w _).2 h)⟩

/-- an arm of a vertex drawn in the open triangle crosses exactly one of `B`, `R` (it does not cross `L`) -/
theorem arm_cases (hO : Odet α β a b c ≠ 0) (u v : Pt) (hio : (∀ k : Fin 3, 0 < cd α β a b c k u) ∨
      (∀ k : Fin 3, 0 < cd α β a b c k v))
    (hc : NoCorner α β a b c u v) (hL : (xing α β (u, v) (a, c)).isSome = false) (horder : (∀ k : Fin 3, 0 < cd α β a b c k u) → ∃ k : Fin 3, cd α β a b c k v < 0)
    (horder' : (∀ k : Fin 3, 0 < cd α β a b c k v) → ∃ k : Fin 3, cd α β a b c k u < 0) :
    ((xing α β (u, v) (a, b)).isSome = true ∧ ev1 α β (u, v) (c, b) = none) ∨
    ((xing α β (u, v) (c, b)).isSome = true ∧ ev1 α β (u, v) (a, b) = none) := by
  have key : ∃ i : Fin 3, (xing α β (u, v) (sideE a b c i)).isSome ∧
      ∀ k : Fin 3, (xing α β (u, v) (sideE a b c k)).isSome → k = i := by
    rcases hio with hi | hi
    · exact one_side' hO u v hi (horder hi) hc
    · exact one_side hO u v (horder' hi) hi hc
  obtain ⟨i, hi, hk⟩ := key
  fin_cases i
  · right
    refine ⟨by simpa [sideE] using hi, ev1_none_of_xing α β _ _ ?_⟩
    have := mt (hk 2) (by decide); simpa [sideE] using this
  · exact absurd (by simpa [sideE] using hi) (by rw [hL]; simp)
  · left
    refine ⟨by simpa [sideE] using hi, ev1_none_of_xing α β _ _ ?_⟩
    have := mt (hk 0) (by decide); simpa [sideE] using this

/-- an arm of a vertex: free, its outer end drawn outside, through no corner, not crossing `L` -/
def ArmOK (α β : ℚ) (a b c : Pt) (e : Edge) : Prop :=
  Free α β a b c e.1 e.2 ∧ NoCorner α β a b c e.1 e.2 ∧ (xing α β e (a, c)).isSome = false ∧
    nonAdj e (a, b) = true ∧ nonAdj e (c, b) = true

/-- **The local case V** (one vertex drawn in the open triangle, no other critical point): FBB, FRR or FBR. -/
theorem localV (hO : Odet α β a b c ≠ 0) (post post1 post2 : List Edge) (em ep : Edge)
    (hpost : post = post1 ++ em :: ep :: post2) (hmp : em ≠ ep) (hV : em.2 = ep.1)
    (hnd : ((a, b) :: post).Nodup) (hRn : (c, b) ∉ (a, b) :: post) (hLn : (a, c) ∉ post)
    (hpd : ParDistinct α β ((a, b) :: post)) (hpd' : ParDistinct α β ((a, c) :: (c, b) :: post))
    (hVin : ∀ k : Fin 3, 0 < cd α β a b c k em.2)
    (hmo : ∃ k : Fin 3, cd α β a b c k em.1 < 0) (hpo : ∃ k : Fin 3, cd α β a b c k ep.2 < 0)
    (hm : ArmOK α β a b c em) (hp : ArmOK α β a b c ep)
    (hk : ∀ e ∈ post, e ≠ em → e ≠ ep → Inert α β a b c e ∨ OutStrand α β a b c e)
    (hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2)
    (hvx : ∀ e ∈ post, e ≠ em → e ≠ ep → ∀ r : ℚ, 0 < r → r < 1 → prj α β (lerp3 e.1 e.2 r) ≠ prj α β em.2) :
    ColEq (gevs α β ((a, b) :: post)) (gevs α β ((a, c) :: (c, b) :: post)) := by
  have hem : em ∈ post := by rw [hpost]; simp
  have hep : ep ∈ post := by rw [hpost]; simp
  obtain ⟨hfm, hcm, hLm, hnBm, hnRm⟩ := hm
  obtain ⟨hfp, hcp, hLp, hnBp, hnRp⟩ := hp
  have hVin' : ∀ k : Fin 3, 0 < cd α β a b c k ep.1 := by rw [← hV]; exact hVin
  have cm := arm_cases hO em.1 em.2 (Or.inr hVin) hcm hLm
    (fun h => by obtain ⟨k, hk⟩ := hmo; exact absurd (h k) (not_lt.2 hk.le))
    (fun _ => hmo)
  have cp := arm_cases hO ep.1 ep.2 (Or.inl hVin') hcp hLp (fun _ => hpo)
    (fun h => by obtain ⟨k, hk⟩ := hpo; exact absurd (h k) (not_lt.2 hk.le))
  have hmL : ev1 α β em (a, c) = none := ev1_none_of_xing α β _ _ (isSome_false_none hLm)
  have hpL : ev1 α β ep (a, c) = none := ev1_none_of_xing α β _ _ (isSome_false_none hLp)
  have hstr : ∀ e ∈ post, e ≠ em → e ≠ ep → ev1 α β e (a, c) = none ∧
      ((ev1 α β e (a, b) = none ∧ ev1 α β e (c, b) = none) ∨ PassiveAt α β a b c a b c e) :=
    fun e he h1 h2 => hstr_of_kind hO e (hk e he h1 h2)
  rcases cm with ⟨mB, mR⟩ | ⟨mR, mB⟩ <;> rcases cp with ⟨pB, pR⟩ | ⟨pR, pB⟩
  · exact stepFBB (post1 := post1) (post2 := post2)
      { hO := hO, hnd := hnd, hRn := hRn, hLn := hLn, hpd := hpd, hpd' := hpd', hpa := hgt_self_a,
        hpb := hgt_self_b hO, hpc := hgt_self_c hO, hdr := fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, hem := hem, hep := hep,
        hmp := hmp, hV := hV, hVin := hVin, hmB := ⟨hnBm, mB⟩, hmL := hmL, hmR := mR, hpB := ⟨hnBp, pB⟩,
        hpL := hpL, hpR := pR, hfrm := hfm, hfrp := hfp, hstr := hstr, hNF := hNF, hvx := hvx } hpost
  · have := stepFBR (pre := []) (post1 := post1) (post2 := post2) (eB := em) (eR := ep)
      { hO := hO, hnd := hnd, hRn := hRn, hLn := hLn, hpd := hpd, hpd' := hpd', hpa := hgt_self_a,
        hpb := hgt_self_b hO, hpc := hgt_self_c hO, hdr := fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, hem := hem, hep := hep,
        hmp := hmp, hV := hV, hVin := hVin, hcase := Or.inl ⟨rfl, rfl⟩, hBx := ⟨hnBm, mB⟩, hBL := hmL, hBR := mR,
        hRx := ⟨hnRp, pR⟩, hRB := pB, hRL := hpL, hfrm := hfm, hfrp := hfp,
        hstr := hstr, hNF := hNF, hvx := hvx } hpost
    simpa using this
  · have := stepFBR (pre := []) (post1 := post1) (post2 := post2) (eB := ep) (eR := em)
      { hO := hO, hnd := hnd, hRn := hRn, hLn := hLn, hpd := hpd, hpd' := hpd', hpa := hgt_self_a,
        hpb := hgt_self_b hO, hpc := hgt_self_c hO, hdr := fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, hem := hem, hep := hep,
        hmp := hmp, hV := hV, hVin := hVin, hcase := Or.inr ⟨rfl, rfl⟩, hBx := ⟨hnBp, pB⟩, hBL := hpL, hBR := pR,
        hRx := ⟨hnRm, mR⟩, hRB := mB, hRL := hmL, hfrm := hfm, hfrp := hfp,
        hstr := hstr, hNF := hNF, hvx := hvx } hpost
    simpa using this
  · exact stepFRR (post1 := post1) (post2 := post2)
      { hO := hO, hnd := hnd, hRn := hRn, hLn := hLn, hpd := hpd, hpd' := hpd', hpa := hgt_self_a,
        hpb := hgt_self_b hO, hpc := hgt_self_c hO, hdr := fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, hem := hem, hep := hep,
        hmp := hmp, hV := hV, hVin := hVin, hmR := ⟨hnRm, mR⟩, hmL := hmL, hmB := mB, hpR := ⟨hnRp, pR⟩,
        hpL := hpL, hpB := pB, hfrm := hfm, hfrp := hfp, hstr := hstr, hNF := hNF, hvx := hvx } hpost

theorem xing_none_of_ev1 (e f : Edge) (hn : nonAdj e f = true) (h : ev1 α β e f = none) : xing α β e f = none := by
  unfold ev1 evFrom at h
  rw [if_pos hn] at h
  cases hx : xing α β e f with
  | none => rfl
  | some x => rw [hx] at h; simp at h

/-- an out-strand with a point drawn in the open triangle is passive -/
theorem passive_of_inner (hO : Odet α β a b c ≠ 0) (e : Edge) (h : OutStrand α β a b c e) (r : ℚ) (hr0 : 0 < r)
    (hr1 : r < 1) (hin : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 e.1 e.2 r)) :
    ev1 α β e (a, c) = none ∧ PassiveAt α β a b c a b c e := by
  have hs := strand_out hO e h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 h.1
  refine ⟨hs.1, ?_⟩
  rcases hs.2 with ⟨hB, hR⟩ | hp
  · exfalso
    obtain ⟨u, v⟩ := e
    obtain ⟨i, hi⟩ := inside_cross hO u v r hr0 hr1.le hin h.2.1 h.2.2.2.1
    have hL := h.2.2.2.2.1
    fin_cases i
    · have := xing_none_of_ev1 (α := α) (β := β) _ _ h.2.2.2.2.2.2 hR
      simp [sideE] at hi; rw [this] at hi; simp at hi
    · simp [sideE] at hi; rw [hL] at hi; simp at hi
    · have := xing_none_of_ev1 (α := α) (β := β) _ _ h.2.2.2.2.2.1 hB
      simp [sideE] at hi; rw [this] at hi; simp at hi
  · exact hp

/-- **The local case X** (one crossing of two edges drawn in the open triangle, no other critical point). -/
theorem localX (hO : Odet α β a b c ≠ 0) (post : List Edge) (e1 e2 : Edge) (x0 : Xing)
    (he1 : e1 ∈ post) (he2 : e2 ∈ post) (h12 : e1 ≠ e2)
    (hnd : ((a, b) :: post).Nodup) (hRn : (c, b) ∉ (a, b) :: post) (hLn : (a, c) ∉ post)
    (hpd : ParDistinct α β ((a, b) :: post)) (hpd' : ParDistinct α β ((a, c) :: (c, b) :: post))
    (h1 : OutStrand α β a b c e1) (h2 : OutStrand α β a b c e2)
    (hn12 : nonAdj e1 e2 = true) (hx : xing α β e1 e2 = some x0) (hov : x0.eOver = true)
    (hin : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 e1.1 e1.2 x0.s))
    (hk : ∀ e ∈ post, e ≠ e1 → e ≠ e2 → Inert α β a b c e ∨ OutStrand α β a b c e)
    (hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → ¬ (e = e1 ∧ f = e2) → ¬ (e = e2 ∧ f = e1) →
      NoShared α β a b c e.1 e.2 f.1 f.2)
    (hvx : ∀ e ∈ post, e ≠ e1 → e ≠ e2 → ∀ r : ℚ, 0 < r → r < 1 →
      prj α β (lerp3 e.1 e.2 r) ≠ prj α β (lerp3 e1.1 e1.2 x0.s)) :
    ColEq (gevs α β ((a, b) :: post)) (gevs α β ((a, c) :: (c, b) :: post)) := by
  obtain ⟨xs0, xs1, xt0, xt1⟩ := (xing_params α β e1 e2 x0 hx).2.2
  have hpt := xing_point α β e1 e2 x0 hx
  have hin2 : ∀ k : Fin 3, 0 < cd α β a b c k (lerp3 e2.1 e2.2 x0.t) := by
    intro k
    have hp : prj α β (lerp3 e1.1 e1.2 x0.s) = prj α β (lerp3 e2.1 e2.2 x0.t) := by
      rw [prj_lerp3, prj_lerp3]; exact hpt
    rw [← cd_prj k _ _ hp]; exact hin k
  obtain ⟨hL1, hp1⟩ := passive_of_inner hO e1 h1 x0.s xs0 xs1 hin
  obtain ⟨hL2, hp2⟩ := passive_of_inner hO e2 h2 x0.t xt0 xt1 hin2
  exact stepFX
    { hO := hO, hnd := hnd, hRn := hRn, hLn := hLn, hpd := hpd, hpd' := hpd', hpa := hgt_self_a,
      hpb := hgt_self_b hO, hpc := hgt_self_c hO, hdr := fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, he1 := he1, he2 := he2,
      h12 := h12, hp1 := hp1, hp2 := hp2, hL1 := hL1, hL2 := hL2, hn12 := hn12, hx := hx, hov := hov, hin := hin,
      hstr := fun e he a1 a2 => hstr_of_kind hO e (hk e he a1 a2), hNF := hNF, hvx := hvx }

/-! ### The corner cases -/

theorem ev1_none_of_adj (e f : Edge) (h : nonAdj e f = false) : ev1 α β e f = none := by
  unfold ev1; rw [if_neg (by simp [h])]

/-- an out-strand that crosses neither `L` nor `R` is inert -/
theorem inert_of_out (hO : Odet α β a b c ≠ 0) (e : Edge) (h : OutStrand α β a b c e)
    (hR : (xing α β e (c, b)).isSome = false) : Inert α β a b c e := by
  have hs := strand_out hO e h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 h.1
  have hRn : ev1 α β e (c, b) = none := ev1_none_of_xing α β _ _ (isSome_false_none hR)
  rcases hs with ⟨hL, ⟨hB, -⟩ | hp⟩
  · refine ⟨hL, hB, hRn, fun r h0 h1 hin => ?_⟩
    have := (passive_of_inner hO e h r h0 h1 hin).2.2.2.2.1
    rw [hR] at this; exact absurd this (by simp)
  · exact absurd hp.2.2.2.1 (by rw [hR]; simp)

theorem lb_swap (x : Pt) : lb α β a c b x = lc α β a b c x := by
  simp only [lb, lc, Odet, det2]; rw [← neg_div_neg_eq]; congr 1 <;> ring

theorem lc_swap (x : Pt) : lc α β a c b x = lb α β a b c x := by
  simp only [lb, lc, Odet, det2]; rw [← neg_div_neg_eq]; congr 1 <;> ring

theorem la_swap (x : Pt) : la α β a c b x = la α β a b c x := by
  unfold la; rw [lb_swap (a := a) (b := b) (c := c), lc_swap (a := a) (b := b) (c := c)]; ring

theorem odet_swap : Odet α β a c b = -Odet α β a b c := by simp only [Odet, det2]; ring

theorem inside_swap (x : Pt) : (∀ k : Fin 3, 0 < cd α β a c b k x) ↔ (∀ k : Fin 3, 0 < cd α β a b c k x) := by
  constructor <;> intro h k <;> fin_cases k
  · have := h 0; simpa [cd, la_swap] using this
  · have := h 2; simpa [cd, lc_swap] using this
  · have := h 1; simpa [cd, lb_swap] using this
  · have := h 0; simpa [cd, la_swap] using this
  · have := h 2; simpa [cd, lb_swap] using this
  · have := h 1; simpa [cd, lc_swap] using this

/-- **The local case C-first**: the first fan triangle `(a, b*, z1)`; the last edge `g` of the list ends at the
    corner `a`.  If `g` enters the triangle it leaves through `R` (C-first, an R1 move), otherwise it is inert (A0). -/
theorem localCF (hO : Odet α β a b c ≠ 0) (post1 : List Edge) (g : Edge) (hg2 : g.2 = a)
    (hnd : ((a, b) :: (post1 ++ [g])).Nodup) (hRn : (c, b) ∉ (a, b) :: (post1 ++ [g])) (hLn : (a, c) ∉ post1 ++ [g])
    (hpd : ParDistinct α β ((a, b) :: (post1 ++ [g])))
    (hpd' : ParDistinct α β ((a, c) :: (c, b) :: (post1 ++ [g])))
    (hgo : ∃ k : Fin 3, cd α β a b c k g.1 < 0) (hgc : NoCorner α β a b c g.1 g.2)
    (hgL : xing α β g (a, c) = none) (hgB : xing α β g (a, b) = none) (hgn : nonAdj g (c, b) = true)
    (hgfr : FreeOpen α β a b c g.1 g.2)
    (hk : ∀ e ∈ post1, Inert α β a b c e ∨ OutStrand α β a b c e)
    (hNF : ∀ e ∈ post1 ++ [g], ∀ f ∈ post1 ++ [g], e ≠ f → NoShared α β a b c e.1 e.2 f.1 f.2) :
    ColEq (gevs α β ((a, b) :: (post1 ++ [g]))) (gevs α β ((a, c) :: (c, b) :: (post1 ++ [g]))) := by
  have hgB' : ev1 α β g (a, b) = none := ev1_none_of_xing α β _ _ hgB
  have hgL' : ev1 α β g (a, c) = none := ev1_none_of_xing α β _ _ hgL
  by_cases hR : (xing α β g (c, b)).isSome = true
  · exact stepCFirst
      { hO := hO, hnd := hnd, hRn := hRn, hLn := hLn, hpd := hpd, hpd' := hpd', hpa := hgt_self_a,
        hpb := hgt_self_b hO, hpc := hgt_self_c hO, hdr := fun _ h1 h2 h3 => ⟨h1, h2, h3⟩, hg2 := hg2,
        hgR := ⟨hgn, hR⟩, hgB := hgB', hgL := hgL', hgfr := hgfr,
        hstr := fun e he => hstr_of_kind hO e (hk e he), hNF := hNF }
  · have hR' : xing α β g (c, b) = none := isSome_false_none (by simpa using hR)
    have hgI : Inert α β a b c g := by
      refine ⟨hgL', hgB', ev1_none_of_xing α β _ _ hR', fun r h0 h1 hin => ?_⟩
      obtain ⟨u, v⟩ := g
      obtain ⟨i, hi⟩ := inside_cross hO u v r h0 h1.le hin hgo hgc
      fin_cases i
      · simp [sideE] at hi; rw [hR'] at hi; simp at hi
      · simp [sideE] at hi; rw [hgL] at hi; simp at hi
      · simp [sideE] at hi; rw [hgB] at hi; simp at hi
    have := stepA0 (localA0 hO (post1 ++ [g]) hnd hRn hpd hpd' (fun e he => by
      rcases List.mem_append.1 he with h | h
      · exact hk e h
      · rw [List.mem_singleton.1 h]; exact Or.inl hgI) hNF)
    simpa using this

end strands

end Lean42
