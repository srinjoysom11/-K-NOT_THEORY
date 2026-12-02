/-
  Lean42.Passive -- a strand that crosses the old side `B` and the new side `R` of a fan triangle and nothing else
  (DELTA_TO_R.md, 2.5, "passive chord"; section 3, case A0).

  The strand is renamed: the event with `B` is replaced by the event with `R`, which is the same event with `B`
  renamed `R`.  Three facts are needed:
  * both crossings give the same over/under bit (Lemma H), because the strand is above or below the plane of the
    Delta-triangle over the whole drawn triangle, and the path edges `B`, `R` are in that plane;
  * the signs of the two crossings are equal (the strand enters through one side and leaves through the other);
  * the other events of the strand are not between the two crossings (no feature in the open triangle).
-/
import Lean42.Frame
import Lean42.Prof

namespace Lean42

/-- rename the edge `B` to `R` -/
def swapE (B R : Edge) (x : Edge) : Edge := if x = B then R else x

/-- rename the edge `B` to `R` in the name of a crossing -/
def swapN (B R : Edge) (n : CName) : CName := (swapE B R n.1, swapE B R n.2)

theorem ev1_of_xing (a b : ℚ) (e e' : Edge) (hna : nonAdj e e' = true) (x : Xing) (hx : xing a b e e' = some x) :
    ev1 a b e e' = some (x.s, ⟨if x.eOver then (e, e') else (e', e), x.eOver, x.pos⟩) := by
  unfold ev1 evFrom
  rw [if_pos hna, hx]
  rfl

theorem ev1_none_of_xing (a b : ℚ) (e e' : Edge) (hx : xing a b e e' = none) : ev1 a b e e' = none := by
  unfold ev1 evFrom
  rw [hx]
  split_ifs <;> rfl

/-! ### Heights of the strand over the plane of the Delta-triangle -/

section heights
variable {α β : ℚ} {tA tB tC : Pt}

/-- the strand `(u, v)` is on one side of the plane of the Delta-triangle over the drawn Delta-triangle -/
structure Free (α β : ℚ) (tA tB tC : Pt) (u v : Pt) : Prop where
  ne : ∀ s : ℚ, 0 ≤ s → s ≤ 1 → InDrawn α β tA tB tC (lerp3 u v s) → hgt α β tA tB tC (lerp3 u v s) ≠ 0
  same : ∀ s s' : ℚ, 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 → InDrawn α β tA tB tC (lerp3 u v s) →
    InDrawn α β tA tB tC (lerp3 u v s') → (0 < hgt α β tA tB tC (lerp3 u v s) ↔ 0 < hgt α β tA tB tC (lerp3 u v s'))

/-- the weak form of `Free` used at a single crossing: off the plane at interior points over the drawn triangle -/
def FreeOpen (α β : ℚ) (tA tB tC : Pt) (u v : Pt) : Prop :=
  ∀ s : ℚ, 0 < s → s < 1 → InDrawn α β tA tB tC (lerp3 u v s) → hgt α β tA tB tC (lerp3 u v s) ≠ 0

theorem Free.toOpen {α β : ℚ} {tA tB tC u v : Pt} (h : Free α β tA tB tC u v) : FreeOpen α β tA tB tC u v :=
  fun s h0 h1 hin => h.ne s h0.le h1.le hin

theorem free_of_notin (hO : Odet α β tA tB tC ≠ 0) (u v : Pt)
    (hfree : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 u v t ∉ tri tA tB tC) : Free α β tA tB tC u v where
  ne := fun s hs0 hs1 hin h0 => hfree s hs0 hs1 (H0 hO _ hin h0)
  same := fun s s' hs0 hs1 hs0' hs1' hin hin' =>
    ⟨fun hp => H1 hO u v hfree s s' ⟨hs0, hs1⟩ ⟨hs0', hs1'⟩ hin hin' hp,
     fun hp => H1 hO u v hfree s' s ⟨hs0', hs1'⟩ ⟨hs0, hs1⟩ hin' hin hp⟩

/-- the height of the strand above the plane at a crossing is the difference of the heights of the two edges -/
theorem hgt_cross (a b : ℚ) (u v m1 m2 : Pt) (x : Xing) (h : xing a b (u, v) (m1, m2) = some x)
    (h1 : hgt a b tA tB tC m1 = 0) (h2 : hgt a b tA tB tC m2 = 0) :
    hgt a b tA tB tC (lerp3 u v x.s) = (u 2 + x.s * (v 2 - u 2)) - (m1 2 + x.t * (m2 2 - m1 2)) := by
  have hpt := xing_point a b (u, v) (m1, m2) x h
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have hz : zT a b tA tB tC (lerp3 u v x.s) = zT a b tA tB tC (lerp3 m1 m2 x.t) := by
    unfold zT
    rw [la_prj (α := a) (β := b) (a := tA) (b := tB) (c := tC) _ _ hpt,
      lb_prj (α := a) (β := b) (a := tA) (b := tB) (c := tC) _ _ hpt,
      lc_prj (α := a) (β := b) (a := tA) (b := tB) (c := tC) _ _ hpt]
  have hm : hgt a b tA tB tC (lerp3 m1 m2 x.t) = 0 := by
    rw [hgt_lerp, h1, h2]; ring
  have hmz : (lerp3 m1 m2 x.t) 2 = zT a b tA tB tC (lerp3 m1 m2 x.t) := by
    unfold hgt at hm; linarith
  unfold hgt
  rw [hz, ← hmz, lerp3_apply, lerp3_apply]

/-- **Over or under is a property of the strand**: at a crossing of the strand with a path edge `(m1, m2)` in the plane
    of the Delta-triangle, the strand is over iff it is above the plane. -/
theorem eOver_iff (a b : ℚ) (u v m1 m2 : Pt) (x : Xing) (h : xing a b (u, v) (m1, m2) = some x)
    (h1 : hgt a b tA tB tC m1 = 0) (h2 : hgt a b tA tB tC m2 = 0) :
    (x.eOver = true ↔ 0 < hgt a b tA tB tC (lerp3 u v x.s)) := by
  have hd := (xing_data a b (u, v) (m1, m2) x h).1
  have hpt := xing_point a b (u, v) (m1, m2) x h
  simp only [dP, dQ] at hpt
  rw [← prj_lerp3, ← prj_lerp3] at hpt
  have hz : zT a b tA tB tC (lerp3 u v x.s) = zT a b tA tB tC (lerp3 m1 m2 x.t) := by
    unfold zT
    rw [la_prj (α := a) (β := b) (a := tA) (b := tB) (c := tC) _ _ hpt,
      lb_prj (α := a) (β := b) (a := tA) (b := tB) (c := tC) _ _ hpt,
      lc_prj (α := a) (β := b) (a := tA) (b := tB) (c := tC) _ _ hpt]
  have hm : hgt a b tA tB tC (lerp3 m1 m2 x.t) = 0 := by
    rw [hgt_lerp, h1, h2]; ring
  have hmz : (lerp3 m1 m2 x.t) 2 = zT a b tA tB tC (lerp3 m1 m2 x.t) := by
    unfold hgt at hm; linarith
  rw [hd]
  simp only [lerp3_apply] at hmz
  unfold hgt
  rw [hz, ← hmz, lerp3_apply]
  simp only [Fin.isValue]
  constructor <;> intro hh <;> linarith

/-- the heights of the two edges differ at the crossing if the strand is not in the plane there -/
theorem hz_of_hgt (a b : ℚ) (u v m1 m2 : Pt) (x : Xing) (h : xing a b (u, v) (m1, m2) = some x)
    (h1 : hgt a b tA tB tC m1 = 0) (h2 : hgt a b tA tB tC m2 = 0)
    (hne : hgt a b tA tB tC (lerp3 u v x.s) ≠ 0) :
    (u, v).1 2 + x.s * ((u, v).2 2 - (u, v).1 2) ≠ (m1, m2).1 2 + x.t * ((m1, m2).2 2 - (m1, m2).1 2) := by
  intro heq
  apply hne
  rw [hgt_cross (tA := tA) (tB := tB) (tC := tC) a b u v m1 m2 x h h1 h2]
  simp only at heq
  linarith

end heights

theorem pos_iff_of_mul_pos {x y : ℚ} (h : 0 < x * y) : 0 < x ↔ 0 < y := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨fun _ => hy, fun _ => hx⟩
  · exact ⟨fun h => absurd h (not_lt.2 hx.le), fun h => absurd h (not_lt.2 hy.le)⟩

/-! ### The passive strand -/

section passive
variable {α β : ℚ} {a b c tA tB tC : Pt}

theorem nonAdj_ne {e e' : Edge} (h : nonAdj e e' = true) : e ≠ e' := by
  unfold nonAdj at h
  exact (of_decide_eq_true h).1

/-- **A passive strand.**  A strand that crosses the old side `B = (a, b)` and the new side `R = (c, b)` has, in the code
    of the strand, the event with `R` equal to the event with `B` renamed. -/
theorem passive_ev (hO : Odet α β a b c ≠ 0) (u v : Pt)
    (hnaB : nonAdj (u, v) (a, b) = true) (hnaR : nonAdj (u, v) (c, b) = true)
    (hB : (xing α β (u, v) (a, b)).isSome) (hR : (xing α β (u, v) (c, b)).isSome)
    (hpa : hgt α β tA tB tC a = 0) (hpb : hgt α β tA tB tC b = 0) (hpc : hgt α β tA tB tC c = 0)
    (hdr : ∀ x : Pt, 0 ≤ la α β a b c x → 0 ≤ lb α β a b c x → 0 ≤ lc α β a b c x → InDrawn α β tA tB tC x)
    (hfr : Free α β tA tB tC u v) :
    ∃ xB xR : Xing, xing α β (u, v) (a, b) = some xB ∧ xing α β (u, v) (c, b) = some xR ∧
      xR.eOver = xB.eOver ∧ xR.pos = xB.pos := by
  obtain ⟨xB, hxB⟩ := Option.isSome_iff_exists.1 hB
  obtain ⟨xR, hxR⟩ := Option.isSome_iff_exists.1 hR
  obtain ⟨sB, tB', aB, cB, rB⟩ := xing_B_data hO u v xB hxB
  obtain ⟨sR, tR', cR, aR, rR⟩ := xing_R_data hO u v xR hxR
  -- the over bits
  have hbB := eOver_iff (tA := tA) (tB := tB) (tC := tC) α β u v a b xB hxB hpa hpb
  have hbR := eOver_iff (tA := tA) (tB := tB) (tC := tC) α β u v c b xR hxR hpc hpb
  have hHB : la α β a b c (lerp3 u v xB.s) ≥ 0 ∧ lb α β a b c (lerp3 u v xB.s) ≥ 0 ∧ lc α β a b c (lerp3 u v xB.s) ≥ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [aB]; linarith [rB.2.2.2]
    · rw [← tB']; linarith [rB.2.2.1]
    · rw [cB]
  have hHR : la α β a b c (lerp3 u v xR.s) ≥ 0 ∧ lb α β a b c (lerp3 u v xR.s) ≥ 0 ∧ lc α β a b c (lerp3 u v xR.s) ≥ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [aR]
    · rw [← tR']; linarith [rR.2.2.1]
    · rw [cR]; linarith [rR.2.2.2]
  have hsame := hfr.same xB.s xR.s rB.1.le rB.2.1.le rR.1.le rR.2.1.le (hdr _ hHB.1 hHB.2.1 hHB.2.2) (hdr _ hHR.1 hHR.2.1 hHR.2.2)
  have hover : xB.eOver = xR.eOver := by
    rw [Bool.eq_iff_iff, hbB, hbR]; exact hsame
  -- the signs
  have hdB := xing_data α β (u, v) (a, b) xB hxB
  have hdR := xing_data α β (u, v) (c, b) xR hxR
  have heqB := den_eq α β (u, v) (a, b)
  have heqR := den_eq α β (u, v) (c, b)
  simp only [dP, dQ] at heqB heqR
  rw [lf_B hO, lf_B hO] at heqB
  rw [lf_R hO, lf_R hO] at heqR
  -- the slopes of `lc` and `la` have opposite signs
  have hcB : lc α β a b c u + xB.s * (lc α β a b c v - lc α β a b c u) = 0 := by rw [← lc_lerp]; exact cB
  have haR : la α β a b c u + xR.s * (la α β a b c v - la α β a b c u) = 0 := by rw [← la_lerp]; exact aR
  have hcR : 0 < lc α β a b c u + xR.s * (lc α β a b c v - lc α β a b c u) := by
    rw [← lc_lerp, cR]; linarith [rR.2.2.2]
  have haB : 0 < la α β a b c u + xB.s * (la α β a b c v - la α β a b c u) := by
    rw [← la_lerp, aB]; linarith [rB.2.2.2]
  have hprod : (lc α β a b c u - lc α β a b c v) * (la α β a b c u - la α β a b c v) < 0 := by
    set Dc := lc α β a b c u - lc α β a b c v with hDc
    set Da := la α β a b c u - la α β a b c v with hDa
    have e1 : (xB.s - xR.s) * Dc > 0 := by nlinarith
    have e2 : (xR.s - xB.s) * Da > 0 := by nlinarith
    by_contra hcon; push_neg at hcon
    have := mul_pos e1 e2
    nlinarith [mul_nonneg (sq_nonneg (xB.s - xR.s)) hcon]
  -- the events
  have hBe := ev1_of_xing α β (u, v) (a, b) hnaB xB hxB
  have hRe := ev1_of_xing α β (u, v) (c, b) hnaR xR hxR
  have hne : (u, v) ≠ (a, b) := nonAdj_ne hnaB
  have hpos : xB.pos = xR.pos := by
    rw [hdB.2, hdR.2, ← hover]
    have hden : 0 < (pd α β (u, v) (a, b)).2.2.1 ↔ 0 < (pd α β (u, v) (c, b)).2.2.1 := by
      have hO2 : 0 < Odet α β a b c ^ 2 := by positivity
      have hm : 0 < (pd α β (u, v) (a, b)).2.2.1 * (pd α β (u, v) (c, b)).2.2.1 := by
        rw [heqB, heqR]
        have : (Odet α β a b c * lc α β a b c u - Odet α β a b c * lc α β a b c v) *
            (-Odet α β a b c * la α β a b c u - -Odet α β a b c * la α β a b c v) =
            -(Odet α β a b c ^ 2 * ((lc α β a b c u - lc α β a b c v) * (la α β a b c u - la α β a b c v))) := by ring
        rw [this]
        exact neg_pos.2 (mul_neg_of_pos_of_neg hO2 hprod)
      exact pos_iff_of_mul_pos hm
    cases xB.eOver <;> simp [hden]
  exact ⟨xB, xR, hxB, hxR, hover.symm, hpos.symm⟩

end passive

end Lean42
