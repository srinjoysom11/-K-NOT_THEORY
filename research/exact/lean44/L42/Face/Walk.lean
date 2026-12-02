/-
  L42.Face.Walk -- the walk algebra behind the face rule F1 (DMON2.md, section 1).

  Plain Lean 4, no Mathlib.  A word is a list of letters 0..5 (e w n s u d).  `sumV w` is the total step
  of the word, `vertsFrom v w` lists the points v, v + w_0, ..., v + sumV w.  Three facts are proved.
  * Cutting a word cuts its vertex list: `vertsFrom_append`, `vsetFrom_append`.
  * A word with no letter and its reverse (a "geodesic word") is monotone along each of its letters:
    the component of the walk along a direction c never decreases when no letter is the reverse of c
    (`vertsFrom_dot_le`, `vertsFrom_dot_ge`).
  * Hence two corner points of a geodesic word are never vertices of it (`corner_append`, `corner_swap`).
    These are the "free corner" conditions of the flips used in `L42.Face.Low`.
-/
import L42.NF.Basic

namespace L42.Face
open Lean42.Spec

/-! ## Points -/

theorem v3_add_assoc (a b c : V3) : a + b + c = a + (b + c) := by
  apply V3.ext' <;> simp <;> omega
theorem v3_add_comm (a b : V3) : a + b = b + a := by
  apply V3.ext' <;> simp <;> omega
theorem v3_add_zero (a : V3) : a + 0 = a := by
  apply V3.ext' <;> simp
theorem v3_zero_add (a : V3) : 0 + a = a := by
  apply V3.ext' <;> simp

/-- the total step of a word -/
def sumV : List Nat → V3
  | [] => 0
  | d :: ds => unit d + sumV ds

@[simp] theorem sumV_nil : sumV [] = 0 := rfl
@[simp] theorem sumV_cons (d : Nat) (ds : List Nat) : sumV (d :: ds) = unit d + sumV ds := rfl

theorem sumV_append (x y : List Nat) : sumV (x ++ y) = sumV x + sumV y := by
  induction x with
  | nil => simp [v3_zero_add]
  | cons d x ih => simp [ih, v3_add_assoc]

/-- the points of the walk from v, without the end point -/
def vsetFrom (v : V3) (l : List Nat) : List V3 := (vertsFrom v l).dropLast

theorem vertsFrom_ne_nil (v : V3) (l : List Nat) : vertsFrom v l ≠ [] := by
  cases l <;> simp [vertsFrom]

theorem vertsFrom_append (x y : List Nat) (v : V3) :
    vertsFrom v (x ++ y) = (vertsFrom v x).dropLast ++ vertsFrom (v + sumV x) y := by
  induction x generalizing v with
  | nil => simp [vertsFrom, v3_add_zero]
  | cons d x ih =>
    have h := ih (v + unit d)
    have hne := vertsFrom_ne_nil (v + unit d) x
    simp only [List.cons_append, vertsFrom, sumV_cons, v3_add_assoc] at h ⊢
    rw [h, List.dropLast_cons_of_ne_nil hne]
    simp

theorem vsetFrom_append (x y : List Nat) (v : V3) :
    vsetFrom v (x ++ y) = vsetFrom v x ++ vsetFrom (v + sumV x) y := by
  unfold vsetFrom
  rw [vertsFrom_append, List.dropLast_append_of_ne_nil (vertsFrom_ne_nil _ _)]

theorem vset_eq (w : List Nat) : vset w = vsetFrom 0 w := by
  unfold vset vsetFrom
  rw [List.dropLast_eq_take]
  simp [verts, length_vertsFrom]

/-- the walk is its points without the end point, then the end point -/
theorem vertsFrom_eq (v : V3) (l : List Nat) : vertsFrom v l = vsetFrom v l ++ [v + sumV l] := by
  have := vertsFrom_append l [] v
  simpa [vertsFrom, vsetFrom] using this

theorem mem_vertsFrom_end (v : V3) (l : List Nat) : v + sumV l ∈ vertsFrom v l := by
  rw [vertsFrom_eq]; simp

theorem mem_vertsFrom_cons (v : V3) (d : Nat) (l : List Nat) (q : V3) :
    q ∈ vertsFrom v (d :: l) ↔ q = v ∨ q ∈ vertsFrom (v + unit d) l := by
  simp [vertsFrom]

/-! ## Components along a direction -/

theorem six (c : Nat) (hc : c < 6) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega

/-- the component of a point along the unit vector of direction c -/
def dot (c : Nat) (p : V3) : Int := p.x * (unit c).x + p.y * (unit c).y + p.z * (unit c).z

theorem dot_add (c : Nat) (p q : V3) : dot c (p + q) = dot c p + dot c q := by
  unfold dot; simp only [V3.add_x, V3.add_y, V3.add_z]; rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega

theorem dot_zero (c : Nat) : dot c 0 = 0 := by simp [dot]

theorem dot_unit_self {c : Nat} (hc : c < 6) : dot c (unit c) = 1 := by
  rcases six c hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dot, unit]

theorem dot_unit_rev {c : Nat} (hc : c < 6) : dot c (unit (rev c)) = -1 := by
  rcases six c hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dot, unit, rev]

theorem dot_unit_perp {c d : Nat} (hc : c < 6) (hd : d < 6) (h1 : d ≠ c) (h2 : d ≠ rev c) :
    dot c (unit d) = 0 := by
  rcases six c hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases six d hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [dot, unit, rev]

theorem dot_unit_nonneg {c d : Nat} (hc : c < 6) (hd : d < 6) (h : d ≠ rev c) : 0 ≤ dot c (unit d) := by
  by_cases h1 : d = c
  · subst h1; rw [dot_unit_self hc]; omega
  · rw [dot_unit_perp hc hd h1 h]; omega

/-- no letter of `l` is the reverse of c, and all letters are directions -/
def NoRev (c : Nat) (l : List Nat) : Prop := ∀ x ∈ l, x < 6 ∧ x ≠ rev c

theorem dot_sumV_nonneg {c : Nat} (hc : c < 6) : ∀ {l : List Nat}, NoRev c l → 0 ≤ dot c (sumV l)
  | [], _ => by simp [dot_zero]
  | d :: l, h => by
    have h1 := h d (by simp)
    have h2 : NoRev c l := fun x hx => h x (by simp [hx])
    have := dot_sumV_nonneg hc h2
    have := dot_unit_nonneg hc h1.1 h1.2
    simp only [sumV_cons, dot_add]; omega

/-- along a direction c the component never decreases (no letter is the reverse of c): every point of
    the walk is at most as far as the end point -/
theorem vertsFrom_dot_le {c : Nat} (hc : c < 6) :
    ∀ {l : List Nat}, NoRev c l → ∀ (v : V3), ∀ q ∈ vertsFrom v l, dot c q ≤ dot c (v + sumV l)
  | [], _, v, q, hq => by simp [vertsFrom] at hq; subst hq; simp [v3_add_zero]
  | d :: l, h, v, q, hq => by
    have h1 := h d (by simp)
    have h2 : NoRev c l := fun x hx => h x (by simp [hx])
    have hs := dot_sumV_nonneg hc h2
    have hd := dot_unit_nonneg hc h1.1 h1.2
    have e : v + sumV (d :: l) = v + unit d + sumV l := by simp [v3_add_assoc]
    rw [mem_vertsFrom_cons] at hq
    rcases hq with rfl | hq
    · rw [e]; simp only [dot_add]; omega
    · have := vertsFrom_dot_le hc h2 (v + unit d) q hq
      rw [e]; exact this

/-- and every point is at least as far as the start point -/
theorem vertsFrom_dot_ge {c : Nat} (hc : c < 6) :
    ∀ {l : List Nat}, NoRev c l → ∀ (v : V3), ∀ q ∈ vertsFrom v l, dot c v ≤ dot c q
  | [], _, v, q, hq => by simp [vertsFrom] at hq; subst hq; omega
  | d :: l, h, v, q, hq => by
    have h1 := h d (by simp)
    have h2 : NoRev c l := fun x hx => h x (by simp [hx])
    have hd := dot_unit_nonneg hc h1.1 h1.2
    rw [mem_vertsFrom_cons] at hq
    rcases hq with rfl | hq
    · omega
    · have := vertsFrom_dot_ge hc h2 (v + unit d) q hq
      rw [dot_add] at this; omega

/-! ## Free corners of geodesic words -/

/-- the point reached by one more step l after the end of a walk without letter rev l is not a vertex
    of the walk (the component along l has grown) -/
theorem corner_append {l : Nat} (hl : l < 6) {γ : List Nat} (h : NoRev l γ) (v : V3) :
    v + sumV γ + unit l ∉ vertsFrom v γ := by
  intro hm
  have := vertsFrom_dot_le hl h v _ hm
  rw [dot_add, dot_unit_self hl] at this
  omega

/-- Exchanging two consecutive letters `b a` of a walk (the corner point is `P + a`, P the vertex before
    `b`): the corner is not a vertex when the walk has no letter rev a and no letter rev b and `a`, `b`
    are on different axes. -/
theorem corner_swap {a b : Nat} (ha : a < 6) (hb : b < 6) (hab : a ≠ b) (hab' : a ≠ rev b)
    {s1 s2 : List Nat} (h1 : NoRev a (s1 ++ b :: a :: s2)) (h2 : NoRev b (s1 ++ b :: a :: s2))
    (v : V3) : v + sumV s1 + unit a ∉ vertsFrom v (s1 ++ b :: a :: s2) := by
  intro hm
  rw [vertsFrom_append] at hm
  simp only [List.mem_append] at hm
  have hs1 : NoRev a s1 := fun x hx => h1 x (by simp [hx])
  have hrest1 : NoRev b (b :: a :: s2) := fun x hx => h2 x (List.mem_append_right _ hx)
  rcases hm with hm | hm
  · -- a point of the walk of s1, before the corner: the component along a is at most that of P
    have := vertsFrom_dot_le ha hs1 v _ ((List.dropLast_sublist _).subset hm)
    rw [dot_add, dot_unit_self ha] at this
    omega
  · -- a point after P: either P itself or after the step b
    rw [mem_vertsFrom_cons] at hm
    rcases hm with hm | hm
    · have := congrArg (dot a) hm
      rw [dot_add, dot_unit_self ha] at this
      omega
    · have hrest : NoRev b (a :: s2) := fun x hx => hrest1 x (List.mem_cons_of_mem _ hx)
      have h3 := vertsFrom_dot_ge hb hrest (v + sumV s1 + unit b) _ hm
      simp only [dot_add, dot_unit_self hb, dot_unit_perp hb ha hab hab'] at h3
      omega

end L42.Face
