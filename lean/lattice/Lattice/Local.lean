/- Fast Boolean forms of the local conditions, for the kernel, and the proof that every word satisfying the
conditions passes them. Only the condition that ends at the newest letter is tested. -/
import Lattice.Step

namespace Lattice

/-- all letters -/
def letters : List Step := [0, 1, 2, 3, 4, 5]

theorem mem_letters : ∀ c : Step, c ∈ letters := by decide

/-- a number for each step, such that `m` steps add up to zero exactly if the numbers add up to `m * 10101` -/
def code (c : Step) : Nat :=
  match c.val with
  | 0 => 10102 | 1 => 10100 | 2 => 10201 | 3 => 10001 | 4 => 20101 | _ => 101

/-- `c` may follow `a, b` as far as `a,-a` and `a,b,-a` are concerned -/
def ok3 (a b c : Step) : Bool := c != b.opp && c != a.opp

def closed4 (a b c d : Step) : Bool := code a + code b + code c + code d == 40404
def closed6 (a b c d e f : Step) : Bool := code a + code b + code c + code d + code e + code f == 60606
def box (a b c d e : Step) : Bool :=
  d == a.opp && e == b.opp && a.val / 2 != b.val / 2 && c.val / 2 != a.val / 2 && c.val / 2 != b.val / 2

/-- the position after the walk -/
def endPoint (p : Int × Int × Int) (w : List Step) : Int × Int × Int := w.foldl (fun q c => q + c.vec) p

theorem start_mem (p : Int × Int × Int) (w : List Step) : p ∈ positions p w := by
  cases w <;> simp [positions]

/-- a closed subword contradicts self-avoidance -/
theorem not_closed_of_selfAvoiding (s t u : List Step) (ht : t ≠ []) (h : SelfAvoiding (s ++ t ++ u)) :
    ∀ p, endPoint p t ≠ p := by
  have key : ∀ (s : List Step) (q : Int × Int × Int), (positions q (s ++ t ++ u)).Nodup →
      (positions (endPoint q s) (t ++ u)).Nodup := by
    intro s
    induction s with
    | nil => exact fun q h => h
    | cons c s ih => exact fun q h => ih (q + c.vec) (List.nodup_cons.1 h).2
  have h' := key s _ h
  intro p hp
  have shift : ∀ (w : List Step) (a b : Int × Int × Int), endPoint (a + b) w = a + endPoint b w := by
    intro w
    induction w with
    | nil => exact fun a b => rfl
    | cons c w ih => intro a b; simp only [endPoint, List.foldl_cons] at ih ⊢; rw [add_assoc_triple]; exact ih a _
  obtain ⟨c, t', rfl⟩ := List.exists_cons_of_ne_nil ht
  set q := endPoint (0, 0, 0) s with hq
  have loop : endPoint q (c :: t') = q := by
    have e1 := shift (c :: t') q (0, 0, 0)
    have e2 := shift (c :: t') p (0, 0, 0)
    simp only [triple_add_zero] at e1 e2
    have z : endPoint (0, 0, 0) (c :: t') = (0, 0, 0) := triple_cancel (e2.symm.trans (hp.trans (triple_add_zero p).symm))
    rw [e1, z, triple_add_zero]
  have mem : q ∈ positions (q + c.vec) (t' ++ u) := by
    have : ∀ (w : List Step) (r : Int × Int × Int), endPoint r w ∈ positions r (w ++ u) := by
      intro w
      induction w with
      | nil => exact fun r => start_mem r u
      | cons d w ih => exact fun r => List.mem_cons_of_mem _ (ih (r + d.vec))
    have := this t' (q + c.vec)
    rwa [show endPoint (q + c.vec) t' = q from loop] at this
  exact (List.nodup_cons.1 h').1 mem
where
  add_assoc_triple {a b c : Int × Int × Int} : a + b + c = a + (b + c) := by
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b; obtain ⟨c1, c2, c3⟩ := c
    show (_, _, _) = (_, _, _)
    simp [Int.add_assoc]
  triple_add_zero (a : Int × Int × Int) : a + (0, 0, 0) = a := by
    obtain ⟨a1, a2, a3⟩ := a
    show (_, _, _) = (_, _, _)
    simp
  triple_cancel {a b c : Int × Int × Int} (h : a + b = a + c) : b = c := by
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b; obtain ⟨c1, c2, c3⟩ := c
    have h' : (a1 + b1, a2 + b2, a3 + b3) = (a1 + c1, a2 + c2, a3 + c3) := h
    simp only [Prod.mk.injEq] at h' ⊢
    omega

/-- the codes of a word, read as three coordinates -/
theorem code_sum (w : List Step) : ∀ q : Int × Int × Int, ∃ x y z : Int, endPoint q w = q + (x, y, z) ∧
    ((w.map code).sum : Int) = 10101 * w.length + x + 100 * y + 10000 * z ∧
    -(w.length : Int) ≤ x ∧ x ≤ w.length ∧ -(w.length : Int) ≤ y ∧ y ≤ w.length ∧
    -(w.length : Int) ≤ z ∧ z ≤ w.length := by
  have key : ∀ a : Step, (code a : Int) = 10101 + a.vec.1 + 100 * a.vec.2.1 + 10000 * a.vec.2.2 ∧
      -1 ≤ a.vec.1 ∧ a.vec.1 ≤ 1 ∧ -1 ≤ a.vec.2.1 ∧ a.vec.2.1 ≤ 1 ∧ -1 ≤ a.vec.2.2 ∧ a.vec.2.2 ≤ 1 := by decide
  induction w with
  | nil =>
    intro q
    refine ⟨0, 0, 0, ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
    obtain ⟨a1, a2, a3⟩ := q
    show (_, _, _) = (_, _, _)
    simp [endPoint]
  | cons c w ih =>
    intro q
    obtain ⟨x, y, z, e, s, h1, h2, h3, h4, h5, h6⟩ := ih (q + c.vec)
    obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := key c
    refine ⟨c.vec.1 + x, c.vec.2.1 + y, c.vec.2.2 + z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show endPoint q (c :: w) = endPoint (q + c.vec) w from rfl, e]
      obtain ⟨a1, a2, a3⟩ := q
      show (_, _, _) = (_, _, _)
      simp [Int.add_assoc]
    · simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one]; omega
    all_goals simp only [List.length_cons, Int.natCast_add, Int.natCast_one]; omega

theorem closed_of_sum (w : List Step) (hw : w.length ≤ 6) (h : (w.map code).sum = w.length * 10101) :
    endPoint (0, 0, 0) w = (0, 0, 0) := by
  obtain ⟨x, y, z, e, s, h1, h2, h3, h4, h5, h6⟩ := code_sum w (0, 0, 0)
  have h' : ((w.map code).sum : Int) = w.length * 10101 := by rw [h, Int.natCast_mul]; rfl
  have x0 : x = 0 := by omega
  have y0 : y = 0 := by omega
  have z0 : z = 0 := by omega
  rw [e, x0, y0, z0]; rfl

theorem closed4_iff (a b c d : Step) (h : closed4 a b c d = true) : endPoint (0, 0, 0) [a, b, c, d] = (0, 0, 0) := by
  refine closed_of_sum _ (by simp) ?_
  simp only [closed4, beq_iff_eq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega

theorem closed6_iff (a b c d e f : Step) (h : closed6 a b c d e f = true) :
    endPoint (0, 0, 0) [a, b, c, d, e, f] = (0, 0, 0) := by
  refine closed_of_sum _ (by simp) ?_
  simp only [closed6, beq_iff_eq] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega

section
variable {w : List Step}

theorem ok3_of (h : Embedded w) {a b c : Step} (s : [a, b, c] <:+: w) : ok3 a b c = true := by
  simp only [ok3, Bool.and_eq_true, bne_iff_ne]
  refine ⟨fun e => h.back b ?_, fun e => h.uturn a b ?_⟩
  · subst e
    exact (List.IsSuffix.isInfix ⟨[a], rfl⟩ : [b, b.opp] <:+: [a, b, b.opp]).trans s
  · subst e; exact s

theorem ok2_of (h : Embedded w) {a b : Step} (s : [a, b] <:+: w) : (b != a.opp) = true := by
  simp only [bne_iff_ne]
  intro e; subst e; exact h.back a s

theorem selfAvoiding_not_closed (h : SelfAvoiding w) {t : List Step} (ht : t ≠ []) (s : t <:+: w) :
    endPoint (0, 0, 0) t ≠ (0, 0, 0) := by
  obtain ⟨p, q, e⟩ := s
  exact not_closed_of_selfAvoiding p t q ht (e ▸ h) _

theorem closed4_of (h : Embedded w) {a b c d : Step} (s : [a, b, c, d] <:+: w) : (!closed4 a b c d) = true := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  exact fun e => selfAvoiding_not_closed h.self (by simp) s (closed4_iff _ _ _ _ e)

theorem closed6_of (h : Embedded w) {a b c d e f : Step} (s : [a, b, c, d, e, f] <:+: w) :
    (!closed6 a b c d e f) = true := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  exact fun x => selfAvoiding_not_closed h.self (by simp) s (closed6_iff _ _ _ _ _ _ x)

theorem box_of (h : NoBox w) {a b c d e : Step} (s : [a, b, c, d, e] <:+: w) : (!box a b c d e) = true := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  intro x
  simp only [box, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at x
  obtain ⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩ := x
  subst x1 x2
  exact h a b c x3 x4 x5 s

end
end Lattice
