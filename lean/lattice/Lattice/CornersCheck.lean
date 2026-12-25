/- Lemma 6 of `10_CORRIDORS_AND_117_32.md`: the check of the potential, as a Boolean function.
The function `check a b` covers all words of 7 steps that begin with `a, b`. The 36 evaluations are in
`Corners0.lean` .. `Corners5.lean`. -/
import Lattice.Local
import Lattice.Weight
import Lattice.PotentialData

namespace Lattice.Corners

/-- the potential of the 6-letter word `a b c d e f` -/
def pot (a b c d e f : Step) : Nat :=
  (chunks.getD (6 * a.val + b.val) 0 >>> (5 * (((c.val * 6 + d.val) * 6 + e.val) * 6 + f.val))) % 32

/-- the arc from `a..f` to `b..g` satisfies the inequality of the potential -/
def arc (a b c d e f g : Step) : Bool :=
  decide ((pot a b c d e f : Int) + weight a b c d e f g ≤ (pot b c d e f g : Int))

def check (a b : Step) : Bool :=
  !(b != a.opp) || letters.all fun c => !(ok3 a b c) || letters.all fun d =>
    !(ok3 b c d && !closed4 a b c d) || letters.all fun e =>
    !(ok3 c d e && !closed4 b c d e && !box a b c d e) || letters.all fun f =>
    !(ok3 d e f && !closed4 c d e f && !box b c d e f && !closed6 a b c d e f) || letters.all fun g =>
    !(ok3 e f g && !closed4 d e f g && !box c d e f g && !closed6 b c d e f g) || arc a b c d e f g

theorem of_guard {p q : Bool} (h : (!p || q) = true) (hp : p = true) : q = true := by
  subst hp; simpa using h

theorem sub {l w : List Step} (s : List Step) (t : List Step) (h : w = s ++ l ++ t) : l <:+: w := ⟨s, t, h.symm⟩

theorem arc_of_check {a b c d e f g : Step} (h : check a b = true) (H : Allowed [a, b, c, d, e, f, g]) :
    (pot a b c d e f : Int) + weight a b c d e f g ≤ (pot b c d e f g : Int) := by
  have E := H.toEmbedded
  have h1 := of_guard h (ok2_of E (sub [] [c, d, e, f, g] rfl))
  have h2 := of_guard (List.all_eq_true.1 h1 c (mem_letters c)) (ok3_of E (sub [] [d, e, f, g] rfl))
  have h3 := of_guard (List.all_eq_true.1 h2 d (mem_letters d)) (by
    rw [ok3_of E (sub [a] [e, f, g] rfl), closed4_of E (sub [] [e, f, g] rfl)]; rfl)
  have h4 := of_guard (List.all_eq_true.1 h3 e (mem_letters e)) (by
    rw [ok3_of E (sub [a, b] [f, g] rfl), closed4_of E (sub [a] [f, g] rfl), box_of H.box (sub [] [f, g] rfl)]; rfl)
  have h5 := of_guard (List.all_eq_true.1 h4 f (mem_letters f)) (by
    rw [ok3_of E (sub [a, b, c] [g] rfl), closed4_of E (sub [a, b] [g] rfl), box_of H.box (sub [a] [g] rfl),
      closed6_of E (sub [] [g] rfl)]; rfl)
  have h6 := of_guard (List.all_eq_true.1 h5 g (mem_letters g)) (by
    rw [ok3_of E (sub [a, b, c, d] [] rfl), closed4_of E (sub [a, b, c] [] rfl),
      box_of H.box (sub [a, b] [] rfl), closed6_of E (sub [a] [] rfl)]; rfl)
  exact of_decide_eq_true h6

end Lattice.Corners
