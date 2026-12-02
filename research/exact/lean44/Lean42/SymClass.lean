/-
  Lean42.SymClass -- every lattice symmetry on direction codes is one of the 48 tables `symF s`.

  Directions are 0..5 (e w n s u d), `rev d` is the opposite direction (`Lean42.Spec.rev`).
  `Lean42.Spec.IsSym f` says that f permutes {0..5} and commutes with `rev`.

  Proof outline.
  * The three pairs {0,1}, {2,3}, {4,5} are the `rev`-pairs.  Because f commutes with `rev`,
    f 1 = rev (f 0), f 3 = rev (f 2), f 5 = rev (f 4).  So f is determined by x = f 0, y = f 2, z = f 4.
  * Injectivity makes the six values f 0, ..., f 5 pairwise distinct, i.e. the list
    [x, rev x, y, rev y, z, rev z] has no repeats.
  * The finite statement `key_decide` checks, for all 6^3 triples (x, y, z) with that property, that
    some table entry s < 48 has exactly these six values.  It is decided by the kernel.
  * The converse `symF_isSym` checks by the kernel that each of the 48 tables is an IsSym map.
-/
import Lean42.Spec
import Lean42.CertsCore

set_option autoImplicit false

namespace Lean42.SymClass
open Lean42.Spec

/-- Six pairwise distinct naturals give a list without repeats. -/
theorem nodup6 (a b c d e g : Nat)
  (h01 : a ≠ b)
  (h02 : a ≠ c)
  (h03 : a ≠ d)
  (h04 : a ≠ e)
  (h05 : a ≠ g)
  (h12 : b ≠ c)
  (h13 : b ≠ d)
  (h14 : b ≠ e)
  (h15 : b ≠ g)
  (h23 : c ≠ d)
  (h24 : c ≠ e)
  (h25 : c ≠ g)
  (h34 : d ≠ e)
  (h35 : d ≠ g)
  (h45 : e ≠ g) :
    [a, b, c, d, e, g].Nodup := by
  simp [List.nodup_cons, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]


/-- Finite check.  For every triple x, y, z < 6 whose six values x, rev x, y, rev y, z, rev z are
    pairwise distinct, some table entry s < 48 has these six values in positions 0..5. -/
theorem key_decide :
    ∀ x, x < 6 → ∀ y, y < 6 → ∀ z, z < 6 →
      [x, rev x, y, rev y, z, rev z].Nodup →
      ∃ s, s < 48 ∧
        [Lean42.Certs.symF s 0, Lean42.Certs.symF s 1, Lean42.Certs.symF s 2,
          Lean42.Certs.symF s 3, Lean42.Certs.symF s 4, Lean42.Certs.symF s 5] =
        [x, rev x, y, rev y, z, rev z] := by
  decide +kernel

/-- Converse check.  Each of the 48 tables is an IsSym map: its values lie in {0..5}, it is injective
    on {0..5}, and it commutes with `rev`. -/
theorem symF_table_ok :
    ∀ s, s < 48 →
      (∀ d, d < 6 → Lean42.Certs.symF s d < 6) ∧
      (∀ a, a < 6 → ∀ b, b < 6 → Lean42.Certs.symF s a = Lean42.Certs.symF s b → a = b) ∧
      (∀ d, d < 6 → Lean42.Certs.symF s (rev d) = rev (Lean42.Certs.symF s d)) := by
  decide +kernel

theorem symF_isSym (s : Nat) (hs : s < 48) : Lean42.Spec.IsSym (Lean42.Certs.symF s) := by
  obtain ⟨h1, h2, h3⟩ := symF_table_ok s hs
  exact ⟨fun d hd => h1 d hd, fun a b ha hb h => h2 a ha b hb h, fun d hd => h3 d hd⟩

end Lean42.SymClass

namespace Lean42
open Lean42.Spec

/-- Every lattice symmetry on direction codes is one of the 48 tables. -/
theorem isSym_table (f : Nat → Nat) (hf : Lean42.Spec.IsSym f) :
    ∃ s, s < 48 ∧ ∀ d, d < 6 → f d = Lean42.Certs.symF s d := by
  unfold Lean42.Spec.IsSym at hf
  obtain ⟨hlt, hinj, hrev⟩ := hf
  -- f commutes with rev on the pairs {0,1}, {2,3}, {4,5}
  have e1 : f 1 = rev (f 0) := by
    have h := hrev 0 (by decide)
    rwa [show rev 0 = 1 from rfl] at h
  have e3 : f 3 = rev (f 2) := by
    have h := hrev 2 (by decide)
    rwa [show rev 2 = 3 from rfl] at h
  have e5 : f 5 = rev (f 4) := by
    have h := hrev 4 (by decide)
    rwa [show rev 4 = 5 from rfl] at h
  -- injectivity: the six values f 0, ..., f 5 are pairwise distinct
  have ne : ∀ a b, a < 6 → b < 6 → a ≠ b → f a ≠ f b :=
    fun a b ha hb hab h => hab (hinj a b ha hb h)
  have hnd : [f 0, f 1, f 2, f 3, f 4, f 5].Nodup :=
    SymClass.nodup6 _ _ _ _ _ _ (ne 0 1 (by decide) (by decide) (by decide)) (ne 0 2 (by decide) (by decide) (by decide)) (ne 0 3 (by decide) (by decide) (by decide)) (ne 0 4 (by decide) (by decide) (by decide)) (ne 0 5 (by decide) (by decide) (by decide)) (ne 1 2 (by decide) (by decide) (by decide)) (ne 1 3 (by decide) (by decide) (by decide)) (ne 1 4 (by decide) (by decide) (by decide)) (ne 1 5 (by decide) (by decide) (by decide)) (ne 2 3 (by decide) (by decide) (by decide)) (ne 2 4 (by decide) (by decide) (by decide)) (ne 2 5 (by decide) (by decide) (by decide)) (ne 3 4 (by decide) (by decide) (by decide)) (ne 3 5 (by decide) (by decide) (by decide)) (ne 4 5 (by decide) (by decide) (by decide))
  rw [e1, e3, e5] at hnd
  obtain ⟨s, hs, hl⟩ :=
    SymClass.key_decide (f 0) (hlt 0 (by decide)) (f 2) (hlt 2 (by decide))
      (f 4) (hlt 4 (by decide)) hnd
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hl
  refine ⟨s, hs, ?_⟩
  intro d hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
    omega
  · exact h0.symm
  · rw [e1, h1]
  · exact h2.symm
  · rw [e3, h3]
  · exact h4.symm
  · rw [e5, h5]

end Lean42
