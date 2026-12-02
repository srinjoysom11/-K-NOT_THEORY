import Lean42.GenDef
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp

set_option autoImplicit false

namespace Lean42
open Filter Topology

/-! ## 0. Small-parameter facts over `ℚ`

All the statements below hold for all sufficiently small `ε`.  "Eventually" means: for all `ε` in a
neighbourhood of `0` in `ℚ`.  `exists_of_ev` turns this into an explicit bound `ε0`. -/

theorem exists_of_ev {P : ℚ → Prop} (h : ∀ᶠ ε in 𝓝 (0 : ℚ), P ε) :
    ∃ ε0 : ℚ, 0 < ε0 ∧ ∀ ε : ℚ, 0 < ε → ε < ε0 → P ε := by
  have h' : ∀ᶠ ε in 𝓝[>] (0 : ℚ), P ε := nhdsWithin_le_nhds h
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h'
  exact ⟨u, Set.mem_Ioi.1 hu, fun ε h1 h2 => hsub ⟨h1, h2⟩⟩

/-- an eventual statement for each member of a list holds eventually for all members -/
theorem ev_forall_list {ι : Type} (l : List ι) (P : ι → ℚ → Prop)
    (h : ∀ x ∈ l, ∀ᶠ ε in 𝓝 (0 : ℚ), P x ε) : ∀ᶠ ε in 𝓝 (0 : ℚ), ∀ x ∈ l, P x ε := by
  induction l with
  | nil => exact Filter.Eventually.of_forall fun _ x hx => by simp at hx
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    filter_upwards [h1, h2] with ε h1 h2 x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- a function continuous at `0` with nonzero value keeps the sign of its value at `0` -/
theorem ev_sign {f : ℚ → ℚ} (hf : ContinuousAt f 0) (h : f 0 ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℚ), (0 < f ε ↔ 0 < f 0) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hf.eventually_lt continuousAt_const h] with ε hε
    exact iff_of_false (fun h' => by linarith) (fun h' => by linarith)
  · filter_upwards [continuousAt_const.eventually_lt hf h] with ε hε
    exact iff_of_true hε h

section cont
variable (α β u v : ℚ)

theorem cont_den (e e' : Edge) :
    Continuous fun ε : ℚ => (pd (α + ε * u) (β + ε * v) e e').2.2.1 := by
  simp only [pd, prj]
  fun_prop

theorem cont_lfN (e e' : Edge) :
    Continuous fun ε : ℚ => lf (dP (α + ε * u) (β + ε * v) e') (dQ (α + ε * u) (β + ε * v) e')
      (dP (α + ε * u) (β + ε * v) e) := by
  simp only [lf, dP, dQ, prj]
  fun_prop

theorem cont_lfK (e e' : Edge) :
    Continuous fun ε : ℚ => lf (dP (α + ε * u) (β + ε * v) e) (dQ (α + ε * u) (β + ε * v) e)
      (dP (α + ε * u) (β + ε * v) e') := by
  simp only [lf, dP, dQ, prj]
  fun_prop

theorem cont_S (e e' : Edge) (h0 : (pd α β e e').2.2.1 ≠ 0) :
    ContinuousAt (fun ε : ℚ => (prms (α + ε * u) (β + ε * v) e e').1) 0 := by
  have hf : (fun ε : ℚ => (prms (α + ε * u) (β + ε * v) e e').1) = fun ε : ℚ =>
      lf (dP (α + ε * u) (β + ε * v) e') (dQ (α + ε * u) (β + ε * v) e') (dP (α + ε * u) (β + ε * v) e) /
        (pd (α + ε * u) (β + ε * v) e e').2.2.1 := by
    funext ε; rw [prms_fst_eq]
  rw [hf]
  apply ContinuousAt.div (cont_lfN α β u v e e').continuousAt (cont_den α β u v e e').continuousAt
  simpa using h0

theorem cont_T (e e' : Edge) (h0 : (pd α β e e').2.2.1 ≠ 0) :
    ContinuousAt (fun ε : ℚ => (prms (α + ε * u) (β + ε * v) e e').2) 0 := by
  have hf : (fun ε : ℚ => (prms (α + ε * u) (β + ε * v) e e').2) = fun ε : ℚ =>
      -lf (dP (α + ε * u) (β + ε * v) e) (dQ (α + ε * u) (β + ε * v) e) (dP (α + ε * u) (β + ε * v) e') /
        (pd (α + ε * u) (β + ε * v) e e').2.2.1 := by
    funext ε; rw [prms_snd_eq]
  rw [hf]
  apply ContinuousAt.div (cont_lfK α β u v e e').neg.continuousAt (cont_den α β u v e e').continuousAt
  simpa using h0

end cont

end Lean42
