/- **Lemma 5'**: every chain of the model that has the wrong order in every cell pays at least 30/120, it costs
at most 1/4, and so its mean cost is at most its payments. -/
import Lattice.Chain
import Lattice.ChainAll

namespace Lattice
open Search MeasureTheory Set

/-! ### Soundness of the search -/

theorem mem_hsteps : ∀ h : Step, h.val < 4 → h ∈ hsteps := by decide
theorem mem_moves : ∀ m : Fin 5, m ∈ moves := by decide

/-- columns disjoint and the wrong order: at most one of the two strands makes a step, and it is one edge -/
theorem exists_move {σ n ks kt : ℤ} {ps pt : Step} {c : Cell} {G : ℕ} (hG : kt - ks = G)
    (col : max ks (ks + c.ds) < min kt (kt + c.dt))
    (w : WrongInt σ n (2 * ks + c.ds) (2 * kt + c.dt) (qdir ps c.hs) (qdir pt c.ht)) :
    ∃ m : Fin 5, c.ds = mds m ∧ c.dt = mdt m ∧ disj m G = true ∧ G ≤ 2 := by
  unfold WrongInt at w
  have le : 2 * (kt - ks) + c.dt - c.ds ≤ 3 := by omega
  have c1 : ks < kt ∧ ks < kt + c.dt ∧ ks + c.ds < kt ∧ ks + c.ds < kt + c.dt := by
    simp only [max_lt_iff, lt_min_iff] at col; omega
  have sum : (c.ds = 0 ∨ c.dt = 0) ∧ (-1 ≤ c.ds ∧ c.ds ≤ 1) ∧ (-1 ≤ c.dt ∧ c.dt ≤ 1) := by omega
  obtain ⟨z, ⟨s1, s2⟩, ⟨t1, t2⟩⟩ := sum
  have ds3 : c.ds = -1 ∨ c.ds = 0 ∨ c.ds = 1 := by omega
  have dt3 : c.dt = -1 ∨ c.dt = 0 ∨ c.dt = 1 := by omega
  have G2 : G ≤ 2 := by omega
  rcases ds3 with a | a | a <;> rcases dt3 with b | b | b
  all_goals first
    | (exfalso; omega)
    | skip
  · exact ⟨2, a, b, decide_eq_true (show 0 < G by omega), G2⟩
  · exact ⟨4, a, b, decide_eq_true (show 1 < G by omega), G2⟩
  · exact ⟨0, a, b, decide_eq_true (show 0 < G by omega), G2⟩
  · exact ⟨3, a, b, decide_eq_true (show 0 < G by omega), G2⟩
  · exact ⟨1, a, b, decide_eq_true (show 1 < G by omega), G2⟩

/-- the Boolean `wrong` of the search is `WrongInt` -/
theorem wrong_of {σ : Bool} {n ks kt : ℤ} {r G : ℕ} {m : Fin 5} {qs qt : ℕ} (hq : qs < 8) (hq' : qt < 8)
    (hr : (r:ℤ) = (2 * ks + n) % 4) (hG : kt - ks = G) (hd : disj m G = true)
    (w : WrongInt (if σ then 1 else -1) n (2 * ks + mds m) (2 * kt + mdt m) qs qt) :
    wrong σ r G m qs qt = true := by
  have r4 : r < 4 := by omega
  unfold wrong
  simp only [decide_eq_true_eq]
  unfold WrongInt at w
  fin_cases m <;> cases σ <;>
    simp only [mds, mdt, mid, diff, disj, decide_eq_true_eq, Bool.false_eq_true, if_false, if_true] at w hd ⊢ <;> omega

theorem next_phase {n ks : ℤ} {r : ℕ} {m : Fin 5} (hr : (r:ℤ) = (2 * ks + n) % 4) :
    (nextR m r : ℤ) = (2 * (ks + mds m) + n) % 4 := by
  fin_cases m <;> simp only [nextR, mds] <;> omega

theorem next_gap {ks kt : ℤ} {G : ℕ} {m : Fin 5} (hG : kt - ks = G) (hd : disj m G = true) :
    (kt + mdt m) - (ks + mds m) = (nextG m G : ℤ) := by
  fin_cases m <;> simp only [nextG, mds, mdt, disj, decide_eq_true_eq] at hd ⊢ <;> omega

theorem vert_vS (m : Fin 5) : vert (mds m) = (vS m).toList := by fin_cases m <;> rfl
theorem vert_vT (m : Fin 5) : vert (mdt m) = (vT m).toList := by fin_cases m <;> rfl
theorem lastV_vS (p : Step) (m : Fin 5) : lastV p (mds m) = (vS m).getD p := by fin_cases m <;> rfl
theorem lastV_vT (p : Step) (m : Fin 5) : lastV p (mdt m) = (vT m).getD p := by fin_cases m <;> rfl

/-- the two words of the polygon around a cell: no backtrack, no `a,b,-a` -/
def GoodWord (w : List Step) : Prop := NoBacktrack w ∧ NoUTurn w

theorem GoodWord.infix {a b : List Step} (h : GoodWord b) (s : a <:+: b) : GoodWord a :=
  ⟨fun x c => h.1 x (c.trans s), fun x y c => h.2 x y (c.trans s)⟩

/-- what the word conditions say about one cell, followed by the word `tl` -/
theorem stepOk_of {u p h : Step} {v : Option Step} {tl : List Step} (g : GoodWord (u :: p :: (v.toList ++ h :: tl))) :
    stepOk u p v h = true := by
  cases v with
  | none =>
    simp only [stepOk, Bool.and_eq_true, bne_iff_ne]
    have pre : [u, p, h] <+: u :: p :: (Option.toList none ++ h :: tl) := ⟨tl, rfl⟩
    refine ⟨fun e => g.1 p ?_, fun e => g.2 u p ?_⟩
    · subst e; exact (show [p, p.opp] <:+: [u, p, p.opp] from ⟨[u], [], rfl⟩).trans pre.isInfix
    · subst e; exact pre.isInfix
  | some v =>
    simp only [stepOk, Bool.and_eq_true, bne_iff_ne]
    have pre : [u, p, v, h] <+: u :: p :: ((some v).toList ++ h :: tl) := ⟨tl, rfl⟩
    refine ⟨fun e => g.2 u p ?_, fun e => g.2 p v ?_⟩
    · subst e; exact (show [u, p, u.opp] <:+: [u, p, u.opp, h] from ⟨[], [h], rfl⟩).trans pre.isInfix
    · subst e; exact (show [p, v, p.opp] <:+: [u, p, v, p.opp] from ⟨[u], [], rfl⟩).trans pre.isInfix

theorem tail_good {u p h : Step} {v : Option Step} {tl : List Step} (g : GoodWord (u :: p :: (v.toList ++ h :: tl))) :
    GoodWord (v.getD p :: h :: tl) := by
  refine g.infix (List.IsSuffix.isInfix ?_)
  cases v with
  | none => exact ⟨[u], rfl⟩
  | some v => exact ⟨[u, p], rfl⟩

theorem okPad_of {u p h y : Step} {v : Option Step} {tl : List Step}
    (g : GoodWord (u :: p :: (v.toList ++ h :: y :: tl))) : okPad ⟨u, p, v, h⟩ y = true := by
  have s := stepOk_of (u := v.getD p) (p := h) (v := none) (h := y) (tl := tl) (tail_good g)
  exact s

theorem least_le (f : Step → ℕ) (w : Win) (y : Step) (h : okPad w y = true) : least f w ≤ f y := by
  have : ∀ l : List Step, y ∈ l → l.foldr (fun z m => if okPad w z then min (f z) m else m) 1000 ≤ f y := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      intro hy
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [if_pos h]; exact min_le_left _ _
      · split
        · exact (min_le_right _ _).trans (ih hy)
        · exact ih hy
  exact this _ (mem_letters y)

theorem final_le {acc : ℕ} {a b : Win} {y z : Step} (h : final acc a b = true) (hy : okPad a y = true)
    (hz : okPad b z = true) : 30 ≤ acc + closeS a y + closeT b z := by
  have := of_decide_eq_true h
  have := least_le (closeS a) a y hy
  have := least_le (closeT b) b z hz
  omega

/-- the payment of one cell is what the search computes -/
theorem closeS_eq (u p h y : Step) (m : Fin 5) :
    Cells.payAbove (u :: p :: (vert (mds m) ++ [h, y])) = closeS ⟨u, p, vS m, h⟩ y := by
  rw [vert_vS]
  unfold closeS
  cases vS m with
  | none => exact (Cells.fast4_eq _ _ _ _).symm
  | some v => exact (Cells.fast5_eq _ _ _ _ _).symm

theorem closeT_eq (u p h y : Step) (m : Fin 5) :
    Cells.payBelow (u :: p :: (vert (mdt m) ++ [h, y])) = closeT ⟨u, p, vT m, h⟩ y := by
  rw [vert_vT]
  unfold closeT
  cases vT m with
  | none => exact (Cells.fast4_eq _ _ _ _).symm
  | some v => exact (Cells.fast5_eq _ _ _ _ _).symm

theorem qdir_lt : ∀ p h : Step, p.val < 4 → h.val < 4 → qdir p h < 8 := by decide

/-- what is known about the rest of a chain -/
structure Good (σ : Bool) (n ks kt : ℤ) (us ps ut pt : Step) (cells : List Cell) (ys yt : Step) : Prop where
  shape : Shape cells
  columns : Columns ks kt cells
  horS : ps.val < 4 ∧ ∀ c ∈ cells, c.hs.val < 4
  horT : pt.val < 4 ∧ ∀ c ∈ cells, c.ht.val < 4
  wrong : WrongAllInt (if σ then 1 else -1) n ks kt ps pt cells
  wordS : GoodWord (us :: ps :: (cells.flatMap Cell.sw ++ [ys]))
  wordT : GoodWord (ut :: pt :: (cells.flatMap Cell.tw ++ [yt]))

/-- the payments of the cell before `cells` -/
def pending (pend : Option (Win × Win)) (cells : List Cell) (ys yt : Step) : ℕ :=
  settle pend ((cells.flatMap Cell.sw).headD ys) ((cells.flatMap Cell.tw).headD yt)

theorem head_sw (c : Cell) (rest : List Cell) (m : Fin 5) (h : c.ds = mds m) (y : Step) :
    ((c :: rest).flatMap Cell.sw).headD y = (vS m).getD c.hs := by
  simp only [List.flatMap_cons, Cell.sw, h, vert_vS]; cases vS m <;> rfl
theorem head_tw (c : Cell) (rest : List Cell) (m : Fin 5) (h : c.dt = mdt m) (y : Step) :
    ((c :: rest).flatMap Cell.tw).headD y = (vT m).getD c.ht := by
  simp only [List.flatMap_cons, Cell.tw, h, vert_vT]; cases vT m <;> rfl

/-- one step of the search is sound if its continuation is -/
theorem sound_step (next : Nat → Nat → Step → Step → Step → Step → Option (Win × Win) → Nat → Bool)
    (σ : Bool) (n : ℤ) (ys yt : Step)
    (hnext : ∀ (ks kt : ℤ) (r G : ℕ) (us ps ut pt : Step) (a b : Win) (acc : ℕ) (cells : List Cell),
      next r G us ps ut pt (some (a, b)) acc = true → (r:ℤ) = (2 * ks + n) % 4 → kt - ks = G →
      Good σ n ks kt us ps ut pt cells ys yt →
      (∀ y, (cells.flatMap Cell.sw).headD ys = y → okPad a y = true) →
      (∀ y, (cells.flatMap Cell.tw).headD yt = y → okPad b y = true) →
      30 ≤ acc + pending (some (a, b)) cells ys yt + payments us ps ut pt cells ys yt)
    (ks kt : ℤ) (r G : ℕ) (us ps ut pt : Step) (pend : Option (Win × Win)) (acc : ℕ) (cells : List Cell)
    (h : step next σ r G us ps ut pt pend acc = true) (hr : (r:ℤ) = (2 * ks + n) % 4) (hG : kt - ks = G)
    (g : Good σ n ks kt us ps ut pt cells ys yt) (long : pend = none → 2 ≤ cells.length) :
    30 ≤ acc + pending pend cells ys yt + payments us ps ut pt cells ys yt := by
  match cells, g, long with
  | [], g, _ => exact g.shape.elim
  | c :: rest, g, long =>
    have hs4 := g.horS.2 c (List.mem_cons_self ..)
    have ht4 := g.horT.2 c (List.mem_cons_self ..)
    obtain ⟨m, ed, et, hd, _⟩ := exists_move hG g.columns.1 g.wrong.1
    have wr : wrong σ r G m (q ps c.hs) (q pt c.ht) = true := by
      refine wrong_of (qdir_lt _ _ g.horS.1 hs4) (qdir_lt _ _ g.horT.1 ht4) hr hG hd ?_
      rw [← ed, ← et]; exact g.wrong.1
    -- the words
    have wS : GoodWord (us :: ps :: ((vS m).toList ++ c.hs :: (rest.flatMap Cell.sw ++ [ys]))) := by
      have := g.wordS
      simp only [List.flatMap_cons, Cell.sw, ed, vert_vS, List.append_assoc, List.singleton_append] at this
      exact this
    have wT : GoodWord (ut :: pt :: ((vT m).toList ++ c.ht :: (rest.flatMap Cell.tw ++ [yt]))) := by
      have := g.wordT
      simp only [List.flatMap_cons, Cell.tw, et, vert_vT, List.append_assoc, List.singleton_append] at this
      exact this
    have h1 := List.all_eq_true.1 h m (mem_moves m)
    rw [hd] at h1
    simp only [Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.1 h1 c.hs (mem_hsteps _ hs4)
    rw [stepOk_of wS] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    have h3 := List.all_eq_true.1 h2 c.ht (mem_hsteps _ ht4)
    rw [stepOk_of wT, wr] at h3
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at h3
    -- the payments of the previous cell and of this one
    have hp : pending pend (c :: rest) ys yt = settle pend ((vS m).getD c.hs) ((vT m).getD c.ht) := by
      unfold pending; rw [head_sw c rest m ed, head_tw c rest m et]
    have hpay : payments us ps ut pt (c :: rest) ys yt
        = pending (some (⟨us, ps, vS m, c.hs⟩, ⟨ut, pt, vT m, c.ht⟩)) rest ys yt
          + payments ((vS m).getD ps) c.hs ((vT m).getD pt) c.ht rest ys yt := by
      simp only [payments, pending, settle]
      rw [ed, et, closeS_eq, closeT_eq, lastV_vS, lastV_vT]
    have padS : ∀ y, (rest.flatMap Cell.sw).headD ys = y → okPad ⟨us, ps, vS m, c.hs⟩ y = true := by
      intro y e
      have : ∃ tl, rest.flatMap Cell.sw ++ [ys] = y :: tl := by
        cases hl : rest.flatMap Cell.sw with
        | nil => rw [hl] at e; exact ⟨[], by simp [← e]⟩
        | cons a l => rw [hl] at e; exact ⟨l ++ [ys], by simp [← e]⟩
      obtain ⟨tl, e'⟩ := this
      rw [e'] at wS
      exact okPad_of wS
    have padT : ∀ y, (rest.flatMap Cell.tw).headD yt = y → okPad ⟨ut, pt, vT m, c.ht⟩ y = true := by
      intro y e
      have : ∃ tl, rest.flatMap Cell.tw ++ [yt] = y :: tl := by
        cases hl : rest.flatMap Cell.tw with
        | nil => rw [hl] at e; exact ⟨[], by simp [← e]⟩
        | cons a l => rw [hl] at e; exact ⟨l ++ [yt], by simp [← e]⟩
      obtain ⟨tl, e'⟩ := this
      rw [e'] at wT
      exact okPad_of wT
    rw [hp, hpay]
    by_cases hne : c.hs = c.ht
    · -- the strands stay together
      have nb : (c.hs != c.ht) = false := by simp [hne]
      rw [nb] at h3
      simp only [Bool.false_eq_true, if_false] at h3
      match rest, g, padS, padT with
      | [], g, _, _ => exact absurd hne g.shape
      | c' :: rest', g, padS, padT =>
        have g' : Good σ n (ks + c.ds) (kt + c.dt) ((vS m).getD ps) c.hs ((vT m).getD pt) c.ht (c' :: rest') ys yt :=
          { shape := g.shape.2
            columns := g.columns.2
            horS := ⟨hs4, fun x hx => g.horS.2 x (List.mem_cons_of_mem _ hx)⟩
            horT := ⟨ht4, fun x hx => g.horT.2 x (List.mem_cons_of_mem _ hx)⟩
            wrong := g.wrong.2
            wordS := tail_good wS
            wordT := tail_good wT }
        have := hnext _ _ _ _ _ _ _ _ _ _ _ _ h3 (ed ▸ next_phase hr) (ed ▸ et ▸ next_gap hG hd) g' padS padT
        omega
    · -- the strands separate
      have nb : (c.hs != c.ht) = true := by simp [hne]
      rw [nb] at h3
      simp only [if_true] at h3
      match rest, g, long, padS, padT with
      | c' :: rest', g, _, _, _ => exact absurd g.shape.1 hne
      | [], g, long, padS, padT =>
        cases pend with
        | none => exact absurd (long rfl) (by simp)
        | some x =>
          simp only [Option.isNone_some, Bool.false_or] at h3
          have := final_le h3 (padS _ rfl) (padT _ rfl)
          simp only [pending, settle, payments, List.flatMap_nil, List.headD_nil] at this ⊢
          omega

theorem sound (σ : Bool) (n : ℤ) (ys yt : Step) (fuel : ℕ) :
    ∀ (ks kt : ℤ) (r G : ℕ) (us ps ut pt : Step) (pend : Option (Win × Win)) (acc : ℕ) (cells : List Cell),
      search σ fuel r G us ps ut pt pend acc = true → (r:ℤ) = (2 * ks + n) % 4 → kt - ks = G →
      Good σ n ks kt us ps ut pt cells ys yt → (pend = none → 2 ≤ cells.length) →
      30 ≤ acc + pending pend cells ys yt + payments us ps ut pt cells ys yt := by
  induction fuel with
  | zero =>
    intro ks kt r G us ps ut pt pend acc cells h hr hG g long
    refine sound_step _ σ n ys yt ?_ ks kt r G us ps ut pt pend acc cells h hr hG g long
    intro ks kt r G us ps ut pt a b acc cells h _ _ _ padS padT
    have := final_le h (padS _ rfl) (padT _ rfl)
    simp only [pending, settle]; omega
  | succ fuel ih =>
    intro ks kt r G us ps ut pt pend acc cells h hr hG g long
    refine sound_step _ σ n ys yt ?_ ks kt r G us ps ut pt pend acc cells h hr hG g long
    intro ks kt r G us ps ut pt a b acc cells h hr hG g _ _
    exact ih ks kt r G us ps ut pt _ acc cells h hr hG g (fun e => by cases e)

/-! ### The chain theorems -/

theorem first_gap {σ n : ℤ} {X : Chain} (v : X.Valid) (w : WrongAllInt σ n X.ks X.kt X.ps X.pt X.cells) :
    ∃ G : ℕ, X.kt - X.ks = G ∧ (G = 1 ∨ G = 2) := by
  have col := v.columns
  have l := v.long
  cases h : X.cells with
  | nil => rw [h] at l; simp at l
  | cons c rest =>
    rw [h] at col w
    have c1 := col.1
    have w1 := w.1
    unfold WrongInt at w1
    refine ⟨(X.kt - X.ks).toNat, by omega, by omega⟩

/-- **Lemma 5' (b), with `n = ⌈4c⌉`.** A chain that is wrong in every cell pays at least 30/120. -/
theorem thirty_le_payments_int (X : Chain) (v : X.Valid) (σ : Bool) (n : ℤ)
    (w : WrongAllInt (if σ then 1 else -1) n X.ks X.kt X.ps X.pt X.cells) : 30 ≤ X.payments := by
  obtain ⟨G, hG, G12⟩ := first_gap v w
  set r : ℕ := ((2 * X.ks + n) % 4).toNat with hr
  have r4 : r < 4 := by omega
  have rz : (r:ℤ) = (2 * X.ks + n) % 4 := by omega
  have c3 := check_all σ r G X.ps X.pt r4 G12 v.horS.1 v.horT.1 v.diverge
  unfold check at c3
  -- the edges before the first sides
  have gS : GoodWord X.wordS := ⟨v.backS, v.uturnS⟩
  have gT : GoodWord X.wordT := ⟨v.backT, v.uturnT⟩
  have pad : ∀ (x p y : Step) (tl : List Step), GoodWord (x :: p :: y :: tl) → (x == p.opp) = false := by
    intro x p y tl g
    refine beq_eq_false_iff_ne.2 fun e => g.1 x ?_
    have : p = x.opp := by rw [e, Step.opp_opp]
    exact this ▸ (show [x, p] <+: x :: p :: y :: tl from ⟨y :: tl, rfl⟩).isInfix
  have ne' : ∀ (l : List Step) (y : Step), ∃ z tl, l ++ [y] = z :: tl := by
    intro l y; cases l <;> simp
  have pS : (X.xs == X.ps.opp) = false := by
    obtain ⟨z, tl, e⟩ := ne' (X.cells.flatMap Cell.sw) X.ys
    exact pad _ _ z tl (e ▸ gS)
  have pT : (X.xt == X.pt.opp) = false := by
    obtain ⟨z, tl, e⟩ := ne' (X.cells.flatMap Cell.tw) X.yt
    exact pad _ _ z tl (e ▸ gT)
  have c4 := List.all_eq_true.1 c3 X.xs (mem_letters _)
  rw [pS, Bool.false_or] at c4
  have c5 := List.all_eq_true.1 c4 X.xt (mem_letters _)
  rw [pT, Bool.false_or] at c5
  have g : Good σ n X.ks X.kt X.xs X.ps X.xt X.pt X.cells X.ys X.yt :=
    ⟨v.shape, v.columns, v.horS, v.horT, w, gS, gT⟩
  have := sound σ n X.ys X.yt 5 X.ks X.kt r G X.xs X.ps X.xt X.pt none 0 X.cells c5 rz hG g (fun _ => v.long)
  simpa [pending, settle, Chain.payments] using this

/-- the real `c` with `n = ⌈4c⌉` -/
theorem ceil_four (c : ℝ) : ((⌈4 * c⌉ : ℤ) : ℝ) - 1 < 4 * c ∧ 4 * c ≤ (⌈4 * c⌉ : ℤ) :=
  ⟨by linarith [Int.ceil_lt_add_one (4 * c)], Int.le_ceil _⟩

/-- the two structures: `σ = true` is `ξ_R`, `σ = false` is `ξ_L` -/
def sgnR (σ : Bool) : ℝ := ((if σ then 1 else -1 : ℤ) : ℝ)

theorem sgnR_true : sgnR true = 1 := by simp [sgnR]
theorem sgnR_false : sgnR false = -1 := by simp [sgnR]

/-- **Lemma 5' (b).** If for some `c` and one structure the order is wrong in every cell, the payments of the
chain are at least 30/120 = 1/4. -/
theorem thirty_le_payments (X : Chain) (v : X.Valid) (σ : Bool) (c : ℝ)
    (w : WrongAll (sgnR σ) c X.ks X.kt X.ps X.pt X.cells) : 30 ≤ X.payments :=
  thirty_le_payments_int X v σ ⌈4 * c⌉
    ((wrongAll_iff _ c _ (ceil_four c).1 (ceil_four c).2 _ _ _ _ _).1 w)

/-! ### The cost is at most 1/4 -/

/-- the first cell alone: there is at most one structure and one phase in which it is wrong -/
theorem first_cell : ∀ G : Fin 3, ∀ ps ∈ hsteps, ∀ pt ∈ hsteps, ∀ h ∈ hsteps, ∀ m : Fin 5, ps ≠ pt → h ≠ ps.opp →
    h ≠ pt.opp → disj m G.val = true → ∀ σ σ' : Bool, ∀ r r' : Fin 4,
    wrong σ r.val G.val m (q ps h) (q pt h) = true → wrong σ' r'.val G.val m (q ps h) (q pt h) = true →
    σ = σ' ∧ r = r' := by decide +kernel

theorem unique_wrong (X : Chain) (v : X.Valid) (σ σ' : Bool) (n n' : ℤ)
    (w : WrongAllInt (if σ then 1 else -1) n X.ks X.kt X.ps X.pt X.cells)
    (w' : WrongAllInt (if σ' then 1 else -1) n' X.ks X.kt X.ps X.pt X.cells) : σ = σ' ∧ n % 4 = n' % 4 := by
  obtain ⟨G, hG, G12⟩ := first_gap v w
  have l := v.long
  have col := v.columns
  have shp := v.shape
  have hs := v.horS
  have ht := v.horT
  have bS := v.backS
  have bT := v.backT
  unfold Chain.wordS at bS
  unfold Chain.wordT at bT
  match h : X.cells, l with
  | c :: c' :: rest, _ =>
    rw [h] at col shp w w' hs ht bS bT
    have e : c.hs = c.ht := shp.1
    have h4 := hs.2 c (List.mem_cons_self ..)
    have t4 := ht.2 c (List.mem_cons_self ..)
    obtain ⟨m, ed, et, hd, _⟩ := exists_move hG col.1 w.1
    set r : ℕ := ((2 * X.ks + n) % 4).toNat with hr
    set r' : ℕ := ((2 * X.ks + n') % 4).toNat with hr'
    have r4 : r < 4 := by omega
    have r4' : r' < 4 := by omega
    have a := wrong_of (σ := σ) (r := r) (G := G) (m := m) (n := n) (ks := X.ks) (kt := X.kt)
      (qdir_lt _ _ hs.1 h4) (qdir_lt _ _ ht.1 t4) (by omega) hG hd (by rw [← ed, ← et]; exact w.1)
    have b := wrong_of (σ := σ') (r := r') (G := G) (m := m) (n := n') (ks := X.ks) (kt := X.kt)
      (qdir_lt _ _ hs.1 h4) (qdir_lt _ _ ht.1 t4) (by omega) hG hd (by rw [← ed, ← et]; exact w'.1)
    have noback : ∀ (x p y : Step) (v : List Step) (tl : List Step),
        NoBacktrack (x :: p :: (v ++ [y] ++ tl)) → (v = [] ∨ ∃ z : Step, v = [z] ∧ z.val ≥ 4) → p.val < 4 → y.val < 4 →
        v = [] → y ≠ p.opp := by
      intro x p y v tl nb _ _ _ hv e
      subst hv e
      exact nb p (show [p, p.opp] <:+: x :: p :: ([] ++ [p.opp] ++ tl) from ⟨[x], tl, rfl⟩)
    -- a reversal is impossible: with a vertical edge it would be `a,b,-a`
    have rev : ∀ (x p y : Step) (d : ℤ) (tl : List Step), (d = 0 ∨ d = 1 ∨ d = -1) →
        NoBacktrack (x :: p :: (vert d ++ [y] ++ tl)) → NoUTurn (x :: p :: (vert d ++ [y] ++ tl)) → y ≠ p.opp := by
      intro x p y d tl hd' nb nu e
      subst e
      rcases hd' with rfl | rfl | rfl
      · exact nb p (show [p, p.opp] <:+: x :: p :: (vert 0 ++ [p.opp] ++ tl) from ⟨[x], tl, rfl⟩)
      · exact nu p 4 (show [p, 4, p.opp] <:+: x :: p :: (vert 1 ++ [p.opp] ++ tl) from ⟨[x], tl, rfl⟩)
      · exact nu p 5 (show [p, 5, p.opp] <:+: x :: p :: (vert (-1) ++ [p.opp] ++ tl) from ⟨[x], tl, rfl⟩)
    have d3 : ∀ m : Fin 5, (mds m = 0 ∨ mds m = 1 ∨ mds m = -1) ∧ (mdt m = 0 ∨ mdt m = 1 ∨ mdt m = -1) := by decide
    have uS := v.uturnS
    have uT := v.uturnT
    unfold Chain.wordS at uS
    unfold Chain.wordT at uT
    rw [h] at uS uT
    have nS : c.hs ≠ X.ps.opp := by
      refine rev X.xs X.ps c.hs c.ds ((c' :: rest).flatMap Cell.sw ++ [X.ys]) (ed ▸ (d3 m).1) ?_ ?_
      · simpa only [List.flatMap_cons, Cell.sw, List.append_assoc] using bS
      · simpa only [List.flatMap_cons, Cell.sw, List.append_assoc] using uS
    have nT : c.ht ≠ X.pt.opp := by
      refine rev X.xt X.pt c.ht c.dt ((c' :: rest).flatMap Cell.tw ++ [X.yt]) (et ▸ (d3 m).2) ?_ ?_
      · simpa only [List.flatMap_cons, Cell.tw, List.append_assoc] using bT
      · simpa only [List.flatMap_cons, Cell.tw, List.append_assoc] using uT
    have := first_cell ⟨G, by omega⟩ X.ps (mem_hsteps _ hs.1) X.pt (mem_hsteps _ ht.1) c.hs (mem_hsteps _ h4) m
      v.diverge nS (e ▸ nT) hd σ σ' ⟨r, r4⟩ ⟨r', r4'⟩ (by rw [← e] at a; exact a) (by rw [← e] at b; exact b)
    refine ⟨this.1, ?_⟩
    have rr : r = r' := congrArg Fin.val this.2
    omega

/-- the set of `c` in `(0,1]` for which the chain is wrong in every cell of the structure `σ` -/
def Chain.badSet (X : Chain) (σ : Bool) : Set ℝ := {c ∈ Ioc 0 1 | WrongAll (sgnR σ) c X.ks X.kt X.ps X.pt X.cells}

/-- the mean cost of the chain: the chance over `c` that a crossing is needed, both structures together.
This is an upper bound for the cost of the text, since `Wrong` also counts equal heights. -/
noncomputable def Chain.cost (X : Chain) : ℝ := (volume (X.badSet true)).toReal + (volume (X.badSet false)).toReal

open Classical in
/-- the values of `n = ⌈4c⌉` for which the chain is wrong -/
noncomputable def Chain.badPhases (X : Chain) (σ : Bool) : Finset ℤ :=
  (Finset.Icc 1 4).filter fun n => WrongAllInt (if σ then 1 else -1) n X.ks X.kt X.ps X.pt X.cells

theorem badSet_eq (X : Chain) (σ : Bool) :
    X.badSet σ = ⋃ n ∈ X.badPhases σ, Ioc (((n:ℝ) - 1) / 4) ((n:ℝ) / 4) := by
  ext c
  simp only [Chain.badSet, Chain.badPhases, sgnR, mem_setOf_eq, mem_iUnion, Finset.mem_filter, Finset.mem_Icc,
    mem_Ioc, exists_prop]
  constructor
  · rintro ⟨⟨c0, c1⟩, w⟩
    refine ⟨⌈4 * c⌉, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · have : 0 < ⌈4 * c⌉ := Int.ceil_pos.2 (by linarith)
      omega
    · exact Int.ceil_le.2 (by push_cast; linarith)
    · exact (wrongAll_iff _ c _ (ceil_four c).1 (ceil_four c).2 _ _ _ _ _).1 w
    · linarith [(ceil_four c).1]
    · linarith [(ceil_four c).2]
  · rintro ⟨n, ⟨⟨n1, n4⟩, w⟩, a, b⟩
    have n1' : (1:ℝ) ≤ n := by exact_mod_cast n1
    have n4' : (n:ℝ) ≤ 4 := by exact_mod_cast n4
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    exact (wrongAll_iff _ c n (by linarith) (by linarith) _ _ _ _ _).2 w

theorem volume_badSet (X : Chain) (σ : Bool) : (volume (X.badSet σ)).toReal = (X.badPhases σ).card / 4 := by
  have disj : (X.badPhases σ : Set ℤ).PairwiseDisjoint fun n => Ioc (((n:ℝ) - 1) / 4) ((n:ℝ) / 4) := by
    intro a _ b _ ab
    refine Set.disjoint_left.2 fun c ha hb => ab ?_
    have h1 : (a:ℝ) - 1 < b := by linarith [ha.1, hb.2]
    have h2 : (b:ℝ) - 1 < a := by linarith [hb.1, ha.2]
    have h1' : a - 1 < b := by exact_mod_cast h1
    have h2' : b - 1 < a := by exact_mod_cast h2
    omega
  rw [badSet_eq, measure_biUnion_finset disj (fun _ _ => measurableSet_Ioc)]
  have : ∀ n : ℤ, volume (Ioc (((n:ℝ) - 1) / 4) ((n:ℝ) / 4)) = ENNReal.ofReal (1 / 4) := fun n => by
    rw [Real.volume_Ioc]; ring_nf
  simp only [this, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 / 4)]
  ring

theorem card_bad (X : Chain) (v : X.Valid) : (X.badPhases true).card + (X.badPhases false).card ≤ 1 := by
  have mem : ∀ (σ : Bool) (n : ℤ), n ∈ X.badPhases σ → (1 ≤ n ∧ n ≤ 4) ∧
      WrongAllInt (if σ then 1 else -1) n X.ks X.kt X.ps X.pt X.cells := fun σ n h => by
    simpa only [Chain.badPhases, Finset.mem_filter, Finset.mem_Icc] using h
  have one : ∀ (σ σ' : Bool) (n n' : ℤ), n ∈ X.badPhases σ → n' ∈ X.badPhases σ' → σ = σ' ∧ n = n' := by
    intro σ σ' n n' h h'
    obtain ⟨a, w⟩ := mem σ n h
    obtain ⟨b, w'⟩ := mem σ' n' h'
    obtain ⟨e, m⟩ := unique_wrong X v σ σ' n n' w w'
    exact ⟨e, by omega⟩
  have le1 : ∀ σ, (X.badPhases σ).card ≤ 1 := fun σ =>
    Finset.card_le_one.2 fun a ha b hb => (one σ σ a b ha hb).2
  rcases (X.badPhases true).eq_empty_or_nonempty with h | ⟨n, h⟩
  · rw [h]; simpa using le1 false
  · have : X.badPhases false = ∅ := Finset.eq_empty_of_forall_notMem fun n' h' => by
      exact Bool.noConfusion (one true false n n' h h').1
    rw [this]; simpa using le1 true

/-- **A chain costs at most 1/4**, by its first cell. -/
theorem cost_le_quarter (X : Chain) (v : X.Valid) : X.cost ≤ 1 / 4 := by
  unfold Chain.cost
  rw [volume_badSet, volume_badSet]
  have : (((X.badPhases true).card + (X.badPhases false).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast card_bad X v
  push_cast at this
  linarith

/-- **Lemma 5' (c).** The mean cost of a chain is at most the payments of its cells. -/
theorem cost_le_payments (X : Chain) (v : X.Valid) : X.cost ≤ (X.payments : ℝ) / 120 := by
  have p0 : (0:ℝ) ≤ (X.payments : ℝ) / 120 := by positivity
  by_cases h : ∃ σ n, n ∈ X.badPhases σ
  · obtain ⟨σ, n, h⟩ := h
    have w : WrongAllInt (if σ then 1 else -1) n X.ks X.kt X.ps X.pt X.cells := by
      simp only [Chain.badPhases, Finset.mem_filter] at h; exact h.2
    have : (30:ℝ) ≤ X.payments := by exact_mod_cast thirty_le_payments_int X v σ n w
    linarith [cost_le_quarter X v]
  · have e : ∀ σ, X.badPhases σ = ∅ := fun σ => Finset.eq_empty_of_forall_notMem fun n hn => h ⟨σ, n, hn⟩
    unfold Chain.cost
    rw [volume_badSet, volume_badSet, e, e]
    simpa using p0

end Lattice
