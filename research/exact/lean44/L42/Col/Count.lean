/-
  L42.Col.Count — the number of solutions of a linear system modulo p, from a certificate.

  Problem.  `colCount` (L42/Col/Diagram.lean) counts the vectors x in [0, p)^N that solve the rows R
  modulo p, by its definition a filter of a list of p^N vectors; it cannot be evaluated for N = 40.  This
  file proves that the count is p^m when a certificate, which a program finds by Gaussian elimination and a
  Boolean test checks, describes the solutions as an m-parameter family.

  Certificate (`certOk p N R F ms ls`).
  * F = [f_0, ..., f_{m-1}]: the free coordinates.
  * ms = [m_0, ..., m_{m-1}]: vectors of length N that solve R, with m_a[f_b] = 1 if a = b and 0 otherwise
    (`basisOk`).  So the solutions contain the m vectors that are "1 at one free coordinate, 0 at the
    others".
  * ls: for every coordinate j that is not free, a list of multipliers l (`ls.getD j []`) such that the
    combination sum_i l_i R_i equals, modulo p and coordinate by coordinate, the row
    e_j - sum_a m_a[j] e_{f_a} (`boundOk`).  So every solution x satisfies x_j = sum_a m_a[j] x_{f_a}
    modulo p: the bound coordinates are determined by the free ones.
  Then x |-> (x_{f_0}, ..., x_{f_{m-1}}) (`restrict`) is a bijection from the solutions onto [0, p)^m
  with inverse y |-> (sum_a y_a m_a) mod p (`expand`), so there are p^m solutions (`count_cert`).
  The bijection is turned into equal lengths of two lists without duplicates by a pigeonhole lemma
  (`length_le_of_inj`), applied in both directions.  The modulus need not be prime.
-/
import L42.Col.Diagram

namespace L42.Col

/-! ## Sums over [0, n) -/

/-- f 0 + ... + f (n-1) -/
def sumR : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

theorem sumR_succ' (n : Nat) (f : Nat → Nat) : sumR (n + 1) f = f 0 + sumR n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => rw [sumR, ih, sumR]; omega

theorem sumR_congr (n : Nat) (f g : Nat → Nat) (h : ∀ j, j < n → f j = g j) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumR]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumR_add (n : Nat) (f g : Nat → Nat) : sumR n (fun j => f j + g j) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR]; rw [ih]; omega

theorem sumR_mul (n c : Nat) (f : Nat → Nat) : sumR n (fun j => c * f j) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp only [sumR]; rw [ih, Nat.mul_add]

theorem sumR_mul_right (n c : Nat) (f : Nat → Nat) : sumR n (fun j => f j * c) = sumR n f * c := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp only [sumR]; rw [ih, Nat.add_mul]

theorem sumR_zero (n : Nat) (f : Nat → Nat) (h : ∀ j, j < n → f j = 0) : sumR n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR]; rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumR_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumR n (fun j => sumR m (fun a => f j a)) = sumR m (fun a => sumR n (fun j => f j a)) := by
  induction n with
  | zero => simp only [sumR]; exact (sumR_zero m _ (fun _ _ => rfl)).symm
  | succ n ih =>
    simp only [sumR]
    rw [ih, ← sumR_add]

/-- a sum with one non-zero term -/
theorem sumR_single (n a : Nat) (g : Nat → Nat) (ha : a < n) :
    sumR n (fun j => if j = a then g j else 0) = g a := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumR]
    by_cases h : a = n
    · subst h
      rw [sumR_zero a _ (fun j hj => by simp; omega)]
      simp
    · rw [ih (by omega)]; simp [Ne.symm h]

theorem sumR_mod (n p : Nat) (f : Nat → Nat) : sumR n f % p = sumR n (fun j => f j % p) % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumR]
    rw [Nat.add_mod, ih, Nat.add_mod (sumR n fun j => f j % p) (f n % p), Nat.mod_mod]

/-- the sum is zero modulo p if every term is -/
theorem sumR_mod_zero (n p : Nat) (f : Nat → Nat) (h : ∀ j, j < n → f j % p = 0) : sumR n f % p = 0 := by
  rw [sumR_mod, sumR_zero n _ h]; simp

/-! ## Vectors as lists -/

theorem getD_get {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- entry i of a list (0 outside) -/
def getN (x : List Nat) (i : Nat) : Nat := x.getD i 0

theorem getN_cons_zero (a : Nat) (x : List Nat) : getN (a :: x) 0 = a := rfl
theorem getN_cons_succ (a : Nat) (x : List Nat) (i : Nat) : getN (a :: x) (i + 1) = getN x i := rfl

theorem getN_map_range (N : Nat) (g : Nat → Nat) (j : Nat) (hj : j < N) :
    getN ((List.range N).map g) j = g j := by
  simp [getN, hj]

theorem getN_lt (x : List Nat) (p : Nat) (hx : ∀ a ∈ x, a < p) (i : Nat) (hi : i < x.length) :
    getN x i < p := by
  unfold getN
  rw [getD_get _ hi]
  exact hx _ (List.getElem_mem hi)

theorem list_ext_getN (x y : List Nat) (hl : x.length = y.length) (h : ∀ i, i < x.length → getN x i = getN y i) :
    x = y := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  unfold getN at this
  rwa [getD_get _ h1, getD_get _ h2] at this

theorem dotN_cons (a b : Nat) (r x : List Nat) : dotN (a :: r) (b :: x) = a * b + dotN r x := by
  simp [dotN, List.zipWith, List.sum_cons]

theorem dotN_nil_left (x : List Nat) : dotN [] x = 0 := by simp [dotN]
theorem dotN_nil_right (r : List Nat) : dotN r [] = 0 := by simp [dotN]

/-- the dot product with a vector of length N, as a sum over its coordinates -/
theorem dotN_eq (x : List Nat) : ∀ (r : List Nat), dotN r x = sumR x.length (fun j => getN r j * getN x j) := by
  induction x with
  | nil => intro r; simp [dotN_nil_right, sumR]
  | cons b x ih =>
    intro r
    cases r with
    | nil =>
      rw [dotN_nil_left]
      exact (sumR_zero _ _ (fun j _ => by simp [getN])).symm
    | cons a r =>
      rw [dotN_cons, ih r, List.length_cons, sumR_succ']
      rfl

/-! ## The list of all vectors -/

theorem mem_allVecs (p : Nat) : ∀ (n : Nat) (x : List Nat), x ∈ allVecs n p ↔ x.length = n ∧ ∀ a ∈ x, a < p := by
  intro n
  induction n with
  | zero => intro x; cases x <;> simp [allVecs]
  | succ n ih =>
    intro x
    cases x with
    | nil => simp [allVecs]
    | cons a x =>
      simp only [allVecs, List.mem_flatMap, List.mem_range, List.mem_map, List.length_cons,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨b, hb, y, hy, hyx⟩
        injection hyx with h1 h2
        subst h1; subst h2
        have := (ih y).1 hy
        exact ⟨by omega, hb, this.2⟩
      · rintro ⟨hl, ha, hx⟩
        exact ⟨a, ha, x, (ih x).2 ⟨by omega, hx⟩, rfl⟩

theorem length_allVecs (p : Nat) : ∀ n, (allVecs n p).length = p ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allVecs, List.length_flatMap, List.length_map, ih]
    rw [List.map_const', List.length_range, List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

theorem nodup_allVecs (p : Nat) : ∀ n, (allVecs n p).Nodup := by
  intro n
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    unfold List.Nodup
    simp only [allVecs]
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp (fun h e => h (List.cons.inj e).2)
    · have hr : (List.range p).Pairwise (· ≠ ·) := List.nodup_range
      refine hr.imp ?_
      intro a b hab x hx y hy e
      simp only [List.mem_map] at hx hy
      obtain ⟨x', _, rfl⟩ := hx
      obtain ⟨y', _, rfl⟩ := hy
      exact hab (List.cons.inj e).1

/-! ## Pigeonhole -/

/-- a map that is injective on a list without duplicates and sends it into l2 shows |l1| <= |l2| -/
theorem length_le_of_inj {α : Type} (f : α → List Nat) :
    ∀ (l1 : List α) (l2 : List (List Nat)), l1.Nodup → (∀ a ∈ l1, f a ∈ l2) →
      (∀ a ∈ l1, ∀ b ∈ l1, f a = f b → a = b) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intros; simp
  | cons a l1 ih =>
    intro l2 hnd hin hinj
    have hmem : f a ∈ l2 := hin a (List.mem_cons_self ..)
    rw [List.nodup_cons] at hnd
    have h := ih (l2.erase (f a)) hnd.2
      (fun b hb => by
        apply (List.mem_erase_of_ne _).2 (hin b (List.mem_cons_of_mem _ hb))
        intro e
        exact hnd.1 (hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) e ▸ hb))
      (fun b hb c hc e => hinj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) e)
    rw [List.length_erase_of_mem hmem] at h
    have : 0 < l2.length := List.length_pos_of_mem hmem
    simp only [List.length_cons]; omega

/-! ## The certificate -/

/-- minus b plus b is 0 modulo p -/
theorem negM_add (p b : Nat) (hp : 0 < p) : (negM p b + b) % p = 0 := by
  unfold negM
  have hr : b % p < p := Nat.mod_lt _ hp
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases h0 : b % p = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self]; simp
  · rw [Nat.mod_eq_of_lt (by omega : p - b % p < p), Nat.sub_add_cancel (by omega), Nat.mod_self]

/-- coordinate j of the basis vector number a -/
def mcol (ms : List (List Nat)) (a j : Nat) : Nat := getN (ms.getD a []) j

/-- the basis vectors solve R and are 1 at their own free coordinate and 0 at the others -/
def basisOk (p N : Nat) (R : List (List Nat)) (F : List Nat) (ms : List (List Nat)) : Bool :=
  (List.range F.length).all fun a =>
    decide (F.getD a 0 < N) && (ms.getD a []).length == N && solvesB p R (ms.getD a []) &&
    (List.range F.length).all fun b => mcol ms a (F.getD b 0) == if a = b then 1 else 0

/-- the combination sum_i l_i R_i, as a vector of length N -/
def linC (N : Nat) (R : List (List Nat)) (l : List Nat) : List Nat :=
  (List.range N).map fun c => sumR R.length (fun i => getN l i * getN (R.getD i []) c)

/-- acc + a * r, coordinate by coordinate (the longer tail is kept) -/
def axpy (a : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | r :: rs, [] => a * r :: axpy a rs []
  | r :: rs, c :: cs => (c + a * r) :: axpy a rs cs

/-- acc + sum_i l_i R_i, in one pass over the rows -/
def linF : List Nat → List (List Nat) → List Nat → List Nat
  | _, [], acc => acc
  | l, r :: R, acc => linF l.tail R (axpy (l.headD 0) r acc)

theorem getN_axpy (a : Nat) : ∀ (r acc : List Nat) (c : Nat), getN (axpy a r acc) c = getN acc c + a * getN r c := by
  intro r
  induction r with
  | nil => intro acc c; simp [axpy, getN]
  | cons x rs ih =>
    intro acc c
    cases acc with
    | nil =>
      cases c with
      | zero => simp [axpy, getN]
      | succ c => rw [axpy, getN_cons_succ, ih, getN_cons_succ]; simp [getN]
    | cons y cs =>
      cases c with
      | zero => simp [axpy, getN]
      | succ c => rw [axpy, getN_cons_succ, ih, getN_cons_succ, getN_cons_succ]

theorem getN_linF : ∀ (R : List (List Nat)) (l acc : List Nat) (c : Nat),
    getN (linF l R acc) c = getN acc c + sumR R.length (fun i => getN l i * getN (R.getD i []) c) := by
  intro R
  induction R with
  | nil => intro l acc c; simp [linF, sumR]
  | cons r R ih =>
    intro l acc c
    rw [linF, ih, getN_axpy, List.length_cons, sumR_succ']
    have h0 : l.headD 0 = getN l 0 := by cases l <;> rfl
    have h1 : ∀ i, getN l.tail i = getN l (i + 1) := by intro i; cases l <;> simp [getN]
    rw [h0]
    simp only [h1]
    have : getN ((r :: R).getD 0 []) c = getN r c := rfl
    rw [this, Nat.add_assoc]
    rfl

/-- coordinate c of the row e_j - sum_a m_a[j] e_{f_a} (minus taken modulo p) -/
def tgt (p : Nat) (F : List Nat) (ms : List (List Nat)) (j c : Nat) : Nat :=
  (if c = j then 1 else 0) + sumR F.length (fun a => if c = F.getD a 0 then negM p (mcol ms a j) else 0)

/-- the multipliers l express the bound coordinate j through the free ones -/
def boundOk (p N : Nat) (R : List (List Nat)) (F : List Nat) (ms : List (List Nat)) (j : Nat)
    (l : List Nat) : Bool :=
  let v := linF l R []
  (List.range N).all fun c => getN v c % p == tgt p F ms j c % p

theorem getN_linF_linC (N : Nat) (R : List (List Nat)) (l : List Nat) (c : Nat) (hc : c < N) :
    getN (linF l R []) c = getN (linC N R l) c := by
  rw [getN_linF, linC, getN_map_range _ _ _ hc]; simp [getN]

/-- the whole certificate -/
def certOk (p N : Nat) (R : List (List Nat)) (F : List Nat) (ms ls : List (List Nat)) : Bool :=
  basisOk p N R F ms && (List.range N).all fun j => F.contains j || boundOk p N R F ms j (ls.getD j [])

/-- the free coordinates of x -/
def restrict (F : List Nat) (x : List Nat) : List Nat := F.map (getN x)

/-- (sum_a y_a m_a) mod p, a vector of length N -/
def expand (p N m : Nat) (ms : List (List Nat)) (y : List Nat) : List Nat :=
  (List.range N).map fun j => sumR m (fun a => getN y a * mcol ms a j) % p

section
variable {p N : Nat} {R : List (List Nat)} {F : List Nat} {ms ls : List (List Nat)}

theorem basisOk_get (h : basisOk p N R F ms = true) (a : Nat) (ha : a < F.length) :
    F.getD a 0 < N ∧ (ms.getD a []).length = N ∧ solvesB p R (ms.getD a []) = true ∧
      ∀ b, b < F.length → mcol ms a (F.getD b 0) = if a = b then 1 else 0 := by
  unfold basisOk at h
  have h1 := List.all_eq_true.1 h a (List.mem_range.2 ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem solvesB_iff (x : List Nat) : solvesB p R x = true ↔ ∀ r ∈ R, dotN r x % p = 0 := by
  unfold solvesB; simp [List.all_eq_true]

/-- a solution, taken at the free coordinates and expanded again, is itself -/
theorem expand_restrict (hc : certOk p N R F ms ls = true) (x : List Nat) (hx : x ∈ allVecs N p)
    (hs : solvesB p R x = true) : expand p N F.length ms (restrict F x) = x := by
  have ⟨hxl, hxp⟩ := (mem_allVecs p N x).1 hx
  unfold certOk at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hc
  obtain ⟨hb, hj⟩ := hc
  have hsol := (solvesB_iff x).1 hs
  -- the free coordinates of x
  have hrF : ∀ a, a < F.length → getN (restrict F x) a = getN x (F.getD a 0) := by
    intro a ha
    unfold restrict getN
    simp [ha]
  apply list_ext_getN _ _ (by simp [expand, hxl])
  intro j hj'
  simp only [expand, List.length_map, List.length_range] at hj'
  unfold expand
  rw [getN_map_range _ _ _ hj']
  -- the sum S' = sum_a x_{f_a} m_a[j]
  have hS' : sumR F.length (fun a => getN (restrict F x) a * mcol ms a j) =
      sumR F.length (fun a => getN x (F.getD a 0) * mcol ms a j) :=
    sumR_congr _ _ _ (fun a ha => by rw [hrF a ha])
  rw [hS']
  have hxj : getN x j < p := getN_lt x p hxp j (by omega)
  rcases hj j hj' with hF | hbd
  · -- j is free: j = f_a0
    have hF' : j ∈ F := by simpa using hF
    obtain ⟨a0, ha0, hfa0⟩ := List.mem_iff_getElem.1 hF'
    have hfa0' : F.getD a0 0 = j := by rw [getD_get _ ha0]; exact hfa0
    have : sumR F.length (fun a => getN x (F.getD a 0) * mcol ms a j) =
        sumR F.length (fun a => if a = a0 then getN x j else 0) := by
      apply sumR_congr
      intro a ha
      rw [← hfa0', (basisOk_get hb a ha).2.2.2 a0 ha0]
      by_cases e : a = a0
      · subst e; simp
      · simp [e]
    rw [this, sumR_single _ _ _ ha0]
    exact Nat.mod_eq_of_lt hxj
  · -- j is bound: the combination of the rows
    let l := ls.getD j []
    have hbd' := List.all_eq_true.1 hbd
    -- (1) the combination applied to x is 0 modulo p
    have hlin : sumR N (fun c => getN (linC N R l) c * getN x c) % p = 0 := by
      have e1 : sumR N (fun c => getN (linC N R l) c * getN x c) =
          sumR R.length (fun i => getN l i * dotN (R.getD i []) x) := by
        rw [sumR_congr N _ (fun c => sumR R.length (fun i => getN l i * getN (R.getD i []) c * getN x c))
          (fun c hc => by
            simp only [linC]
            rw [getN_map_range _ _ _ hc, ← sumR_mul_right])]
        rw [sumR_swap]
        apply sumR_congr
        intro i _
        rw [dotN_eq x, hxl, ← sumR_mul]
        apply sumR_congr; intro c _; rw [Nat.mul_assoc]
      rw [e1]
      apply sumR_mod_zero
      intro i hi
      rw [Nat.mul_mod]
      have hr : R.getD i [] ∈ R := by rw [getD_get _ hi]; exact List.getElem_mem hi
      rw [hsol _ hr]; simp
    -- (2) it equals the target row applied to x, modulo p
    have hcong : sumR N (fun c => getN (linC N R l) c * getN x c) % p =
        sumR N (fun c => tgt p F ms j c * getN x c) % p := by
      rw [sumR_mod, sumR_mod N p (fun c => tgt p F ms j c * getN x c)]
      congr 1
      apply sumR_congr
      intro c hc
      have := hbd' c (List.mem_range.2 hc)
      simp only [beq_iff_eq] at this
      rw [getN_linF_linC N R _ c hc] at this
      rw [Nat.mul_mod, this, ← Nat.mul_mod]
    -- (3) the target row applied to x is x_j + sum_a (-m_a[j]) x_{f_a}
    have htg : sumR N (fun c => tgt p F ms j c * getN x c) =
        getN x j + sumR F.length (fun a => negM p (mcol ms a j) * getN x (F.getD a 0)) := by
      simp only [tgt, Nat.add_mul]
      rw [sumR_add]
      congr 1
      · rw [sumR_congr N _ (fun c => if c = j then getN x c else 0) (fun c _ => by
        try dsimp only
        by_cases h : c = j
        · rw [if_pos h, if_pos h, Nat.one_mul]
        · rw [if_neg h, if_neg h, Nat.zero_mul])]
        exact sumR_single _ _ _ hj'
      · rw [sumR_congr N _ (fun c => sumR F.length (fun a =>
            if c = F.getD a 0 then negM p (mcol ms a j) * getN x c else 0))
          (fun c _ => by
            rw [← sumR_mul_right]; apply sumR_congr; intro a _
            by_cases h : c = F.getD a 0
            · rw [if_pos h, if_pos h]
            · rw [if_neg h, if_neg h, Nat.zero_mul])]
        rw [sumR_swap]
        apply sumR_congr
        intro a ha
        rw [sumR_single _ _ (fun c => negM p (mcol ms a j) * getN x c) (basisOk_get hb a ha).1]
    -- (4) -m + m = 0 modulo p
    have hneg : (sumR F.length (fun a => negM p (mcol ms a j) * getN x (F.getD a 0)) +
        sumR F.length (fun a => getN x (F.getD a 0) * mcol ms a j)) % p = 0 := by
      rw [← sumR_add]
      apply sumR_mod_zero
      intro a _
      rw [Nat.mul_comm (getN x _), ← Nat.add_mul, Nat.mul_mod]
      have : (negM p (mcol ms a j) + mcol ms a j) % p = 0 := negM_add p _ (by omega)
      rw [this]; simp
    rw [hcong, htg] at hlin
    -- x_j = S' modulo p, and x_j < p
    generalize sumR F.length (fun a => negM p (mcol ms a j) * getN x (F.getD a 0)) = S at hlin hneg
    generalize sumR F.length (fun a => getN x (F.getD a 0) * mcol ms a j) = S' at hneg ⊢
    have : getN x j % p = S' % p := by
      have e : getN x j + S + S' = getN x j + (S + S') := by omega
      have h1 : (getN x j + S + S') % p = S' % p := by rw [Nat.add_mod, hlin]; simp
      have h2 : (getN x j + (S + S')) % p = getN x j % p := by rw [Nat.add_mod, hneg]; simp
      rw [← h2, ← e, h1]
    rw [← this, Nat.mod_eq_of_lt hxj]

/-- an expanded vector solves R, lies in [0, p)^N and has free coordinates y -/
theorem expand_ok (hc : certOk p N R F ms ls = true) (hp : 0 < p) (y : List Nat)
    (hy : y ∈ allVecs F.length p) :
    expand p N F.length ms y ∈ allVecs N p ∧ solvesB p R (expand p N F.length ms y) = true ∧
      restrict F (expand p N F.length ms y) = y := by
  have ⟨hyl, hyp⟩ := (mem_allVecs p _ y).1 hy
  unfold certOk at hc
  simp only [Bool.and_eq_true] at hc
  have hb := hc.1
  refine ⟨(mem_allVecs p N _).2 ⟨by simp [expand], ?_⟩, ?_, ?_⟩
  · intro a ha
    simp only [expand, List.mem_map] at ha
    obtain ⟨j, _, rfl⟩ := ha
    exact Nat.mod_lt _ hp
  · rw [solvesB_iff]
    intro r hr
    rw [dotN_eq _ r]
    simp only [expand, List.length_map, List.length_range]
    rw [sumR_congr N _ (fun j => getN r j * (sumR F.length (fun a => getN y a * mcol ms a j) % p))
      (fun j hj => by rw [getN_map_range _ _ _ hj])]
    rw [sumR_mod, sumR_congr N (fun j => getN r j * (sumR F.length (fun a => getN y a * mcol ms a j) % p) % p)
      (fun j => getN r j * sumR F.length (fun a => getN y a * mcol ms a j) % p)
      (fun j _ => by (try dsimp only); rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]), ← sumR_mod]
    rw [sumR_congr N _ (fun j => sumR F.length (fun a => getN y a * (getN r j * mcol ms a j)))
      (fun j _ => by
        rw [← sumR_mul]; apply sumR_congr; intro a _
        rw [← Nat.mul_assoc, Nat.mul_comm (getN r j), Nat.mul_assoc])]
    rw [sumR_swap]
    apply sumR_mod_zero
    intro a ha
    rw [sumR_mul, Nat.mul_mod]
    have ⟨_, hml, hms, _⟩ := basisOk_get hb a ha
    have := (solvesB_iff _).1 hms r hr
    rw [dotN_eq _ r, hml] at this
    rw [show sumR N (fun j => getN r j * mcol ms a j) = sumR N (fun j => getN r j * getN (ms.getD a []) j)
      from rfl, this]
    simp
  · apply list_ext_getN _ _ (by simp [restrict, hyl])
    intro a ha
    simp only [restrict, List.length_map] at ha
    have ⟨hfa, _, _, hdel⟩ := basisOk_get hb a ha
    unfold restrict
    rw [show getN (F.map (getN (expand p N F.length ms y))) a = getN (expand p N F.length ms y) (F.getD a 0)
      by simp [getN, ha]]
    simp only [expand]
    rw [getN_map_range _ _ _ hfa]
    rw [sumR_congr F.length _ (fun b => if b = a then getN y b else 0)
      (fun b hb' => by
        have ⟨_, _, _, hd⟩ := basisOk_get hb b hb'
        rw [hd a ha]; by_cases e : b = a <;> simp [e])]
    rw [sumR_single _ _ _ ha]
    exact Nat.mod_eq_of_lt (getN_lt y p hyp a (by omega))

/-- **the count**: a correct certificate with m free coordinates shows that R has p^m solutions in
    [0, p)^N -/
theorem count_cert (hc : certOk p N R F ms ls = true) (hp : 0 < p) :
    ((allVecs N p).filter (solvesB p R)).length = p ^ F.length := by
  rw [← length_allVecs p F.length]
  apply Nat.le_antisymm
  · -- restrict: solutions -> [0, p)^m, injective
    apply length_le_of_inj (restrict F)
    · exact (nodup_allVecs p N).filter _
    · intro x hx
      rw [List.mem_filter] at hx
      have ⟨hxl, hxp⟩ := (mem_allVecs p N x).1 hx.1
      refine (mem_allVecs p _ _).2 ⟨by simp [restrict], ?_⟩
      intro a ha
      simp only [restrict, List.mem_map] at ha
      obtain ⟨f, hf, rfl⟩ := ha
      have hcb := hc
      unfold certOk at hcb
      simp only [Bool.and_eq_true] at hcb
      obtain ⟨a', ha', rfl⟩ := List.mem_iff_getElem.1 hf
      have := (basisOk_get hcb.1 a' ha').1
      rw [getD_get _ ha'] at this
      exact getN_lt x p hxp _ (by omega)
    · intro x hx x' hx' e
      rw [List.mem_filter] at hx hx'
      rw [← expand_restrict hc x hx.1 hx.2, ← expand_restrict hc x' hx'.1 hx'.2, e]
  · -- expand: [0, p)^m -> solutions, injective
    apply length_le_of_inj (expand p N F.length ms)
    · exact nodup_allVecs p _
    · intro y hy
      have := expand_ok hc hp y hy
      exact List.mem_filter.2 ⟨this.1, this.2.1⟩
    · intro y hy y' hy' e
      rw [← (expand_ok hc hp y hy).2.2, ← (expand_ok hc hp y' hy').2.2, e]

end

end L42.Col
