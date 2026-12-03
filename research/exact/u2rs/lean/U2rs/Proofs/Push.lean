import U2rs.Proofs.Basic
/-! # (b) Occupancy and undo: `step_push` and `step_pop`

`step_push` puts the new vertex `nx` and letter on the head (side 0) or the tail (side 1) and sets
`occ[nx] = 1`. `step_pop` undoes it. The lemmas here describe the fields they change. The fields they do
not name are unchanged (they are the other fields of the structure update in the generated code).
-/
open Aeneas Aeneas.Std Result

namespace U2rs

/-- `step_push`, side 0 (head): the counters and the array facts. `cnt`, `fa`, `la` are described as
`set` of the old array. -/
def PushPostB (s : u2rs.search.Search) (au : Std.Usize)
    (r : u2rs.search.StepSave × u2rs.search.Search) : Prop :=
  (∃ c : Std.I32, c.val = (s.cnt.val[au.val]!).val + 1 ∧ r.2.cnt = s.cnt.set au c) ∧
  r.2.la = s.la.set au s.nh ∧
  r.2.fa = (if (s.fa.val[au.val]!).val = 1048576 then s.fa.set au s.nh else s.fa) ∧
  r.1.ofa = s.fa.val[au.val]! ∧ r.1.ola = s.la.val[au.val]!

theorem push_head_B (s : u2rs.search.Search) (d t nx : Std.I32) (au : Std.Usize)
    (hocc : s.occ.val.length = 131072) (hcinf : s.cinf.val.length = 131072)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hau : au.val < 3)
    (hnh : 0 ≤ s.nh.val ∧ s.nh.val ≤ 56) (hnt : 0 ≤ s.nt.val ∧ s.nt.val ≤ 56)
    (ht : 0 ≤ t.val ∧ t.val ≤ 56)
    (hcnt : ∀ j (h : j < s.cnt.val.length), (s.cnt.val[j]).val ≤ 1000)
    (hd : 0 ≤ d.val ∧ d.val < 6) :
    u2rs.search.Search.step_push s 0#i32 d t nx au ⦃ r => PushPostB s au r ⦄ := by
  unfold u2rs.search.Search.step_push
  simp only [show (0#i32 = 1#i32) = False by decide, ite_false, ite_true, bind_tc_ok]
  have h7 := hcnt au.val (by simp; omega)
  have hc3 : au.val < s.cnt.val.length := by simp; omega
  have hf3 : au.val < s.fa.val.length := by simp; omega
  have hl3 : au.val < s.la.val.length := by simp; omega
  have eC : s.cnt.val[au.val]! = s.cnt.val[au.val] := gb _ _ hc3
  have eF : s.fa.val[au.val]! = s.fa.val[au.val] := gb _ _ hf3
  have eL : s.la.val[au.val]! = s.la.val[au.val] := gb _ _ hl3
  step*
  all_goals first | scalar_tac | skip
  all_goals unfold PushPostB
  all_goals simp only [index_mut_back2_post, a_post, a1_post]
  all_goals refine ⟨⟨i8, by rw [eC, i8_post, i7_post], rfl⟩, trivial, ?_⟩
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (rw [eL, ← ola_post])
    | (rw [eF, ← ofa_post]; first | exact ‹ofa = _›.symm | skip)
    | skip
  · rw [if_pos (by rw [‹ofa = i6›, i6_post])]
  · rw [if_neg (by intro hv; apply ‹¬ ofa = _›; scalar_tac)]


/-- `step_push`, head side: occupancy, `cinf`, the counters, and the new vertex and letter. -/
def PushPostA (s : u2rs.search.Search) (d nx : Std.I32) (r : u2rs.search.StepSave × u2rs.search.Search) : Prop :=
  r.2.occ.val = s.occ.val.set nx.val.toNat 1#u8 ∧
  r.2.cinf.val = s.cinf.val.set nx.val.toNat (s.cinf.val[nx.val.toNat]! ||| 128#u8) ∧
  r.2.nh.val = s.nh.val + 1 ∧ r.2.nt = s.nt ∧ r.1.li = s.nh ∧
  r.2.pb.val = s.pb.val.set (60 + s.nh.val + 1).toNat nx

theorem push_head_A (s : u2rs.search.Search) (d t nx : Std.I32) (au : Std.Usize)
    (hocc : s.occ.val.length = 131072) (hcinf : s.cinf.val.length = 131072)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hau : au.val < 3)
    (hnh : 0 ≤ s.nh.val ∧ s.nh.val ≤ 56) (hnt : 0 ≤ s.nt.val ∧ s.nt.val ≤ 56)
    (ht : 0 ≤ t.val ∧ t.val ≤ 56)
    (hcnt : ∀ j (h : j < s.cnt.val.length), (s.cnt.val[j]).val ≤ 1000)
    (hd : 0 ≤ d.val ∧ d.val < 6) :
    u2rs.search.Search.step_push s 0#i32 d t nx au ⦃ r => PushPostA s d nx r ⦄ := by
  unfold u2rs.search.Search.step_push
  simp only [show (0#i32 = 1#i32) = False by decide, ite_false, ite_true]
  have h7 := hcnt au.val (by simp; omega)
  step*
  all_goals first | scalar_tac | skip
  all_goals unfold PushPostA
  all_goals simp only [index_mut_back3_post, index_mut_back4_post, index_mut_back1_post, alloc.vec.Vec.set_val_eq,
    Std.Array.set_val_eq]
  all_goals have hi9 : i9.val = nx.val.toNat := by omega
  all_goals have hi10 : i10.val = nx.val.toNat := by omega
  all_goals have hi5 : i5.val = (60 + s.nh.val + 1).toNat := by omega
  all_goals have hi11 : i11 = s.cinf.val[nx.val.toNat]! := (by rw [i11_post, gb _ _ (by omega : nx.val.toNat < s.cinf.val.length)]; simp [hi10])
  all_goals have hi12 : i12 = s.cinf.val[nx.val.toNat]! ||| 128#u8 := (by apply UScalar.eq_of_val_eq; rw [i12_post, hi11])
  all_goals refine ⟨by rw [hi9], by rw [hi10, hi12], by omega, trivial, trivial, by rw [hi5]⟩


/-- `step_push`, tail side (side 1). -/
def PushPostT (s : u2rs.search.Search) (d nx : Std.I32) (au : Std.Usize)
    (r : u2rs.search.StepSave × u2rs.search.Search) : Prop :=
  r.2.occ.val = s.occ.val.set nx.val.toNat 1#u8 ∧
  r.2.cinf.val = s.cinf.val.set nx.val.toNat (s.cinf.val[nx.val.toNat]! ||| 128#u8) ∧
  r.2.nt.val = s.nt.val + 1 ∧ r.2.nh = s.nh ∧ r.1.li.val = -(s.nt.val + 1) ∧
  r.2.pb.val = s.pb.val.set (60 - (s.nt.val + 1)).toNat nx ∧
  (∃ c : Std.I32, c.val = (s.cnt.val[au.val]!).val + 1 ∧ r.2.cnt = s.cnt.set au c) ∧
  r.2.fa = s.fa.set au r.1.li ∧
  r.2.la = (if (s.la.val[au.val]!).val = 1048576 then s.la.set au r.1.li else s.la) ∧
  r.1.ofa = s.fa.val[au.val]! ∧ r.1.ola = s.la.val[au.val]!

theorem push_tail (s : u2rs.search.Search) (d t nx : Std.I32) (au : Std.Usize)
    (hocc : s.occ.val.length = 131072) (hcinf : s.cinf.val.length = 131072)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hau : au.val < 3)
    (hnh : 0 ≤ s.nh.val ∧ s.nh.val ≤ 56) (hnt : 0 ≤ s.nt.val ∧ s.nt.val ≤ 56)
    (ht : 0 ≤ t.val ∧ t.val ≤ 56)
    (hcnt : ∀ j (h : j < s.cnt.val.length), (s.cnt.val[j]).val ≤ 1000)
    (hd : 0 ≤ d.val ∧ d.val < 6) :
    u2rs.search.Search.step_push s 1#i32 d t nx au ⦃ r => PushPostT s d nx au r ⦄ := by
  unfold u2rs.search.Search.step_push
  simp only [ite_true, show (1#i32 = 0#i32) = False by decide, ite_false]
  have h7 := hcnt au.val (by simp; omega)
  have hc3 : au.val < s.cnt.val.length := by simp; omega
  have hf3 : au.val < s.fa.val.length := by simp; omega
  have hl3 : au.val < s.la.val.length := by simp; omega
  have eC : s.cnt.val[au.val]! = s.cnt.val[au.val] := gb _ _ hc3
  have eF : s.fa.val[au.val]! = s.fa.val[au.val] := gb _ _ hf3
  have eL : s.la.val[au.val]! = s.la.val[au.val] := gb _ _ hl3
  step*
  all_goals first | scalar_tac | skip
  all_goals unfold PushPostT
  all_goals simp only [index_mut_back3_post, index_mut_back4_post, index_mut_back1_post, index_mut_back2_post,
    alloc.vec.Vec.set_val_eq, Std.Array.set_val_eq, a_post, a1_post]
  all_goals have hi9 : i9.val = nx.val.toNat := by omega
  all_goals have hi10 : i10.val = nx.val.toNat := by omega
  all_goals have hi5 : i5.val = (60 - (s.nt.val + 1)).toNat := by omega
  all_goals have hi11 : i11 = s.cinf.val[nx.val.toNat]! := (by rw [i11_post, gb _ _ (by omega : nx.val.toNat < s.cinf.val.length)]; simp [hi10])
  all_goals have hi12 : i12 = s.cinf.val[nx.val.toNat]! ||| 128#u8 := (by apply UScalar.eq_of_val_eq; rw [i12_post, hi11])
  all_goals refine ⟨by rw [hi9], by rw [hi10, hi12], by omega, trivial, by omega, by rw [hi5], ⟨i8, by rw [eC, i8_post, i7_post], rfl⟩, trivial, ?_, ?_, ?_⟩
  all_goals first
    | (rw [eF, ← ofa_post]; done)
    | (rw [eF, ← ofa_post]; exact ‹ofa = _›.symm)
    | (rw [eL, ← ola_post]; done)
    | (rw [eL, ← ola_post]; exact ‹ola = _›.symm)
    | (rw [if_pos (by rw [eL, ← ola_post, ‹ola = i6›, i6_post])]; done)
    | (rw [if_neg (by intro hv; apply ‹¬ ola = _›; apply IScalar.eq_of_val_eq; rw [eL] at hv; rw [ola_post]; omega)]; done)

@[step] theorem pop_loop_spec (s : u2rs.search.Search) (sv : u2rs.search.StepSave) :
    u2rs.search.Search.step_pop_loop s sv 0#usize ⦃ r =>
      r.2 = sv ∧ r.1 = { s with nlo := sv.svlo, nhi := sv.svhi } ⦄ := by
  unfold u2rs.search.Search.step_pop_loop
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ p.1 = { s with nlo := p.1.nlo, nhi := p.1.nhi } ∧
      ∀ j : ℕ, j < p.2.val → p.1.nlo.val[j]! = sv.svlo.val[j]! ∧ p.1.nhi.val[j]! = sv.svhi.val[j]!)
  · rintro ⟨x, b⟩ ⟨hb, hx, hjj⟩
    simp only at hb hx hjj ⊢
    unfold u2rs.search.Search.step_pop_loop.body
    by_cases h3 : b < 3#usize
    · simp only [h3, ite_true]
      step*
      have hs := (by conv_lhs => rw [hx] : { x with nlo := a, nhi := a1 } = { s with nlo := a, nhi := a1 })
      clear hx
      refine ⟨by scalar_tac, hs, ?_, by scalar_tac⟩
      · intro j hj
        have hb3 : b.val < 3 := by scalar_tac
        have e1 : sv.svlo.val.length = 3 := by simp
        have e2 : sv.svhi.val.length = 3 := by simp
        have hl1 : b.val < sv.svlo.val.length := by omega
        have hl2 : b.val < sv.svhi.val.length := by omega
        have hl3 : x.nlo.val.length = 3 := by simp
        have hl4 : x.nhi.val.length = 3 := by simp
        subst a_post a1_post
        simp only [Std.Array.set_val_eq]
        by_cases hjb : j = b.val
        · subst hjb
          rw [i_post, i1_post]
          refine ⟨?_, ?_⟩
          · rw [gs_self _ _ _ (by omega), gb _ _ hl1]
          · rw [gs_self _ _ _ (by omega), gb _ _ hl2]
        · have := hjj j (by omega)
          rw [gs_ne _ _ _ _ hjb, gs_ne _ _ _ _ hjb]
          exact this
    · simp only [h3, ite_false, WP.spec_ok]
      have hb3 : b.val = 3 := by clear hx; scalar_tac
      have e1 : x.nlo.val.length = 3 := by simp
      have e2 : x.nhi.val.length = 3 := by simp
      have e3 : sv.svlo.val.length = 3 := by simp
      have e4 : sv.svhi.val.length = 3 := by simp
      have h1 : x.nlo = sv.svlo := Std.Array.ext _ _ (list_ext_bang (by omega)
        (fun j hj => (hjj j (by omega)).1))
      have h2 : x.nhi = sv.svhi := Std.Array.ext _ _ (list_ext_bang (by omega)
        (fun j hj => (hjj j (by omega)).2))
      refine ⟨trivial, ?_⟩
      calc x = { s with nlo := x.nlo, nhi := x.nhi } := hx
        _ = _ := by rw [h1, h2]
  · refine ⟨by simp, rfl, fun j hj => by simp at hj⟩

/-- `step_pop`: what it does to the fields it names. -/
def PopPost (s2 : u2rs.search.Search) (side : Std.I32) (au : Std.Usize) (nx : Std.I32)
    (sv : u2rs.search.StepSave) (fchg : Bool) (r : u2rs.search.Search) : Prop :=
  r.occ.val = s2.occ.val.set nx.val.toNat 0#u8 ∧
  r.cinf.val = s2.cinf.val.set nx.val.toNat (s2.cinf.val[nx.val.toNat]! &&& 127#u8) ∧
  r.nh.val = s2.nh.val - (if side = 0#i32 then 1 else 0) ∧
  r.nt.val = s2.nt.val - (if side = 0#i32 then 0 else 1) ∧
  (∃ c : Std.I32, c.val = (s2.cnt.val[au.val]!).val - 1 ∧ r.cnt = s2.cnt.set au c) ∧
  r.fa = s2.fa.set au sv.ofa ∧ r.la = s2.la.set au sv.ola ∧
  r.nlo = sv.svlo ∧ r.nhi = sv.svhi ∧ r.nobs = sv.nobs ∧ r.zr4 = sv.szr4 ∧ r.rayidx = sv.sray ∧
  r.cdef = (if fchg = true ∨ s2.zr4 ≠ sv.szr4 then sv.svcd else s2.cdef)

theorem pop_spec (s2 : u2rs.search.Search) (side : Std.I32) (au : Std.Usize) (nx : Std.I32)
    (sv : u2rs.search.StepSave) (fchg : Bool)
    (hocc : s2.occ.val.length = 131072) (hcinf : s2.cinf.val.length = 131072)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hau : au.val < 3)
    (hnh : 0 ≤ s2.nh.val ∧ s2.nh.val ≤ 56) (hnt : 0 ≤ s2.nt.val ∧ s2.nt.val ≤ 56)
    (hcnt : ∀ j (h : j < s2.cnt.val.length), -1000 ≤ (s2.cnt.val[j]).val) :
    u2rs.search.Search.step_pop s2 side au nx sv fchg ⦃ r => PopPost s2 side au nx sv fchg r ⦄ := by
  unfold u2rs.search.Search.step_pop
  step*
  split
  all_goals (try split)
  all_goals step*
  all_goals first | scalar_tac | skip
  all_goals subst sv1_post
  all_goals subst self1_post
  all_goals unfold PopPost
  all_goals simp only [index_mut_back_post, index_mut_back1_post, index_mut_back2_post, index_mut_back3_post,
    index_mut_back4_post, alloc.vec.Vec.set_val_eq, Std.Array.set_val_eq]
  all_goals have hi : i.val = nx.val.toNat := by omega
  all_goals have hi1 : i1.val = nx.val.toNat := by omega
  all_goals have hc : au.val < s2.cnt.val.length := by simp; omega
  all_goals have hi2 : i2 = s2.cinf.val[nx.val.toNat]! := (by rw [i2_post, gb _ _ (by omega : nx.val.toNat < s2.cinf.val.length)]; simp [hi1])
  all_goals have hi3 : i3 = s2.cinf.val[nx.val.toNat]! &&& 127#u8 := (by apply UScalar.eq_of_val_eq; rw [i3_post, hi2])
  all_goals have e5 : i5.val = (s2.cnt.val[au.val]!).val - 1 := (by rw [i5_post, i4_post, gb _ _ hc])
  all_goals refine ⟨by rw [hi], by rw [hi1, hi3], ?_, ?_, ⟨i5, e5, rfl⟩, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, ?_⟩
  all_goals first
    | (rw [if_pos ‹side = 0#i32›]; omega)
    | (rw [if_neg ‹¬ side = 0#i32›]; omega)
    | (simp_all; done)
    | skip

theorem arr_set_set {α} {n : Std.Usize} (a : Std.Array α n) (i : Std.Usize) (x y : α) :
    (a.set i x).set i y = a.set i y := by
  apply Std.Array.ext
  simp only [Std.Array.set_val_eq, List.set_set]

theorem arr_set_self {α} [Inhabited α] {n : Std.Usize} (a : Std.Array α n) (i : Std.Usize)
    (h : i.val < a.val.length) : a.set i a.val[i.val]! = a := by
  apply Std.Array.ext
  simp only [Std.Array.set_val_eq]
  rw [gb _ _ h]; simp

theorem bv8_restore : ∀ x : BitVec 8, x.toNat < 128 → (x ||| 128#8) &&& 127#8 = x := by decide +kernel

theorem u8_restore (c : Std.U8) (h : c.val < 128) : (c ||| 128#u8) &&& 127#u8 = c := by
  apply UScalar.eq_of_val_eq
  have : ((c ||| 128#u8) &&& 127#u8).bv = c.bv := bv8_restore c.bv h
  rw [UScalar.val, UScalar.val, this]

/-- (b) `step_pop` undoes `step_push` on the head side, for the occupancy `occ`, the array `cinf`, the
counters `nh`, `nt`, `cnt`, and the first/last letter arrays `fa`, `la`. Between the push and the pop,
the tests may change other fields (`s2` differs from `s1` there); `hs2` says they leave these alone.
The vertex `nx` must be free (`occ[nx] = 0`) and its `cinf` byte must have bit 7 clear. -/
theorem push_pop_head (s0 s1 s2 s3 : u2rs.search.Search) (sv : u2rs.search.StepSave) (d nx : Std.I32)
    (au : Std.Usize) (fchg : Bool)
    (hocc : s0.occ.val.length = 131072) (hcinf : s0.cinf.val.length = 131072)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hau : au.val < 3)
    (hA : PushPostA s0 d nx (sv, s1)) (hB : PushPostB s0 au (sv, s1))
    (hs2 : s2.occ = s1.occ ∧ s2.cinf = s1.cinf ∧ s2.nh = s1.nh ∧ s2.nt = s1.nt ∧ s2.cnt = s1.cnt ∧
      s2.fa = s1.fa ∧ s2.la = s1.la)
    (hP : PopPost s2 0#i32 au nx sv fchg s3)
    (hfree : s0.occ.val[nx.val.toNat]! = 0#u8) (hcin : (s0.cinf.val[nx.val.toNat]!).val < 128) :
    s3.occ = s0.occ ∧ s3.cinf = s0.cinf ∧ s3.nh = s0.nh ∧ s3.nt = s0.nt ∧ s3.cnt = s0.cnt ∧
      s3.fa = s0.fa ∧ s3.la = s0.la := by
  obtain ⟨A1, A2, A3, A4, -, -⟩ := hA
  obtain ⟨⟨c, hc, B1⟩, B2, B3, B4, B5⟩ := hB
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs2
  obtain ⟨P1, P2, P3, P4, ⟨c', hc', P5⟩, P6, P7, -⟩ := hP
  have hn : nx.val.toNat < 131072 := by omega
  have hc3 : au.val < s0.cnt.val.length := by simp; omega
  have hf3 : au.val < s0.fa.val.length := by simp; omega
  have hl3 : au.val < s0.la.val.length := by simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply alloc.vec.Vec.ext
    rw [P1, h1, A1, List.set_set, ← hfree, list_set_self _ _ (by omega)]
  · apply alloc.vec.Vec.ext
    rw [P2, h2, A2, gs_self _ _ _ (by omega), List.set_set,
      u8_restore _ hcin, list_set_self _ _ (by omega)]
  · apply IScalar.eq_of_val_eq
    rw [P3, h3, A3]; simp
  · apply IScalar.eq_of_val_eq
    rw [P4, h4, A4]; simp
  · rw [P5, h5, B1, arr_set_set]
    have : c' = s0.cnt.val[au.val]! := by
      apply IScalar.eq_of_val_eq
      rw [hc', h5, B1, Std.Array.set_val_eq, gs_self _ _ _ hc3, hc]; omega
    rw [this]; exact arr_set_self _ _ hc3
  · rw [P6, h6, B3, B4]
    split
    · rw [arr_set_set]; exact arr_set_self _ _ hf3
    · exact arr_set_self _ _ hf3
  · rw [P7, h7, B2, B5, arr_set_set]; exact arr_set_self _ _ hl3

/-- (b) `step_pop` undoes `step_push` on the tail side (the same statement as `push_pop_head`). -/
theorem push_pop_tail (s0 s1 s2 s3 : u2rs.search.Search) (sv : u2rs.search.StepSave) (d nx : Std.I32)
    (au : Std.Usize) (fchg : Bool) (side : Std.I32) (hside : side ≠ 0#i32)
    (hocc : s0.occ.val.length = 131072) (hcinf : s0.cinf.val.length = 131072)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hau : au.val < 3)
    (hT : PushPostT s0 d nx au (sv, s1))
    (hs2 : s2.occ = s1.occ ∧ s2.cinf = s1.cinf ∧ s2.nh = s1.nh ∧ s2.nt = s1.nt ∧ s2.cnt = s1.cnt ∧
      s2.fa = s1.fa ∧ s2.la = s1.la)
    (hP : PopPost s2 side au nx sv fchg s3)
    (hfree : s0.occ.val[nx.val.toNat]! = 0#u8) (hcin : (s0.cinf.val[nx.val.toNat]!).val < 128) :
    s3.occ = s0.occ ∧ s3.cinf = s0.cinf ∧ s3.nh = s0.nh ∧ s3.nt = s0.nt ∧ s3.cnt = s0.cnt ∧
      s3.fa = s0.fa ∧ s3.la = s0.la := by
  obtain ⟨A1, A2, A3, A4, -, -, ⟨c, hc, B1⟩, B2, B3, B4, B5⟩ := hT
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs2
  obtain ⟨P1, P2, P3, P4, ⟨c', hc', P5⟩, P6, P7, -⟩ := hP
  have hn : nx.val.toNat < 131072 := by omega
  have hc3 : au.val < s0.cnt.val.length := by simp; omega
  have hf3 : au.val < s0.fa.val.length := by simp; omega
  have hl3 : au.val < s0.la.val.length := by simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply alloc.vec.Vec.ext
    rw [P1, h1, A1, List.set_set, ← hfree, list_set_self _ _ (by omega)]
  · apply alloc.vec.Vec.ext
    rw [P2, h2, A2, gs_self _ _ _ (by omega), List.set_set, u8_restore _ hcin, list_set_self _ _ (by omega)]
  · apply IScalar.eq_of_val_eq
    rw [P3, h3, A4]; simp [hside]
  · apply IScalar.eq_of_val_eq
    rw [P4, h4, A3]; simp [hside]
  · rw [P5, h5, B1, arr_set_set]
    have : c' = s0.cnt.val[au.val]! := by
      apply IScalar.eq_of_val_eq
      rw [hc', h5, B1, Std.Array.set_val_eq, gs_self _ _ _ hc3, hc]; omega
    rw [this]; exact arr_set_self _ _ hc3
  · rw [P6, h6, B2, B4, arr_set_set]; exact arr_set_self _ _ hf3
  · rw [P7, h7, B3, B5]
    split
    · rw [arr_set_set]; exact arr_set_self _ _ hl3
    · exact arr_set_self _ _ hl3

end U2rs
