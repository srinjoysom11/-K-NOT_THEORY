/-
  L42.SP.GW.Dfs — the memo search `gwDfs` is sound: when it answers `false`, no relaxed walk exists.

  The memo maps the key of a state (q, mask, l1, l2) to the least number k of letters already used at
  which the state was found dead. `MemoOK`: every recorded state has no relaxed walk of at most R - k
  letters. A state is recorded only after all six first letters were excluded: by a U-turn rule, by the
  closing rule at b, by an occupied or forbidden cell, by the admissible lower bound `h_adm`, by a memo
  entry, or by the search below the child. The key of a state determines the state, because mask < 64
  and l1, l2 < 8.
-/
import L42.SP.GW.Walk
import Std.Data.HashMap.Lemmas

namespace L42.SP
open Lean42.Spec L42

def enc (q mask l1 l2 : Nat) : Nat := ((q * 64 + mask) * 8 + l1) * 8 + l2

theorem enc_inj {q mask l1 l2 q' mask' l1' l2' : Nat} (h1 : mask < 64) (h2 : l1 < 8) (h3 : l2 < 8)
    (h1' : mask' < 64) (h2' : l1' < 8) (h3' : l2' < 8) (h : enc q mask l1 l2 = enc q' mask' l1' l2') :
    q = q' ∧ mask = mask' ∧ l1 = l1' ∧ l2 = l2' := by
  unfold enc at h; omega

/-- the step of `gwDfs` for one first letter dd (the body of its fold, as in `L42/Search.lean`) -/
def gwF (occ : Array Bool) (g : GW) (lim fuel q mask l1 l2 k : Nat) :
    Bool × Std.HashMap Nat Nat × Nat → Nat → Bool × Std.HashMap Nat Nat × Nat :=
  fun (acc : Bool × Std.HashMap Nat Nat × Nat) (dd : Nat) =>
        if acc.1 then acc
        else if dd == rv l1 || dd == rv l2 then acc
        else
          let r := mv q dd
          if r == g.b then
            if mask == g.full && !(dd == rv g.t0 || l1 == rv g.t0 || dd == rv g.t1) then (true, acc.2.1, acc.2.2)
            else acc
          else if occAt occ r || !allowed r then acc
          else
            let m2 := g.hits r mask
            if g.prune (k + 1) r m2 then acc
            else
              let key := ((r * 64 + m2) * 8 + dd) * 8 + l1
              match acc.2.1.get? key with
              | some k0 => if k0 ≤ k + 1 then acc else gwDfs occ g lim fuel r m2 dd l1 (k + 1) acc.2.1 (acc.2.2 + 1)
              | none => gwDfs occ g lim fuel r m2 dd l1 (k + 1) acc.2.1 (acc.2.2 + 1)

theorem gwDfs_succ (occ : Array Bool) (g : GW) (lim fuel q mask l1 l2 k : Nat) (memo : Std.HashMap Nat Nat)
    (cnt : Nat) : gwDfs occ g lim (fuel + 1) q mask l1 l2 k memo cnt =
      if cnt > lim then (true, memo, cnt)
      else
        let res := [0, 1, 2, 3, 4, 5].foldl (gwF occ g lim fuel q mask l1 l2 k) (false, memo, cnt)
        if res.1 then res
        else (false, res.2.1.insert (((q * 64 + mask) * 8 + l1) * 8 + l2) k, res.2.2) := by
  rw [gwDfs]; rfl

theorem foldl_inv {β : Type} (F : β → Nat → β) (P : β → List Nat → Prop) :
    ∀ (L : List Nat), (∀ b done d, d ∈ L → P b done → P (F b d) (done ++ [d])) →
    ∀ (b : β) (done : List Nat), P b done → P (L.foldl F b) (done ++ L)
  | [], _, b, done, h => by simpa using h
  | d :: ds, hF, b, done, h => by
    rw [List.foldl_cons, show done ++ d :: ds = (done ++ [d]) ++ ds by simp]
    exact foldl_inv F P ds (fun b' done' d' hd' => hF b' done' d' (List.mem_cons_of_mem _ hd')) (F b d)
      (done ++ [d]) (hF b done d List.mem_cons_self h)

section
variable {occ : Array Bool} {g : GW} {a K : Nat} {S : Nat → List Nat} (hI : GWInv occ g a K S)
include hI

/-- every recorded state has no relaxed walk of at most R - k0 letters -/
def MemoOK (occ : Array Bool) (g : GW) (K : Nat) (memo : Std.HashMap Nat Nat) : Prop :=
  ∀ q mask l1 l2 k0, mask < 64 → l1 < 8 → l2 < 8 → MaskOf K mask →
    memo[enc q mask l1 l2]? = some k0 → ∀ n, RW occ g q mask l1 l2 n → g.R < n + k0

/-- the first letter dd cannot start a relaxed walk of at most fuel + 1 letters from (q, mask, l1, l2) -/
def Excl (occ : Array Bool) (g : GW) (fuel q mask l1 l2 dd : Nat) : Prop :=
  (dd ≠ rv l1 → dd ≠ rv l2 → mv q dd = g.b → mask = g.full → dd ≠ rv g.t0 → l1 ≠ rv g.t0 →
    dd ≠ rv g.t1 → False) ∧
  (∀ n', dd ≠ rv l1 → dd ≠ rv l2 → mv q dd ≠ g.b → occAt occ (mv q dd) = false →
    allowed (mv q dd) = true → RW occ g (mv q dd) (g.hits (mv q dd) mask) dd l1 n' → fuel < n')

theorem rw_pos {q mask l1 l2 n : Nat} (h : RW occ g q mask l1 l2 n) : 1 ≤ n := by
  cases h <;> omega

/-- the induction hypothesis of `gwDfs_sound` for fuel -/
def DfsSound (occ : Array Bool) (g : GW) (K lim fuel : Nat) : Prop :=
  ∀ (q mask l1 l2 k : Nat) (memo : Std.HashMap Nat Nat) (cnt : Nat),
    MemoOK occ g K memo → k + fuel = g.R → MaskOf K mask → l1 < 8 → l2 < 8 →
    MemoOK occ g K (gwDfs occ g lim fuel q mask l1 l2 k memo cnt).2.1 ∧
      ((gwDfs occ g lim fuel q mask l1 l2 k memo cnt).1 = false →
        ∀ n, RW occ g q mask l1 l2 n → fuel < n)

/-- one first letter d: the memo invariant is kept, and if no walk was found, d is excluded -/
theorem letter_ok {lim fuel q mask l1 l2 k : Nat} (ih : DfsSound occ g K lim fuel)
    (hk : k + (fuel + 1) = g.R) (hm : MaskOf K mask) (hl1 : l1 < 8)
    (b : Bool × Std.HashMap Nat Nat × Nat) (hb1 : MemoOK occ g K b.2.1) (hf : b.1 = false)
    {d : Nat} (hd : d < 6) :
    MemoOK occ g K (gwF occ g lim fuel q mask l1 l2 k b d).2.1 ∧
      ((gwF occ g lim fuel q mask l1 l2 k b d).1 = false → Excl occ g fuel q mask l1 l2 d) := by
  unfold gwF
  rw [if_neg (by simp [hf])]
  by_cases hu : (d == rv l1 || d == rv l2) = true
  · rw [if_pos hu]
    simp only [Bool.or_eq_true, beq_iff_eq] at hu
    refine ⟨hb1, fun _ => ⟨fun h1 h2 => ?_, fun n' h1 h2 => ?_⟩⟩ <;>
    · rcases hu with hu | hu
      · exact absurd hu h1
      · exact absurd hu h2
  rw [if_neg hu]
  dsimp only
  by_cases hb : (mv q d == g.b) = true
  · rw [if_pos hb]
    have hb' : mv q d = g.b := by simpa using hb
    by_cases hcl : (mask == g.full && !(d == rv g.t0 || l1 == rv g.t0 || d == rv g.t1)) = true
    · rw [if_pos hcl]; exact ⟨hb1, fun h => absurd h (by simp)⟩
    · rw [if_neg hcl]
      refine ⟨hb1, fun _ => ⟨fun _ _ _ hfull ht0 hl ht1 => hcl ?_, fun n' _ _ hnb => absurd hb' hnb⟩⟩
      simp [hfull, ht0, hl, ht1]
  rw [if_neg hb]
  have hb' : mv q d ≠ g.b := by simpa using hb
  by_cases ho : (occAt occ (mv q d) || !allowed (mv q d)) = true
  · rw [if_pos ho]
    refine ⟨hb1, fun _ => ⟨fun _ _ h3 => absurd h3 hb', fun n' _ _ _ hfree hal _ => ?_⟩⟩
    rw [hfree, hal] at ho; exact absurd ho (by simp)
  rw [if_neg ho]
  have hal : allowed (mv q d) = true := by
    cases h : allowed (mv q d)
    · rw [h] at ho; simp at ho
    · rfl
  have hfr : occAt occ (mv q d) = false := by
    cases h : occAt occ (mv q d)
    · rfl
    · rw [h] at ho; simp at ho
  have hr : Box (mv q d) := allowed_box hal
  have hm2 : MaskOf K (g.hits (mv q d) mask) := mask_hits hI hm _
  have hm264 := mask_lt hI.hK hm2
  by_cases hp : g.prune (k + 1) (mv q d) (g.hits (mv q d) mask) = true
  · rw [if_pos hp]
    refine ⟨hb1, fun _ => ⟨fun _ _ h3 => absurd h3 hb', fun n' _ _ _ _ _ hw => ?_⟩⟩
    have := prune_adm hI hw hr (Or.inr ⟨hfr, hal⟩) hm2 hp
    omega
  rw [if_neg hp]
  have hrec : MemoOK occ g K
        (gwDfs occ g lim fuel (mv q d) (g.hits (mv q d) mask) d l1 (k + 1) b.2.1 (b.2.2 + 1)).2.1 ∧
      ((gwDfs occ g lim fuel (mv q d) (g.hits (mv q d) mask) d l1 (k + 1) b.2.1 (b.2.2 + 1)).1 = false →
        Excl occ g fuel q mask l1 l2 d) := by
    obtain ⟨r1, r2⟩ := ih (mv q d) (g.hits (mv q d) mask) d l1 (k + 1) b.2.1 (b.2.2 + 1) hb1 (by omega)
      hm2 (by omega) hl1
    exact ⟨r1, fun h0 => ⟨fun _ _ h3 => absurd h3 hb', fun n' _ _ _ _ _ hw => r2 h0 n' hw⟩⟩
  split
  · rename_i k0 hget
    split
    · rename_i hk0
      refine ⟨hb1, fun _ => ⟨fun _ _ h3 => absurd h3 hb', fun n' _ _ _ _ _ hw => ?_⟩⟩
      rw [Std.HashMap.get?_eq_getElem?] at hget
      have := hb1 (mv q d) (g.hits (mv q d) mask) d l1 k0 hm264 (by omega) hl1 hm2 hget n' hw
      omega
    · exact hrec
  · exact hrec

theorem gwDfs_sound (lim : Nat) : ∀ fuel, DfsSound occ g K lim fuel
  | 0 => by
    intro q mask l1 l2 k memo cnt hM _ _ _ _
    rw [gwDfs]
    exact ⟨hM, fun _ n hw => rw_pos hI hw⟩
  | fuel + 1 => by
    intro q mask l1 l2 k memo cnt hM hk hm hl1 hl2
    have ih := gwDfs_sound lim fuel
    rw [gwDfs_succ]
    by_cases hc : cnt > lim
    · rw [if_pos hc]; exact ⟨hM, fun h => absurd h (by simp)⟩
    rw [if_neg hc]
    have hm64 := mask_lt hI.hK hm
    let P : Bool × Std.HashMap Nat Nat × Nat → List Nat → Prop := fun b done =>
      MemoOK occ g K b.2.1 ∧ (b.1 = false → ∀ d ∈ done, Excl occ g fuel q mask l1 l2 d)
    have hres := foldl_inv (gwF occ g lim fuel q mask l1 l2 k) P [0, 1, 2, 3, 4, 5] (by
      intro b done d hd ⟨hb1, hb2⟩
      have hd6 : d < 6 := by simp at hd; omega
      by_cases hf : b.1 = true
      · have : gwF occ g lim fuel q mask l1 l2 k b d = b := by unfold gwF; rw [if_pos hf]
        rw [this]; exact ⟨hb1, fun h => absurd hf (by simp [h])⟩
      · have hf' : b.1 = false := by simpa using hf
        obtain ⟨r1, r2⟩ := letter_ok hI ih hk hm hl1 b hb1 hf' hd6
        refine ⟨r1, fun h0 x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact hb2 hf' x hx
        · rw [List.mem_singleton] at hx; subst hx; exact r2 h0) (false, memo, cnt) [] ⟨hM, fun _ d hd => absurd hd List.not_mem_nil⟩
    simp only [List.nil_append] at hres
    dsimp only
    generalize List.foldl (gwF occ g lim fuel q mask l1 l2 k) (false, memo, cnt) [0, 1, 2, 3, 4, 5] = res at hres ⊢
    obtain ⟨hr1, hr2⟩ := hres
    by_cases hf : res.1 = true
    · rw [if_pos hf]; exact ⟨hr1, fun h => absurd hf (by simp [h])⟩
    rw [if_neg hf]
    have hf' : res.1 = false := by simpa using hf
    have hex := hr2 hf'
    -- no walk from this state of at most fuel + 1 letters
    have hno : ∀ n, RW occ g q mask l1 l2 n → fuel + 1 < n := by
      intro n hw
      cases hw with
      | close hd6 h1 h2 hb hfull ht0 hl ht1 =>
        exact absurd (show False from (hex _ (by simp; omega)).1 h1 h2 hb hfull ht0 hl ht1) id
      | step hd6 h1 h2 hnb hfree hal hw' =>
        have := (hex _ (by simp; omega)).2 _ h1 h2 hnb hfree hal hw'
        omega
    refine ⟨?_, fun _ => hno⟩
    intro q' mask' l1' l2' k0 hq1 hq2 hq3 hq4 hget n hw
    show g.R < n + k0
    simp only at hget
    rw [Std.HashMap.getElem?_insert] at hget
    split at hget
    · rename_i heq
      simp only [Option.some.injEq] at hget
      have heq' : enc q mask l1 l2 = enc q' mask' l1' l2' := by simpa [enc] using heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := enc_inj hm64 hl1 hl2 hq1 hq2 hq3 heq'
      have := hno n hw
      omega
    · exact hr1 q' mask' l1' l2' k0 hq1 hq2 hq3 hq4 hget n hw

end

end L42.SP
