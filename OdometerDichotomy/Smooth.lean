module

public import OdometerDichotomy.Kolakoski

@[expose] public section

/-! # Smooth words and their derivatives -/

namespace OdometerDichotomy.DB

open List

/-- `bump r` adds one to the first entry (`[1]` for the empty list). -/
def _root_.OdometerDichotomy.bump : List ℕ → List ℕ
  | [] => [1]
  | n :: r => (n + 1) :: r

/-- Run lengths of a word, in order. -/
def _root_.OdometerDichotomy.rl : List Bool → List ℕ
  | [] => []
  | a :: w => match w with
    | [] => [1]
    | b :: _ => if a = b then bump (rl w) else 1 :: rl w

/-- Drop a leading `1`. -/
def _root_.OdometerDichotomy.d1 (r : List ℕ) : List ℕ := if r.head? = some 1 then r.tail else r

/-- Drop a trailing `1`. -/
def _root_.OdometerDichotomy.dl (r : List ℕ) : List ℕ := if r.getLast? = some 1 then r.dropLast else r

/-- The derivative of a finite word: its run lengths, with a run of length 1 deleted at each end where one occurs,
as a word over `{1, 2}` (`true` is the letter 2). It is meant for words whose runs have length 1 or 2; a longer
run gives the letter 1. The paper uses only the derivative `Δ` of two-sided sequences. -/
def _root_.OdometerDichotomy.Dw (w : List Bool) : List Bool := (dl (d1 (rl w))).map (· == 2)

/-- `w` is smooth: none of `w, D(w), D²(w), …` has a run of length `≥ 3`. -/
def _root_.OdometerDichotomy.Smooth (w : List Bool) : Prop := ∀ k, ∀ n ∈ rl (Dw^[k] w), n ≤ 2

lemma rl_cons (a : Bool) (w : List Bool) :
    rl (a :: w) = if w.head? = some a then bump (rl w) else 1 :: rl w := by
  cases w with
  | nil => rfl
  | cons b t =>
    simp only [rl, head?_cons, Option.some.injEq]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

lemma rl_head (a : Bool) (w : List Bool) : ∃ n r, rl (a :: w) = n :: r ∧ 1 ≤ n := by
  induction w generalizing a with
  | nil => exact ⟨1, [], rfl, le_rfl⟩
  | cons b t ih =>
    obtain ⟨n, r, hr, hn⟩ := ih b
    rw [rl_cons]; simp only [head?_cons, Option.some.injEq]
    split_ifs
    · rw [hr]; exact ⟨n + 1, r, rfl, by omega⟩
    · exact ⟨1, _, rfl, le_rfl⟩

lemma d1_suffix (r : List ℕ) : d1 r <:+ r := by
  unfold d1; split_ifs
  · exact tail_suffix r
  · exact suffix_refl _

lemma dl_prefix (r : List ℕ) : dl r <+: r := by
  unfold dl; split_ifs
  · exact dropLast_prefix r
  · exact prefix_refl _

lemma dl_append {p x : List ℕ} (hx : x ≠ []) : dl (p ++ x) = p ++ dl x := by
  unfold dl
  rw [getLast?_append_of_ne_nil _ hx, dropLast_append_of_ne_nil hx]
  split_ifs <;> rfl

lemma dl_mono_suffix {x y : List ℕ} (h : x <:+ y) : dl x <:+ dl y := by
  obtain ⟨p, rfl⟩ := h
  by_cases hx : x = []
  · subst hx; simp [dl]
  · rw [dl_append hx]; exact suffix_append _ _

/-- One-step suffix property of `D` (for a triple-free word). -/
lemma D_cons_suffix (a : Bool) (w : List Bool) (h : ∀ n ∈ rl (a :: w), n ≤ 2) :
    dl (d1 (rl w)) <:+ dl (d1 (rl (a :: w))) := by
  rw [rl_cons] at h ⊢
  split_ifs at h ⊢ with hw
  · cases w with
    | nil => simp at hw
    | cons b t =>
      obtain ⟨n, r, hr, hpos⟩ := rl_head b t
      rw [hr] at h ⊢
      simp only [bump, mem_cons] at h
      have := h (n + 1) (Or.inl rfl)
      obtain rfl : n = 1 := by omega
      have e2 : d1 (bump (1 :: r)) = 2 :: r := by simp [d1, bump]
      have e1 : d1 (1 :: r) = r := by simp [d1]
      rw [e1, e2]
      by_cases hr0 : r = []
      · subst hr0; simp [dl]
      · have := dl_append (p := [2]) hr0
        simp only [singleton_append] at this
        rw [this]; exact suffix_cons _ _
  · have e1 : d1 (1 :: rl w) = rl w := by simp [d1]
    rw [e1]; exact dl_mono_suffix (d1_suffix _)

lemma rl_mem_cons {a : Bool} {w : List Bool} {n : ℕ} (hn : n ∈ rl w) : ∃ m ∈ rl (a :: w), n ≤ m := by
  rw [rl_cons]; split_ifs
  · rcases e : rl w with _ | ⟨m, r⟩
    · simp [e] at hn
    · rw [e] at hn; simp only [bump, mem_cons] at hn ⊢
      rcases hn with rfl | hn
      · exact ⟨n + 1, Or.inl rfl, by omega⟩
      · exact ⟨n, Or.inr hn, le_rfl⟩
  · exact ⟨n, mem_cons_of_mem _ hn, le_rfl⟩

lemma rl_mem_suffix {u w : List Bool} (h : u <:+ w) {n : ℕ} (hn : n ∈ rl u) : ∃ m ∈ rl w, n ≤ m := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact ⟨n, hn, le_rfl⟩
  | cons a p ih =>
    obtain ⟨m, hm, hle⟩ := ih
    obtain ⟨m', hm', hle'⟩ := rl_mem_cons (a := a) hm
    exact ⟨m', hm', hle.trans hle'⟩

lemma tf_suffix {u w : List Bool} (h : u <:+ w) (hw : ∀ n ∈ rl w, n ≤ 2) : ∀ n ∈ rl u, n ≤ 2 := by
  intro n hn; obtain ⟨m, hm, hle⟩ := rl_mem_suffix h hn; exact hle.trans (hw m hm)

/-- `D` maps suffixes of a triple-free word to suffixes. -/
lemma Dw_suffix {u w : List Bool} (h : u <:+ w) (hw : ∀ n ∈ rl w, n ≤ 2) : Dw u <:+ Dw w := by
  obtain ⟨p, rfl⟩ := h
  induction p with
  | nil => exact suffix_refl _
  | cons a p ih =>
    have h1 := ih (tf_suffix (suffix_cons a _) hw)
    have h2 := (D_cons_suffix a (p ++ u) hw).map (· == 2)
    exact h1.trans h2

/-- Suffix half.** -/
theorem smooth_suffix {u w : List Bool} (h : u <:+ w) (hw : Smooth w) : Smooth u := by
  have key : ∀ k, Dw^[k] u <:+ Dw^[k] w := by
    intro k; induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Dw_suffix ih (hw k)
  intro k; exact tf_suffix (key k) (hw k)

/-- `bump` at the last entry. -/
def bumpL (r : List ℕ) : List ℕ := (bump r.reverse).reverse

lemma bump_bumpL (r : List ℕ) : bump (bumpL r) = bumpL (bump r) := by
  rcases r with _ | ⟨n, r⟩
  · rfl
  · rcases r.eq_nil_or_concat with rfl | ⟨m, k, rfl⟩
    · rfl
    · simp [bumpL, bump]

lemma bump_append {r : List ℕ} (h : r ≠ []) (s : List ℕ) : bump (r ++ s) = bump r ++ s := by
  rcases r with _ | ⟨n, r⟩
  · exact absurd rfl h
  · rfl

lemma bumpL_cons {r : List ℕ} (h : r ≠ []) (n : ℕ) : bumpL (n :: r) = n :: bumpL r := by
  unfold bumpL
  rw [reverse_cons, bump_append (by simpa using h)]; simp

lemma rl_ne_nil {w : List Bool} (h : w ≠ []) : rl w ≠ [] := by
  rcases w with _ | ⟨a, w⟩
  · exact absurd rfl h
  · obtain ⟨n, r, hr, -⟩ := rl_head a w; rw [hr]; simp

lemma rl_snoc (w : List Bool) (a : Bool) :
    rl (w ++ [a]) = if w.getLast? = some a then bumpL (rl w) else rl w ++ [1] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases w with _ | ⟨y, w⟩
    · by_cases h : a = x
      · subst h; simp [rl, bumpL, bump]
      · simp [rl, Ne.symm h]
    · rw [cons_append, rl_cons, ih, rl_cons x]
      have hne : rl (y :: w) ≠ [] := rl_ne_nil (by simp)
      simp only [cons_append, head?_cons, getLast?_cons_cons, Option.some.injEq]
      by_cases hl : (y :: w).getLast? = some a
      · simp only [hl, ↓reduceIte]
        by_cases hy : y = x
        · simp only [hy, ↓reduceIte, bump_bumpL]
        · simp only [hy, ↓reduceIte, bumpL_cons hne]
      · simp only [hl, ↓reduceIte]
        by_cases hy : y = x
        · subst hy; simp only [↓reduceIte, bump_append hne]
        · simp only [hy, ↓reduceIte, cons_append]

lemma rl_reverse (w : List Bool) : rl w.reverse = (rl w).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [reverse_cons, rl_snoc, rl_cons, getLast?_reverse, ih]
    split_ifs <;> simp [bumpL]

lemma getLast?_cons_snoc (a b : ℕ) (l : List ℕ) : (a :: (l ++ [b])).getLast? = some b := by
  rw [← cons_append, getLast?_append]; simp

lemma dropLast_cons_snoc (a b : ℕ) (l : List ℕ) : (a :: (l ++ [b])).dropLast = a :: l := by
  rw [← cons_append, dropLast_concat]

lemma d1_dl_reverse (r : List ℕ) : dl (d1 r.reverse) = (dl (d1 r)).reverse := by
  rcases r with _ | ⟨n, r⟩
  · rfl
  rcases r.eq_nil_or_concat with rfl | ⟨m, k, rfl⟩
  · by_cases h : n = 1 <;> simp [d1, dl, h]
  · rw [concat_eq_append]
    have e1 : (n :: (m ++ [k])).reverse = (k :: m.reverse) ++ [n] := by simp
    rw [e1]
    by_cases h1 : n = 1 <;> by_cases h2 : k = 1 <;>
      simp [d1, dl, h1, h2, -cons_append, getLast?_append, dropLast_append_of_ne_nil] <;>
      simp [getLast?_cons_snoc, dropLast_cons_snoc, h1, h2]

lemma Dw_reverse (w : List Bool) : Dw w.reverse = (Dw w).reverse := by
  simp [Dw, rl_reverse, d1_dl_reverse, map_reverse]

lemma iter_Dw_reverse (k : ℕ) (w : List Bool) : Dw^[k] w.reverse = (Dw^[k] w).reverse := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Dw_reverse]

lemma smooth_reverse {w : List Bool} (h : Smooth w) : Smooth w.reverse := by
  intro k n hn
  rw [iter_Dw_reverse, rl_reverse, mem_reverse] at hn
  exact h k n hn

/-- Prefix half.** -/
theorem smooth_prefix {u w : List Bool} (h : u <+: w) (hw : Smooth w) : Smooth u := by
  have := smooth_suffix (reverse_suffix.mpr h) (smooth_reverse hw)
  simpa using smooth_reverse this

/-- Every factor of a finite smooth word is finite smooth. -/
theorem smooth_infix {u w : List Bool} (h : u <:+: w) (hw : Smooth w) : Smooth u := by
  obtain ⟨s, t, rfl⟩ := h
  exact smooth_suffix (suffix_append s u) (smooth_prefix (prefix_append _ t) hw)

/-! ### Factors of `K` -/

lemma rl_rep_append (b : Bool) (y : List Bool) (hy : y.head? ≠ some b) :
    ∀ n, 1 ≤ n → rl (replicate n b ++ y) = n :: rl y
  | 1, _ => by rw [replicate_one, singleton_append, rl_cons]; simp only [hy, ↓reduceIte]
  | n + 2, _ => by
    rw [replicate_succ, cons_append, rl_cons, rl_rep_append b y hy (n + 1) (by omega)]
    simp [bump, replicate_succ]

lemma head?_E (c : Bool) (w : List Bool) : (E c w).head? ≠ some (!c) := by
  cases w with
  | nil => simp [E]
  | cons x w =>
    have : 0 < val x := by cases x <;> simp [val]
    obtain ⟨n, hn⟩ : ∃ n, val x = n + 1 := ⟨val x - 1, by omega⟩
    simp [E, hn, replicate_succ]

lemma rl_E (b : Bool) (w : List Bool) : rl (E b w) = w.map val := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    rw [E, rl_rep_append b _ (by simpa using head?_E (!b) w) _ (by cases x <;> simp [val]), ih]
    rfl

lemma Dw_E_infix (b : Bool) (w : List Bool) : Dw (E b w) <:+: w := by
  have h1 : dl (d1 (w.map val)) <:+: w.map val :=
    ((dl_prefix _).isInfix).trans (d1_suffix _).isInfix
  have h2 := h1.map (· == 2)
  have e : (w.map val).map (· == 2) = w := by
    rw [map_map]; conv_rhs => rw [← map_id w]
    congr 1; funext x; cases x <;> rfl
  rw [e] at h2
  simpa [Dw, rl_E] using h2

lemma smooth_E {w : List Bool} (hw : Smooth w) (b : Bool) : Smooth (E b w) := by
  intro k
  cases k with
  | zero =>
    intro n hn
    simp only [Function.iterate_zero, id, rl_E, mem_map] at hn
    obtain ⟨x, -, rfl⟩ := hn; cases x <;> simp [val]
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact smooth_infix (Dw_E_infix b w) hw k

lemma smooth_of_iter {w : List Bool} (K : ℕ) (hK : Dw^[K] w = [])
    (h : ∀ k < K, ∀ n ∈ rl (Dw^[k] w), n ≤ 2) : Smooth w := by
  intro k n hn
  rcases Nat.lt_or_ge k K with hk | hk
  · exact h k hk n hn
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have e : ∀ j, Dw^[j] ([] : List Bool) = [] := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [add_comm, Function.iterate_add_apply, hK, e] at hn
    simp [rl] at hn

lemma pre_three : pre 3 = [false, true, true] := by decide

lemma smooth_pre_three : Smooth (pre 3) := by
  rw [pre_three]; exact smooth_of_iter 2 (by decide) (by decide)

/-- Every prefix of `K` is finite smooth. -/
theorem smooth_pre (n : ℕ) : Smooth (pre n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · exact smooth_prefix ⟨_, (pre_append_seg (show n ≤ 3 by omega))⟩ smooth_pre_three
    · have hg := FC.run_grow 0 (n - 1)
      rw [P_zero, zero_add] at hg
      have hP : n ≤ P (n - 1) := by omega
      have hs := smooth_E (ih (n - 1) (by omega)) false
      rw [E_pre] at hs
      exact smooth_prefix ⟨_, pre_append_seg hP⟩ hs

/-- Every finite factor of `K` is finite smooth. -/
theorem smooth_seg (a b : ℕ) : Smooth (seg a b) :=
  smooth_suffix (drop_suffix a (pre b)) (smooth_pre b)

end OdometerDichotomy.DB
