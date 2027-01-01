module

public import Mathlib

@[expose] public section

/-! # Run expansion and the Kolakoski sequence -/

section

namespace OdometerDichotomy

/-- Numerical value of a letter: `false ↦ 1`, `true ↦ 2`. -/
def val (x : Bool) : ℕ := if x then 2 else 1

/-- Run expansion with phase `b` (first run has colour `b`, i.e. the letter `1 + b`). -/
def E (b : Bool) : List Bool → List Bool
  | [] => []
  | x :: w => List.replicate (val x) b ++ E (!b) w

end OdometerDichotomy

end

section

namespace OdometerDichotomy

open List

/-! ### Basic simp lemmas -/

@[simp] lemma E_nil (b : Bool) : E b [] = [] := rfl
@[simp] lemma E_cons (b x : Bool) (w : List Bool) :
    E b (x :: w) = replicate (val x) b ++ E (!b) w := rfl
@[simp] lemma val_false : val false = 1 := rfl
@[simp] lemma val_true : val true = 2 := rfl

/-- Expanding a concatenation: the second block starts with the phase shifted by `|u| mod 2`. -/
lemma E_append (b : Bool) (u v : List Bool) :
    E b (u ++ v) = E b u ++ E (b ^^ u.length.bodd) v := by
  induction u generalizing b with
  | nil => simp
  | cons x u ih => cases b <;> simp [ih, Nat.bodd_succ]

end OdometerDichotomy

end

section

namespace OdometerDichotomy

open List

/-! ### `W`, `L` on keys written as one string -/

/-- Sum of the letter values of a word (`Σ_{c ∈ w} c`). -/
def valsum (w : List Bool) : ℕ := (w.map val).sum

lemma length_E (b : Bool) (w : List Bool) : (E b w).length = valsum w := by
  induction w generalizing b with
  | nil => simp [valsum]
  | cons x w ih => simp [valsum, ih]

end OdometerDichotomy

end

section

namespace OdometerDichotomy

open List

/-! ### Prefixes -/

/-- The prefix chain `12, 122, 12211, …` (each is the run expansion of the last, first colour 1). -/
def kp : ℕ → List Bool
  | 0 => [false, true]
  | m + 1 => E false (kp m)

/-- The first `kp m` of length at least `n` (search with fuel `n`). -/
def kpUntil (n : ℕ) : List Bool := go n (kp 0)
where
  go : ℕ → List Bool → List Bool
    | 0, w => w
    | f + 1, w => if n ≤ w.length then w else go f (E false w)

/-- The first `x` letters of `K`. -/
def pre (x : ℕ) : List Bool := (kpUntil x).take x

/-- `k x = K_{x+1}`. -/
def k (x : ℕ) : Bool := (pre (x + 1)).getD x false

/-- `P x = Σ_{j<x} k_j`. -/
def P (x : ℕ) : ℕ := valsum (pre x)

/-- The letters of `K` at cuts `a ≤ x < b`. -/
def seg (a b : ℕ) : List Bool := (pre b).drop a

/-- `u_r = P^r(2)`. -/
def u (r : ℕ) : ℕ := P^[r] 2

/-- The row `I_r = [u_r, u_{r+1})`. -/
def row (r : ℕ) : Finset ℕ := Finset.Ico (u r) (u (r + 1))

/-- `N_r = |I_r|`. -/
def N (r : ℕ) : ℕ := u (r + 1) - u r

/-! ### Basic facts about the prefixes -/

lemma valsum_append (u v : List Bool) : valsum (u ++ v) = valsum u + valsum v := by
  simp [valsum]

lemma valsum_eq (w : List Bool) : valsum w = w.length + w.count true := by
  induction w with
  | nil => simp [valsum]
  | cons x w ih =>
    cases x <;> simp_all [valsum] <;> omega

lemma length_le_valsum (w : List Bool) : w.length ≤ valsum w := by
  rw [valsum_eq]; omega

lemma E_prefix {u v : List Bool} (h : u <+: v) (b : Bool) : E b u <+: E b v := by
  obtain ⟨t, rfl⟩ := h
  rw [E_append]; exact prefix_append _ _

lemma kp_prefix_succ (m : ℕ) : kp m <+: kp (m + 1) := by
  induction m with
  | zero => exact ⟨[true], rfl⟩
  | succ m ih => exact E_prefix ih false

lemma kp_prefix {m m' : ℕ} (h : m ≤ m') : kp m <+: kp m' := by
  induction h with
  | refl => exact prefix_refl _
  | step _ ih => exact ih.trans (kp_prefix_succ _)

lemma true_mem_kp (m : ℕ) : true ∈ kp m :=
  (kp_prefix (Nat.zero_le m)).subset (by simp [kp])

lemma length_kp (m : ℕ) : m + 2 ≤ (kp m).length := by
  induction m with
  | zero => simp [kp]
  | succ m ih =>
    rw [kp, length_E, valsum_eq]
    have := count_pos_iff.2 (true_mem_kp m)
    omega

lemma kpUntil_go (n f m : ℕ) :
    ∃ m', kpUntil.go n f (kp m) = kp m' ∧ (n ≤ (kp m').length ∨ m' = m + f) := by
  induction f generalizing m with
  | zero => exact ⟨m, rfl, Or.inr rfl⟩
  | succ f ih =>
    simp only [kpUntil.go]
    split_ifs with h
    · exact ⟨m, rfl, Or.inl h⟩
    · obtain ⟨m', h1, h2⟩ := ih (m + 1)
      refine ⟨m', h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · right; omega

lemma kpUntil_spec (n : ℕ) : ∃ m, kpUntil n = kp m ∧ n ≤ (kp m).length := by
  obtain ⟨m', h1, h2⟩ := kpUntil_go n n 0
  refine ⟨m', h1, ?_⟩
  rcases h2 with h2 | h2
  · exact h2
  · have := length_kp m'; omega

lemma take_of_prefix {u v : List Bool} (h : u <+: v) {x : ℕ} (hx : x ≤ u.length) :
    u.take x = v.take x := by
  obtain ⟨t, rfl⟩ := h
  rw [take_append_of_le_length hx]

/-- `pre x` is the first `x` letters of any long enough `kp m`. -/
lemma pre_eq {x m : ℕ} (hx : x ≤ (kp m).length) : pre x = (kp m).take x := by
  obtain ⟨m', h1, h2⟩ := kpUntil_spec x
  rw [pre, h1]
  rcases le_total m m' with h | h
  · exact (take_of_prefix (kp_prefix h) hx).symm
  · exact take_of_prefix (kp_prefix h) h2

lemma pre_eq' (x : ℕ) : pre x = (kp x).take x :=
  pre_eq (by have := length_kp x; omega)

lemma length_pre (x : ℕ) : (pre x).length = x := by
  rw [pre_eq', length_take]; have := length_kp x; omega

lemma pre_take {a b : ℕ} (h : a ≤ b) : pre a = (pre b).take a := by
  rw [pre_eq (m := b) (by have := length_kp b; omega), pre_eq' b, take_take, min_eq_left h]

lemma pre_succ (x : ℕ) : pre (x + 1) = pre x ++ [k x] := by
  have h1 := pre_take (Nat.le_succ x)
  have hl := length_pre (x + 1)
  conv_lhs => rw [← take_append_drop x (pre (x + 1))]
  rw [← h1]
  congr 1
  have : (pre (x + 1)).drop x = [(pre (x + 1))[x]'(by omega)] := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp at h2; subst h2; simp
  rw [this, k]
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl

/-- **Self-reading.** The run expansion of `K` (first colour 1) is `K`. -/
lemma E_pre (x : ℕ) : E false (pre x) = pre (P x) := by
  have hpre : E false (pre x) <+: kp (x + 1) := by
    rw [pre_eq', kp]
    exact E_prefix (take_prefix x _) false
  have hl : (E false (pre x)).length = P x := length_E _ _
  rw [prefix_iff_eq_take.1 hpre, hl]
  exact (pre_eq (by rw [← hl]; exact hpre.length_le)).symm

lemma val_pos (x : Bool) : 0 < val x := by cases x <;> simp

lemma P_succ (x : ℕ) : P (x + 1) = P x + val (k x) := by
  simp [P, pre_succ, valsum]

lemma P_zero : P 0 = 0 := by simp [P, pre, valsum]

lemma le_P (x : ℕ) : x ≤ P x := by
  have := length_le_valsum (pre x); rwa [length_pre] at this

lemma P_mono : Monotone P := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [P_succ]; omega

lemma le_P_iter (n x : ℕ) : x ≤ P^[n] x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact (le_P x).trans (ih _)

/-! ### Segments -/

lemma pre_append_seg {a b : ℕ} (h : a ≤ b) : pre a ++ seg a b = pre b := by
  rw [seg, pre_take h, take_append_drop]

lemma length_seg (a b : ℕ) : (seg a b).length = b - a := by
  simp [seg, length_pre]

lemma seg_append {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : seg a b ++ seg b c = seg a c := by
  have e1 := pre_append_seg h1
  have e2 := pre_append_seg h2
  have e3 := pre_append_seg (h1.trans h2)
  rw [← e1, append_assoc] at e2
  rw [← e3] at e2
  exact append_cancel_left e2

lemma seg_single (a : ℕ) : seg a (a + 1) = [k a] := by
  have := pre_append_seg (Nat.le_succ a)
  rw [pre_succ] at this
  exact append_cancel_left this

lemma seg_snoc {a b : ℕ} (h : a ≤ b) : seg a (b + 1) = seg a b ++ [k b] := by
  rw [← seg_append h (Nat.le_succ b), seg_single]

lemma seg_cons {a b : ℕ} (h : a < b) : seg a b = k a :: seg (a + 1) b := by
  rw [← seg_append (Nat.le_succ a) h, seg_single]; rfl

/-- **Self-reading, one run.** Cut `x` reads as the run `x` of colour `1 + (x mod 2)`. -/
lemma seg_run (x : ℕ) : seg (P x) (P (x + 1)) = replicate (val (k x)) x.bodd := by
  have h1 : pre (P (x + 1)) = pre (P x) ++ replicate (val (k x)) x.bodd := by
    rw [← E_pre, pre_succ, E_append, ← E_pre, length_pre]
    simp
  have h2 := pre_append_seg (P_mono (Nat.le_succ x))
  rw [h1] at h2
  exact append_cancel_left h2

lemma k_P (x : ℕ) : k (P x) = x.bodd := by
  have h := seg_run x
  have hlt : P x < P (x + 1) := by rw [P_succ]; cases k x <;> simp
  rw [seg_cons hlt] at h
  cases hk : k x <;> simp [hk] at h <;> exact h.1

lemma k_P_succ {x : ℕ} (hx : k x = true) : k (P x + 1) = x.bodd := by
  have h := seg_run x
  have hlt : P x + 1 < P (x + 1) := by rw [P_succ, hx]; simp
  rw [seg_cons (by omega), seg_cons hlt, hx] at h
  simp at h
  exact h.2.1

/-! ### Part 1.5: the support count at the critical depth -/

lemma u_succ (r : ℕ) : u (r + 1) = P (u r) := by
  simp [u, Function.iterate_succ_apply']

lemma P_two : P 2 = 3 := by decide

lemma u_lt_succ (r : ℕ) : u r < u (r + 1) := by
  rw [u_succ]
  have h2 : 2 ≤ u r := le_P_iter r 2
  have : P 2 + (u r - 2) ≤ P (u r) := by
    have hmono : ∀ d, P 2 + d ≤ P (2 + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have e1 := P_succ (2 + d)
        have e2 := val_pos (k (2 + d))
        rw [show 2 + (d + 1) = 2 + d + 1 by omega]
        omega
    have := hmono (u r - 2)
    rwa [show 2 + (u r - 2) = u r by omega] at this
  rw [P_two] at this
  omega

lemma N_pos (r : ℕ) : 0 < N r := by have := u_lt_succ r; simp [N]; omega

end OdometerDichotomy

end

section

namespace OdometerDichotomy

open List

/-! ### No 111 -/

lemma k_mem_seg {a i b : ℕ} (h1 : a ≤ i) (h2 : i < b) : k i ∈ seg a b := by
  rw [← seg_append h1 h2.le, seg_cons h2]; simp

lemma P_succ_le (c : ℕ) : P (c + 1) ≤ P c + 2 := by rw [P_succ]; cases k c <;> simp [val]

/-- The run containing position `j`. -/
lemma exists_run (j : ℕ) : ∃ c, P c ≤ j ∧ j < P (c + 1) := by
  have hex : ∃ c, j < P (c + 1) := ⟨j, by have := le_P (j + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | c
  · simp [P_zero]
  · have := Nat.find_min hex (show c < Nat.find hex by omega)
    omega

lemma k_run {c i : ℕ} (h1 : P c ≤ i) (h2 : i < P (c + 1)) : k i = c.bodd := by
  have := k_mem_seg h1 h2
  rw [seg_run] at this
  exact eq_of_mem_replicate this

/-- **No 111.** Among three consecutive letters of K there is a 2. -/
lemma no_111 (j : ℕ) : k j = true ∨ k (j + 1) = true ∨ k (j + 2) = true := by
  obtain ⟨c, h1, h2⟩ := exists_run j
  have hj := k_run h1 h2
  have h3 := P_succ_le c
  have hn : k (P (c + 1)) = !c.bodd := by rw [k_P]; simp [Nat.bodd_succ]
  by_cases h : j + 1 < P (c + 1)
  · have e : P (c + 1) = j + 2 := by omega
    rw [e] at hn
    cases hb : c.bodd <;> simp_all
  · have e : P (c + 1) = j + 1 := by omega
    rw [e] at hn
    cases hb : c.bodd <;> simp_all

lemma seg_snoc3 (a t : ℕ) :
    seg a (a + t + 3) = seg a (a + t) ++ [k (a + t), k (a + t + 1), k (a + t + 2)] := by
  rw [show a + t + 3 = a + t + 2 + 1 by omega, seg_snoc (by omega),
    show a + t + 2 = a + t + 1 + 1 by omega, seg_snoc (by omega), seg_snoc (by omega)]
  simp

/-- `t` consecutive letters of K contain at least `(t − 2)/3` twos. -/
lemma count_true_seg (a t : ℕ) : t ≤ 3 * (seg a (a + t)).count true + 2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 3 with h | h
    · omega
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show 3 + t' = t' + 3 by omega, ← add_assoc, seg_snoc3, count_append]
      have := ih t' (by omega)
      have h3 : 1 ≤ [k (a + t'), k (a + t' + 1), k (a + t' + 2)].count true := by
        rcases no_111 (a + t') with e | e | e <;> simp [count_cons, e] <;> split_ifs <;> omega
      omega

lemma P_eq_add {a b : ℕ} (h : a ≤ b) : P b = P a + valsum (seg a b) := by
  simp only [P]; rw [← pre_append_seg h, valsum_append]

end OdometerDichotomy

end

section

namespace OdometerDichotomy

namespace FC

open List

/-! ### Letters of K -/

/-- Expansion grows a factor of length `t` to at least `t + ⌊t/3⌋`. -/
lemma run_grow (a t : ℕ) : t + t / 3 ≤ P (a + t) - P a := by
  have e := P_eq_add (show a ≤ a + t by omega)
  have c := count_true_seg a t
  rw [valsum_eq, length_seg] at e; omega

end FC

end OdometerDichotomy

end
