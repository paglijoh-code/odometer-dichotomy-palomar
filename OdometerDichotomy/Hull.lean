module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Find
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.Dynamics.Ergodic.RadonNikodym
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import OdometerDichotomy.Kolakoski
public import OdometerDichotomy.Smooth

@[expose] public section

/-! # The space of two-sided smooth sequences -/

section

namespace OdometerDichotomy.TT

open List

/-! ### Shifts, run starts and the two-sided derivative -/

/-- The shift by `k`: `zsh k x z = x (z + k)`. -/
def _root_.OdometerDichotomy.zsh (k : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun z => x (z + k)

@[simp] lemma zsh_apply (k : ℤ) (x : ℤ → Bool) (z : ℤ) : zsh k x z = x (z + k) := rfl

lemma zsh_zsh (a b : ℤ) (x : ℤ → Bool) : zsh a (zsh b x) = zsh (a + b) x := by
  funext z; simp only [zsh_apply]; congr 1; ring

@[simp] lemma zsh_zero (x : ℤ → Bool) : zsh 0 x = x := by funext z; simp

/-- No three equal consecutive letters. -/
def NoTri (x : ℤ → Bool) : Prop := ∀ z, ¬ (x z = x (z + 1) ∧ x (z + 1) = x (z + 2))

lemma NoTri.zsh {x : ℤ → Bool} (hx : NoTri x) (k : ℤ) : NoTri (zsh k x) := by
  intro z h
  apply hx (z + k)
  simp only [zsh_apply] at h
  rw [show z + k + 1 = z + 1 + k by ring, show z + k + 2 = z + 2 + k by ring]
  exact h

/-- A run of `x` starts at `p`. -/
def IsRS (x : ℤ → Bool) (p : ℤ) : Prop := x (p - 1) ≠ x p

lemma isRS_zsh {x : ℤ → Bool} {k p : ℤ} : IsRS (zsh k x) p ↔ IsRS x (p + k) := by
  simp only [IsRS, zsh_apply]
  rw [show p - 1 + k = p + k - 1 by ring]

/-- The next run start after the run start `p`. -/
def nxt (x : ℤ → Bool) (p : ℤ) : ℤ := p + if x p = x (p + 1) then 2 else 1

/-- The run start before the run start `p`. -/
def prv (x : ℤ → Bool) (p : ℤ) : ℤ := p - if x (p - 2) = x (p - 1) then 2 else 1

lemma nxt_zsh (x : ℤ → Bool) (k p : ℤ) : nxt (zsh k x) p = nxt x (p + k) - k := by
  simp only [nxt, zsh_apply, show p + 1 + k = p + k + 1 by ring]
  split_ifs <;> ring

lemma prv_zsh (x : ℤ → Bool) (k p : ℤ) : prv (zsh k x) p = prv x (p + k) - k := by
  simp only [prv, zsh_apply, show p - 2 + k = p + k - 2 by ring,
    show p - 1 + k = p + k - 1 by ring]
  split_ifs <;> ring

section RunStarts

variable {x : ℤ → Bool} (hx : NoTri x)

include hx

lemma isRS_nxt {p : ℤ} : IsRS x (nxt x p) := by
  unfold nxt IsRS
  split_ifs with h
  · rw [show p + 2 - 1 = p + 1 by ring]
    intro h'
    exact hx p ⟨h, h'⟩
  · rw [show p + 1 - 1 = p by ring]; exact h

lemma isRS_prv {p : ℤ} : IsRS x (prv x p) := by
  unfold prv IsRS
  split_ifs with h
  · rw [show p - 2 - 1 = p - 3 by ring]
    intro h'
    exact hx (p - 3) ⟨by rw [show p - 3 + 1 = p - 2 by ring]; exact h',
      by rw [show p - 3 + 1 = p - 2 by ring, show p - 3 + 2 = p - 1 by ring]; exact h⟩
  · rw [show p - 1 - 1 = p - 2 by ring]; exact h

omit hx in
lemma prv_nxt {p : ℤ} (hp : IsRS x p) : prv x (nxt x p) = p := by
  by_cases h : x p = x (p + 1)
  · have e : nxt x p = p + 2 := by simp [nxt, h]
    rw [e]; unfold prv
    rw [ite_eq_left (by
      rw [show p + 2 - 2 = p by ring, show p + 2 - 1 = p + 1 by ring]; exact h)]
    ring
  · have e : nxt x p = p + 1 := by simp [nxt, h]
    rw [e]; unfold prv
    rw [ite_eq_right (by
      rw [show p + 1 - 2 = p - 1 by ring, show p + 1 - 1 = p by ring]; exact hp)]
    ring

omit hx in
lemma nxt_prv {p : ℤ} (hp : IsRS x p) : nxt x (prv x p) = p := by
  by_cases h : x (p - 2) = x (p - 1)
  · have e : prv x p = p - 2 := by simp [prv, h]
    rw [e]; unfold nxt
    rw [ite_eq_left (by rw [show p - 2 + 1 = p - 1 by ring]; exact h)]
    ring
  · have e : prv x p = p - 1 := by simp [prv, h]
    rw [e]; unfold nxt
    rw [ite_eq_right (by rw [show p - 1 + 1 = p by ring]; exact hp)]
    ring

end RunStarts

/-- The `k`-th run start, counted from `0` (meaningful when a run starts at `0`). -/
def rs (x : ℤ → Bool) (k : ℤ) : ℤ :=
  if 0 ≤ k then (nxt x)^[k.toNat] 0 else (prv x)^[(-k).toNat] 0

@[simp] lemma rs_zero (x : ℤ → Bool) : rs x 0 = 0 := by simp [rs]

lemma isRS_nxt_iterate {x : ℤ → Bool} (hx : NoTri x) {p : ℤ} (hp : IsRS x p) (n : ℕ) :
    IsRS x ((nxt x)^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact isRS_nxt hx

lemma isRS_prv_iterate {x : ℤ → Bool} (hx : NoTri x) {p : ℤ} (hp : IsRS x p) (n : ℕ) :
    IsRS x ((prv x)^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact isRS_prv hx

lemma isRS_rs {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) : IsRS x (rs x k) := by
  unfold rs; split_ifs
  · exact isRS_nxt_iterate hx h0 _
  · exact isRS_prv_iterate hx h0 _

lemma rs_succ {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    rs x (k + 1) = nxt x (rs x k) := by
  rcases le_or_gt 0 k with hk | hk
  · simp only [rs, hk, show (0 : ℤ) ≤ k + 1 by omega, ↓reduceIte]
    rw [show (k + 1).toNat = k.toNat + 1 by omega, Function.iterate_succ_apply']
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = m + 1 := ⟨(-k - 1).toNat, by omega⟩
    have e1 : rs x k = prv x ((prv x)^[m] 0) := by
      simp only [rs, show ¬ (0 : ℤ) ≤ k by omega, ↓reduceIte]
      rw [show (-k).toNat = m + 1 by omega, Function.iterate_succ_apply']
    have e2 : rs x (k + 1) = (prv x)^[m] 0 := by
      unfold rs
      split_ifs with h
      · have : m = 0 := by omega
        subst this
        simp [show (k + 1).toNat = 0 by omega]
      · rw [show (-(k + 1)).toNat = m by omega]
    rw [e1, e2, nxt_prv (isRS_prv_iterate hx h0 m)]

lemma rs_pred {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    rs x (k - 1) = prv x (rs x k) := by
  have := rs_succ hx h0 (k - 1)
  rw [sub_add_cancel] at this
  rw [this, prv_nxt (isRS_rs hx h0 _)]

lemma rs_shift {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (a k : ℤ) :
    rs (zsh (rs x a) x) k = rs x (a + k) - rs x a := by
  have hy : NoTri (zsh (rs x a) x) := hx.zsh _
  have hy0 : IsRS (zsh (rs x a) x) 0 := isRS_zsh.mpr (by simpa using isRS_rs hx h0 a)
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [rs_succ hy hy0, nxt_zsh, ih, sub_add_cancel, ← add_assoc, rs_succ hx h0]
  | pred k ih =>
      rw [rs_pred hy hy0, prv_zsh, ih, sub_add_cancel, add_sub_assoc', rs_pred hx h0]

/-- The two-sided run-length sequence, aligned at the run starting at `0`
(`true` = a run of length 2). -/
def Dz (x : ℤ → Bool) : ℤ → Bool := fun k => decide (x (rs x k) = x (rs x k + 1))

lemma Dz_shift {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (a : ℤ) :
    Dz (zsh (rs x a) x) = zsh a (Dz x) := by
  funext k
  simp only [Dz, zsh_apply, rs_shift hx h0]
  rw [sub_add_cancel, show rs x (a + k) - rs x a + 1 + rs x a = rs x (a + k) + 1 by ring,
    add_comm a k]

lemma rs_succ_eq {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    rs x (k + 1) = rs x k + (val (Dz x k) : ℤ) := by
  rw [rs_succ hx h0, nxt, Dz]
  by_cases h : x (rs x k) = x (rs x k + 1) <;> simp [h, val]

lemma rs_lt_succ {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    rs x k < rs x (k + 1) := by
  rw [rs_succ_eq hx h0]; have : 0 < val (Dz x k) := by cases Dz x k <;> simp [val]
  omega

lemma rs_nonneg {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) : 0 ≤ rs x n := by
  induction n with
  | zero => simp
  | succ n ih => have := rs_lt_succ hx h0 n; push_cast; omega

lemma letter_rs_succ {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) :
    x (rs x (k + 1)) = !x (rs x k) := by
  have hrs := isRS_rs hx h0 (k + 1)
  unfold IsRS at hrs
  have : x (rs x (k + 1) - 1) = x (rs x k) := by
    rw [rs_succ_eq hx h0]
    unfold Dz
    by_cases h : x (rs x k) = x (rs x k + 1)
    · simp only [h, decide_true, val_true]
      rw [show rs x k + ((2 : ℕ) : ℤ) - 1 = rs x k + 1 by push_cast; ring]
    · simp only [h, decide_false, val_false]
      rw [show rs x k + ((1 : ℕ) : ℤ) - 1 = rs x k by push_cast; ring]
  rw [this] at hrs
  cases h1 : x (rs x (k + 1)) <;> cases h2 : x (rs x k) <;> simp_all

lemma letter_rs {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) :
    x (rs x n) = (x 0 ^^ n.bodd) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, letter_rs_succ hx h0, ih,
        Nat.bodd_succ]
      cases x 0 <;> cases n.bodd <;> rfl

/-! ### Words read from a sequence -/

/-- The word of length `n` read from position `a`. -/
def _root_.OdometerDichotomy.wd (x : ℤ → Bool) (a : ℤ) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x (a + i)

@[simp] lemma length_wd (x : ℤ → Bool) (a : ℤ) (n : ℕ) : (wd x a n).length = n := by
  simp [wd]

lemma wd_succ (x : ℤ → Bool) (a : ℤ) (n : ℕ) : wd x a (n + 1) = wd x a n ++ [x (a + n)] := by
  rw [wd, wd, List.ofFn_succ_last]; simp

lemma wd_add (x : ℤ → Bool) (a : ℤ) (m n : ℕ) :
    wd x a (m + n) = wd x a m ++ wd x (a + m) n := by
  induction n with
  | zero => simp [wd]
  | succ n ih =>
      rw [← add_assoc, wd_succ, ih, wd_succ, append_assoc]
      congr 3; push_cast; ring_nf

lemma wd_zsh (x : ℤ → Bool) (k a : ℤ) (n : ℕ) : wd (zsh k x) a n = wd x (a + k) n := by
  simp only [wd, zsh_apply]
  congr 1; funext i; congr 1; ring

@[simp] lemma wd_zero (x : ℤ → Bool) (a : ℤ) : wd x a 0 = [] := by simp [wd]

lemma wd_one (x : ℤ → Bool) (a : ℤ) : wd x a 1 = [x a] := by
  simp [wd]

/-- Between consecutive run starts the letters repeat. -/
lemma wd_run (x : ℤ → Bool) (k : ℤ) :
    wd x (rs x k) (val (Dz x k)) = replicate (val (Dz x k)) (x (rs x k)) := by
  unfold Dz
  by_cases h : x (rs x k) = x (rs x k + 1)
  · simp only [h, decide_true, val_true]
    rw [show (2 : ℕ) = 1 + 1 from rfl, wd_succ, wd_one]
    simp [h]
  · simp only [h, decide_false, val_false, wd_one, replicate_one]

/-- The word over the first `n` runs is the expansion of the first `n` run lengths. -/
lemma wd_rs {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) :
    wd x 0 (rs x n).toNat = E (x 0) (wd (Dz x) 0 n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hn := rs_nonneg hx h0 n
      have e : (rs x ((n + 1 : ℕ) : ℤ)).toNat = (rs x n).toNat + val (Dz x n) := by
        rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, rs_succ_eq hx h0]; omega
      rw [e, wd_add, ih, wd_succ, E_append, length_wd,
        show (0 : ℤ) + ((rs x n).toNat : ℤ) = rs x n by omega, wd_run, letter_rs hx h0]
      simp [E, zero_add]

/-! ### Smooth sequences -/

/-- The space `X` of two-sided smooth sequences over `{1, 2}`: every finite factor is smooth. The paper says instead
that all the sequences `x, Δx, Δ²x, …` exist and have letters 1 and 2 only, which is the same condition. -/
def _root_.OdometerDichotomy.Xs : Set (ℤ → Bool) := {x | ∀ (a : ℤ) (n : ℕ), Smooth (wd x a n)}

lemma zsh_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) (k : ℤ) : zsh k x ∈ Xs := fun a n => by
  rw [wd_zsh]; exact hx _ _

lemma noTri_of_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) : NoTri x := by
  rintro z ⟨h1, h2⟩
  have hs := hx z 3
  have e : wd x z 3 = [x z, x (z + 1), x (z + 2)] := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, wd_succ, wd_succ, wd_one]
    norm_num
  rw [e, ← h2, ← h1] at hs
  have := hs 0 3 (by cases x z <;> decide)
  omega

lemma getLast?_E_ne (b : Bool) (v : List Bool) :
    (E b v).getLast? ≠ some (b ^^ v.length.bodd) := by
  induction v using List.reverseRecOn with
  | nil => simp [E]
  | append_singleton v y _ =>
      rw [E_append]
      have hy : 0 < val y := by cases y <;> simp [val]
      have hne : E (b ^^ v.length.bodd) [y] ≠ [] := by
        simp only [E, append_nil, ne_eq, replicate_eq_nil_iff]; omega
      rw [getLast?_append_of_ne_nil _ hne]
      simp only [E, append_nil, getLast?_replicate, length_append, length_singleton,
        Nat.bodd_succ]
      rw [ite_eq_right (by omega)]
      cases b <;> cases v.length.bodd <;> simp

/-- The factor around the first `n` runs, with one letter on each side, has derivative equal
to the first `n` run lengths. -/
lemma Dw_wd {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) (n : ℕ) :
    Dw (wd x (-1) ((rs x n).toNat + 2)) = wd (Dz x) 0 n := by
  set v := wd (Dz x) 0 n with hv
  have hw : wd x (-1) ((rs x n).toNat + 2) =
      (!x 0) :: (E (x 0) v ++ [x 0 ^^ v.length.bodd]) := by
    rw [show (rs x n).toNat + 2 = 1 + ((rs x n).toNat + 1) by ring, wd_add, wd_one, wd_succ,
      show (-1 : ℤ) + ((1 : ℕ) : ℤ) = 0 by norm_num, wd_rs hx h0, length_wd,
      show (0 : ℤ) + ((rs x n).toNat : ℤ) = rs x n by have := rs_nonneg hx h0 n; omega,
      letter_rs hx h0]
    have : x (-1) = !x 0 := by
      have := h0; unfold IsRS at this; simp only [zero_sub] at this
      cases h : x 0 <;> simp_all
    simp [this, hv]
  have hrl : rl (E (x 0) v ++ [x 0 ^^ v.length.bodd]) = v.map val ++ [1] := by
    rw [DB.rl_snoc, ite_eq_right (getLast?_E_ne _ _), DB.rl_E]
  have hhead : (E (x 0) v ++ [x 0 ^^ v.length.bodd]).head? ≠ some (!x 0) := by
    rcases v with _ | ⟨y, v⟩
    · simp [E]
    · rw [head?_append_of_ne_nil]
      · exact DB.head?_E _ _
      · have : 0 < val y := by cases y <;> simp [val]
        obtain ⟨n, hn⟩ : ∃ n, val y = n + 1 := ⟨val y - 1, by omega⟩
        simp [E, hn, replicate_succ]
  rw [hw, Dw, DB.rl_cons, ite_eq_right hhead, hrl]
  simp only [d1, head?_cons, ↓reduceIte, tail_cons, dl, getLast?_append,
    getLast?_singleton, Option.some_or]
  simp only [dropLast_concat, map_map]
  conv_rhs => rw [← map_id v]
  congr 1; funext c; cases c <;> rfl

lemma smooth_Dw {w : List Bool} (h : Smooth w) : Smooth (Dw w) := fun k => by
  have := h (k + 1); rwa [Function.iterate_succ_apply] at this

/-- **The derivative of a smooth sequence is smooth** (the paper's §1). -/
theorem Dz_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) (h0 : IsRS x 0) : Dz x ∈ Xs := by
  intro a n
  have hT := (noTri_of_mem_Xs hx)
  set y := zsh (rs x a) x
  have hy : NoTri y := hT.zsh _
  have hy0 : IsRS y 0 := isRS_zsh.mpr (by simpa using isRS_rs hT h0 a)
  have e : wd (Dz x) a n = wd (Dz y) 0 n := by
    rw [Dz_shift hT h0, wd_zsh, zero_add]
  rw [e, ← Dw_wd hy hy0]
  exact smooth_Dw ((zsh_mem_Xs hx _) _ _)

/-! ### Blocks -/

/-- The run starts at `0`. -/
def Bs : Set (ℤ → Bool) := {x | x (-1) ≠ x 0}

lemma mem_Bs_iff {x : ℤ → Bool} : x ∈ Bs ↔ IsRS x 0 := by
  simp [Bs, IsRS]

/-- The level-`j` block starts at `0`. -/
def Aset : ℕ → Set (ℤ → Bool)
  | 0 => Set.univ
  | j + 1 => Bs ∩ Dz ⁻¹' Aset j

/-! ### Measurability -/

open MeasureTheory Set

open scoped ENNReal

lemma measurable_two {β : Type*} [MeasurableSpace β] (φ : Bool × Bool → β) (p q : ℤ) :
    Measurable fun x : ℤ → Bool => φ (x p, x q) :=
  (measurable_of_countable φ).comp ((measurable_pi_apply p).prodMk (measurable_pi_apply q))

lemma measurable_at {β : Type*} [MeasurableSpace β] {F : ℤ → (ℤ → Bool) → β}
    (hF : ∀ p, Measurable (F p)) {g : (ℤ → Bool) → ℤ} (hg : Measurable g) :
    Measurable fun x => F (g x) x := by
  have : Measurable fun q : (ℤ → Bool) × ℤ => F q.2 q.1 :=
    measurable_from_prod_countable_left fun p => hF p
  exact this.comp (measurable_id.prodMk hg)

lemma measurable_zsh (k : ℤ) : Measurable (zsh k) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

lemma measurable_rs (k : ℤ) : Measurable fun x => rs x k := by
  have hn : ∀ n : ℕ, Measurable fun x => (nxt x)^[n] 0 := fun n => by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
        simp_rw [Function.iterate_succ_apply']
        exact measurable_at (F := fun p x => nxt x p)
          (fun p => measurable_two (fun q => p + if q.1 = q.2 then 2 else 1) p (p + 1)) ih
  have hp : ∀ n : ℕ, Measurable fun x => (prv x)^[n] 0 := fun n => by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
        simp_rw [Function.iterate_succ_apply']
        exact measurable_at (F := fun p x => prv x p)
          (fun p => measurable_two (fun q => p - if q.1 = q.2 then 2 else 1) (p - 2) (p - 1)) ih
  unfold rs; split_ifs
  · exact hn _
  · exact hp _

lemma measurable_Dz : Measurable Dz :=
  measurable_pi_iff.mpr fun k =>
    measurable_at (F := fun p x => decide (x p = x (p + 1)))
      (fun p => measurable_two (fun q => decide (q.1 = q.2)) p (p + 1)) (measurable_rs k)

lemma measurableSet_wd (a : ℤ) (n : ℕ) (P : List Bool → Prop) :
    MeasurableSet {x : ℤ → Bool | P (wd x a n)} := by
  have hm : Measurable fun x : ℤ → Bool => fun i : Fin n => x (a + i) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact hm (Set.to_countable {g : Fin n → Bool | P (List.ofFn g)}).measurableSet

lemma measurableSet_Xs : MeasurableSet Xs := by
  have : Xs = ⋂ a : ℤ, ⋂ n : ℕ, {x | Smooth (wd x a n)} := by ext; simp [Xs]
  rw [this]
  exact .iInter fun a => .iInter fun n => measurableSet_wd a n _

lemma measurableSet_two (P : Bool → Bool → Prop) (p q : ℤ) :
    MeasurableSet {x : ℤ → Bool | P (x p) (x q)} :=
  measurable_two id p q (Set.to_countable {r : Bool × Bool | P r.1 r.2}).measurableSet

lemma measurableSet_Bs : MeasurableSet Bs := measurableSet_two (· ≠ ·) (-1) 0

lemma measurableSet_Aset (j : ℕ) : MeasurableSet (Aset j) := by
  induction j with
  | zero => exact MeasurableSet.univ
  | succ j ih => exact measurableSet_Bs.inter (measurable_Dz ih)

/-! ### Invariant measures and the Palm chain -/

/-- The shift-invariant probability measures carried by `X`. -/
def _root_.OdometerDichotomy.MX : Set (Measure (ℤ → Bool)) :=
  {μ | IsProbabilityMeasure μ ∧ MeasurePreserving (zsh 1) μ μ ∧ μ Xsᶜ = 0}

/-- The frequency `μ[2]` of the letter `2` (`true`). -/
noncomputable def freq (μ : Measure (ℤ → Bool)) : ℝ := μ.real {x | x 0 = true}

/-- The Palm derivative: the normalised run-start measure pushed forward by `Dz`. -/
noncomputable def Palm (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  (μ Bs)⁻¹ • (μ.restrict Bs).map Dz

lemma Palm_apply (μ : Measure (ℤ → Bool)) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    Palm μ S = (μ Bs)⁻¹ * μ (Bs ∩ Dz ⁻¹' S) := by
  rw [Palm, smul_apply, Measure.map_apply measurable_Dz hS,
    Measure.restrict_apply (measurable_Dz hS), inter_comm, smul_eq_mul]

lemma zsh_one_iterate (n : ℕ) : (zsh 1)^[n] = zsh n := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
      rw [Function.iterate_succ', ih]; funext x; simp only [Function.comp_apply, zsh_zsh]
      congr 1; push_cast; ring

section MX

variable {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX)

include hμ

lemma _root_.OdometerDichotomy.MX.prob : IsProbabilityMeasure μ := hμ.1

lemma _root_.OdometerDichotomy.MX.preimage {n : ℕ} {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    μ (zsh n ⁻¹' S) = μ S := by
  rw [← zsh_one_iterate]; exact (hμ.2.1.iterate n).measure_preimage hS.nullMeasurableSet

lemma _root_.OdometerDichotomy.MX.null_of_subset {S : Set (ℤ → Bool)} (h : S ∩ Xs = ∅) : μ S = 0 := by
  refine measure_mono_null (fun x hx => ?_) hμ.2.2
  intro hX; exact (Set.eq_empty_iff_forall_notMem.mp h) x ⟨hx, hX⟩

/-- Kac at level one: `μ(B) + μ(B ∩ {x₀ = x₁}) = 1`. -/
lemma _root_.OdometerDichotomy.MX.kac : μ Bs + μ (Bs ∩ {x | x 0 = x 1}) = 1 := by
  have := MX.prob hμ
  have hC : MeasurableSet {x : ℤ → Bool | x 0 = x 1} := measurableSet_two (· = ·) 0 1
  have e1 : μ {x : ℤ → Bool | x 0 = x 1} = μ Bsᶜ := by
    rw [← MX.preimage hμ (n := 1) measurableSet_Bs.compl]
    congr 1; ext x; simp [Bs]
  have e2 : μ (Bs ∩ {x | x 0 = x 1}) = μ {x : ℤ → Bool | x 0 = x 1} := by
    have h := measure_inter_add_sdiff (μ := μ) {x : ℤ → Bool | x 0 = x 1} measurableSet_Bs
    rw [MX.null_of_subset hμ (S := {x : ℤ → Bool | x 0 = x 1} \ Bs), add_zero, inter_comm] at h
    · exact h
    ext x
    simp only [mem_inter_iff, mem_sdiff, Set.mem_ofPred_eq, Bs, ne_eq, not_not,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact noTri_of_mem_Xs h2 (-1) ⟨h1.2, by norm_num; exact h1.1⟩
  rw [e2, e1, measure_add_measure_compl measurableSet_Bs, measure_univ]

lemma _root_.OdometerDichotomy.MX.Bs_pos : μ Bs ≠ 0 := by
  intro h
  have := MX.kac hμ
  rw [h, zero_add, measure_mono_null inter_subset_left h] at this
  exact zero_ne_one this

omit hμ in
lemma Dz_preimage_zero : Dz ⁻¹' {y | y 0 = true} = {x : ℤ → Bool | x 0 = x 1} := by
  ext x; simp [Dz]

/-- **Kac's identity** `μ(B) (1 + μ₁[2]) = 1`. -/
theorem _root_.OdometerDichotomy.MX.kac_real : μ.real Bs * (1 + freq (Palm μ)) = 1 := by
  have := MX.prob hμ
  have hC : MeasurableSet {y : ℤ → Bool | y 0 = true} :=
    measurableSet_two (fun a _ => a = true) 0 0
  have hk : μ.real Bs + μ.real (Bs ∩ {x | x 0 = x 1}) = 1 := by
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), MX.kac hμ,
      ENNReal.toReal_one]
  rw [freq, measureReal_def (Palm μ), Palm_apply μ hC, Dz_preimage_zero, ENNReal.toReal_mul,
    ENNReal.toReal_inv, mul_add, mul_one, ← mul_assoc, ← measureReal_def,
    mul_inv_cancel₀ (show μ.real Bs ≠ 0 by
      rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hμ, measure_ne_top _ _⟩),
    one_mul,
    ← measureReal_def]
  exact hk

/-- The first-return map to the run starts preserves `μ` on run starts. -/
lemma _root_.OdometerDichotomy.MX.first_return {U : Set (ℤ → Bool)} (hU : MeasurableSet U) (hUB : U ⊆ Bs) :
    μ ((Bs ∩ {x | x 0 ≠ x 1} ∩ zsh 1 ⁻¹' U) ∪ ({x | x 0 = x 1} ∩ zsh 2 ⁻¹' U)) = μ U := by
  have hD : MeasurableSet {y : ℤ → Bool | y (-2) = y (-1)} := measurableSet_two (· = ·) (-2) (-1)
  have e1 : Bs ∩ {x | x 0 ≠ x 1} ∩ zsh 1 ⁻¹' U =
      zsh ((1 : ℕ) : ℤ) ⁻¹' (U \ {y | y (-2) = y (-1)}) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_sdiff, Set.mem_ofPred_eq, Bs, Nat.cast_one]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h3, by simpa using h1⟩
    · rintro ⟨h3, h4⟩
      have h5 := hUB h3
      simp only [Bs, Set.mem_ofPred_eq, zsh_apply] at h5
      norm_num at h5
      exact ⟨⟨by simpa using h4, h5⟩, h3⟩
  have e2 : {x | x 0 = x 1} ∩ zsh 2 ⁻¹' U = zsh ((2 : ℕ) : ℤ) ⁻¹' (U ∩ {y | y (-2) = y (-1)}) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, zsh_apply, Nat.cast_ofNat]
    norm_num; tauto
  have hdisj : Disjoint (Bs ∩ {x | x 0 ≠ x 1} ∩ zsh 1 ⁻¹' U) ({x | x 0 = x 1} ∩ zsh 2 ⁻¹' U) :=
    Set.disjoint_left.mpr fun x h1 h2 => h1.1.2 h2.1
  rw [measure_union hdisj ((measurableSet_two (· = ·) 0 1).inter (measurable_zsh 2 hU)), e1, e2,
    MX.preimage hμ (hU.diff hD), MX.preimage hμ (hU.inter hD), add_comm,
    measure_inter_add_sdiff _ hD]

omit hμ in
lemma rs_one {x : ℤ → Bool} (hx : NoTri x) (h0 : IsRS x 0) :
    rs x 1 = if x 0 = x 1 then 2 else 1 := by
  have := rs_succ hx h0 0
  simp only [zero_add, rs_zero] at this
  rw [this, nxt]; simp

/-- The Palm derivative of a measure in `M(X)` is in `M(X)`. -/
theorem _root_.OdometerDichotomy.MX.palm_mem : Palm μ ∈ MX := by
  have := MX.prob hμ
  have hB0 := MX.Bs_pos hμ
  refine ⟨⟨?_⟩, ⟨measurable_zsh 1, Measure.ext fun S hS => ?_⟩, ?_⟩
  · rw [Palm_apply μ MeasurableSet.univ, preimage_univ, inter_univ,
      ENNReal.inv_mul_cancel hB0 (measure_ne_top _ _)]
  · rw [Measure.map_apply (measurable_zsh 1) hS, Palm_apply μ (measurable_zsh 1 hS),
      Palm_apply μ hS]
    congr 1
    have hU : MeasurableSet (Bs ∩ Dz ⁻¹' S) := measurableSet_Bs.inter (measurable_Dz hS)
    rw [← MX.first_return hμ hU inter_subset_left, ← measure_inter_conull (t := Xs) hμ.2.2,
      ← measure_inter_conull (s := _ ∪ _) (t := Xs) hμ.2.2]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_union, mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hB, hS'⟩, hX⟩
      have hT := noTri_of_mem_Xs hX
      have h0 := mem_Bs_iff.mp hB
      have hsh := Dz_shift hT h0 1
      have h1 := isRS_rs hT h0 1
      rw [rs_one hT h0] at hsh h1
      refine ⟨?_, hX⟩
      by_cases h : x 0 = x 1
      · simp only [h, ↓reduceIte] at hsh h1
        refine Or.inr ⟨h, mem_Bs_iff.mpr (isRS_zsh.mpr (by simpa using h1)), ?_⟩
        rw [hsh]; exact hS'
      · simp only [h, ↓reduceIte] at hsh h1
        refine Or.inl ⟨⟨hB, h⟩, mem_Bs_iff.mpr (isRS_zsh.mpr (by simpa using h1)), ?_⟩
        rw [hsh]; exact hS'
    · rintro ⟨h | h, hX⟩
      · obtain ⟨⟨hB, h01⟩, -, hS'⟩ := h
        have hT := noTri_of_mem_Xs hX
        have h0 := mem_Bs_iff.mp hB
        have hsh := Dz_shift hT h0 1
        rw [rs_one hT h0] at hsh
        simp only [h01, ↓reduceIte] at hsh
        exact ⟨⟨hB, by rw [← hsh]; exact hS'⟩, hX⟩
      · obtain ⟨h01, -, hS'⟩ := h
        have hT := noTri_of_mem_Xs hX
        have hB : x ∈ Bs := fun h' => hT (-1) ⟨h', by norm_num; exact h01⟩
        have h0 := mem_Bs_iff.mp hB
        have hsh := Dz_shift hT h0 1
        rw [rs_one hT h0] at hsh
        simp only [h01, ↓reduceIte] at hsh
        exact ⟨⟨hB, by rw [← hsh]; exact hS'⟩, hX⟩
  · rw [Palm_apply μ measurableSet_Xs.compl, MX.null_of_subset hμ (S := Bs ∩ Dz ⁻¹' Xsᶜ), mul_zero]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro h hX
    exact h.2 (Dz_mem_Xs hX (mem_Bs_iff.mp h.1))

lemma _root_.OdometerDichotomy.MX.Aset_succ (j : ℕ) : μ.real (Aset (j + 1)) = μ.real Bs * (Palm μ).real (Aset j) := by
  have := MX.prob hμ
  rw [measureReal_def (Palm μ), Palm_apply μ (measurableSet_Aset j), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, mul_inv_cancel_left₀]
  · rfl
  · rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hμ, measure_ne_top _ _⟩

end MX

lemma _root_.OdometerDichotomy.MX.iterate_palm {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) (i : ℕ) : Palm^[i] μ ∈ MX := by
  induction i with
  | zero => exact hμ
  | succ i ih => rw [Function.iterate_succ_apply']; exact MX.palm_mem ih

/-- `μ(A_j) = Π_{i<j} μ_i(B)`. -/
theorem _root_.OdometerDichotomy.MX.Aset_real {μ : Measure (ℤ → Bool)} (hμ : μ ∈ MX) (j : ℕ) :
    μ.real (Aset j) = ∏ i ∈ Finset.range j, (Palm^[i] μ).real Bs := by
  induction j generalizing μ with
  | zero =>
      have := MX.prob hμ
      simp [Aset]
  | succ j ih =>
      rw [MX.Aset_succ hμ, ih (MX.palm_mem hμ), Finset.prod_range_succ', mul_comm]
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id]

end OdometerDichotomy.TT

end

section

namespace OdometerDichotomy

namespace OM

open List TT Set

/-! ### The hull -/

lemma continuous_eval_at {g : (ℤ → Bool) → ℤ} (hg : Continuous g) :
    Continuous fun x : ℤ → Bool => x (g x) := by
  have : Continuous fun q : (ℤ → Bool) × ℤ => q.1 q.2 :=
    continuous_prod_of_discrete_right.2 fun p => continuous_apply p
  exact this.comp (continuous_id.prodMk hg)

lemma continuous_rs (k : ℤ) : Continuous fun x => rs x k := by
  have c2 : ∀ φ : Bool × Bool → ℤ, Continuous φ := fun _ => continuous_of_discreteTopology
  have hn : ∀ n : ℕ, Continuous fun x => (nxt x)^[n] 0 := fun n => by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
        simp_rw [Function.iterate_succ_apply']
        exact ih.add ((c2 fun q => if q.1 = q.2 then 2 else 1).comp
          ((continuous_eval_at ih).prodMk (continuous_eval_at (ih.add continuous_const))))
  have hp : ∀ n : ℕ, Continuous fun x => (prv x)^[n] 0 := fun n => by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
        simp_rw [Function.iterate_succ_apply']
        exact ih.sub ((c2 fun q => if q.1 = q.2 then 2 else 1).comp
          ((continuous_eval_at (ih.sub continuous_const)).prodMk
            (continuous_eval_at (ih.sub continuous_const))))
  unfold rs; split_ifs
  · exact hn _
  · exact hp _

/-- `D` is continuous. -/
theorem continuous_Dz : Continuous Dz :=
  continuous_pi fun k =>
    (continuous_of_discreteTopology (f := fun q : Bool × Bool => decide (q.1 = q.2))).comp
      ((continuous_eval_at (continuous_rs k)).prodMk
        (continuous_eval_at ((continuous_rs k).add continuous_const)))

lemma continuous_zsh (k : ℤ) : Continuous (zsh k) := continuous_pi fun _ => continuous_apply _

lemma isClopen_Bs : IsClopen Bs := by
  have : Bs = {x : ℤ → Bool | (fun q : Bool × Bool => q.1 ≠ q.2) (x (-1), x 0)} := rfl
  rw [this]
  exact (isClopen_discrete {q : Bool × Bool | q.1 ≠ q.2}).preimage
    ((continuous_apply (-1 : ℤ)).prodMk (continuous_apply (0 : ℤ)))

/-- The exchange `C` of the letters 1 and 2. -/
def _root_.OdometerDichotomy.cpl (x : ℤ → Bool) : ℤ → Bool := fun z => !x z

lemma cpl_cpl (x : ℤ → Bool) : cpl (cpl x) = x := by funext z; simp [cpl]

lemma continuous_cpl : Continuous cpl :=
  continuous_pi fun z => (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply z)

lemma cpl_zsh (m : ℤ) (x : ℤ → Bool) : cpl (zsh m x) = zsh m (cpl x) := rfl

end OM

end OdometerDichotomy

end

section

namespace OdometerDichotomy

namespace OM

open List TT Set MeasureTheory

lemma Dz_cpl (x : ℤ → Bool) : Dz (cpl x) = Dz x := by
  have hn : nxt (cpl x) = nxt x := by funext p; simp [nxt, cpl]
  have hp : prv (cpl x) = prv x := by funext p; simp [prv, cpl]
  have hr : rs (cpl x) = rs x := by funext k; simp only [rs, hn, hp]
  funext k; refine decide_eq_decide.2 ?_; rw [hr]; simp [cpl]

end OM

end OdometerDichotomy

end
