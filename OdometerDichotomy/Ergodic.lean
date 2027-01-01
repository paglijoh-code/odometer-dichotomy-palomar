module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

/-! # Birkhoff's theorem, mean convergence and the ergodic decomposition -/

section

open MeasureTheory Filter Topology Set

namespace Ergodic

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → α} {g : α → ℝ}

/-- Points whose Birkhoff averages exceed some rational `c > b` infinitely often. -/
private def exceed (f : α → α) (g : α → ℝ) (b : ℝ) : Set α :=
  {x | ∃ c : ℚ, b < c ∧ ∃ᶠ n : ℕ in atTop, (c : ℝ) * n < birkhoffSum f g n x}

private lemma exceed_invariant (f : α → α) (g : α → ℝ) (b : ℝ) :
    f ⁻¹' exceed f g b = exceed f g b := by
  ext x
  have key : ∀ (c c' : ℝ) (d : ℝ), c' < c → ∀ᶠ n : ℕ in atTop, c' * n + d ≤ c * n := by
    intro c c' d h
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (d / (c - c'))]
      with n hn
    rw [div_le_iff₀ (sub_pos.2 h)] at hn; linarith
  constructor
  · rintro ⟨c, hbc, hc⟩
    obtain ⟨c', h1, h2⟩ := exists_rat_btwn hbc
    refine ⟨c', h1, ?_⟩
    have : ∃ᶠ n : ℕ in atTop, (c' : ℝ) * (n + 1 : ℕ) < birkhoffSum f g (n + 1) x := by
      refine (hc.and_eventually (key c c' (c' - g x) h2)).mono fun n ⟨h3, h4⟩ => ?_
      rw [birkhoffSum_succ', Pi.add_apply, Function.comp_apply]; push_cast; linarith
    exact (tendsto_add_atTop_nat 1).frequently this
  · rintro ⟨c, hbc, hc⟩
    obtain ⟨c', h1, h2⟩ := exists_rat_btwn hbc
    refine ⟨c', h1, ?_⟩
    have : ∃ᶠ n : ℕ in atTop, (c : ℝ) * (n + 1 : ℕ) < birkhoffSum f g (n + 1) x := by
      rw [frequently_atTop] at hc ⊢
      intro a
      obtain ⟨m, hm, h⟩ := hc (a + 1)
      exact ⟨m - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
    refine (this.and_eventually (key c c' (g x - c) h2)).mono fun n ⟨h3, h4⟩ => ?_
    rw [birkhoffSum_succ', Pi.add_apply, Function.comp_apply] at h3; push_cast at h3; linarith

variable [IsProbabilityMeasure μ]

/-- Almost surely the Birkhoff averages are eventually at most `b`, for every `b > ∫ g`. -/
private lemma ae_not_exceed (hf : Ergodic f μ) (hg : Integrable g μ) {b : ℝ}
    (hb : ∫ x, g x ∂μ < b) : ∀ᵐ x ∂μ, x ∉ exceed f g b := by
  have hm : NullMeasurableSet (exceed f g b) μ := by
    have e : exceed f g b = ⋃ c : ℚ, ⋃ _ : b < c, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ _ : N ≤ n,
        {x | (c : ℝ) * n < birkhoffSum f g n x} := by
      ext x; simp [exceed, frequently_atTop]
    rw [e]
    refine .iUnion fun c => .iUnion fun _ => .iInter fun N => .iUnion fun n => .iUnion fun _ => ?_
    exact nullMeasurableSet_lt aemeasurable_const
      (integrable_birkhoffSum hf.toMeasurePreserving hg).aemeasurable
  rcases hf.ae_empty_or_univ hm (by rw [exceed_invariant]) with h | h
  · filter_upwards [h] with x hx hx'
    exact hx.1 hx'
  · exfalso
    have hsub : exceed f g b ⊆ {x | 0 < birkhoffSumSup f (g - fun _ => b) x} := by
      rintro x ⟨c, hbc, hc⟩
      obtain ⟨n, hn1, hn⟩ := (hc.and_eventually (eventually_ge_atTop 0)).exists
      rw [Set.mem_ofPred_eq, birkhoffSumSup, lt_iSup_iff]
      refine ⟨n, ?_⟩
      have h2 : birkhoffSum f (g - fun _ => b) n x = birkhoffSum f g n x - n * b := by
        simp [birkhoffSum, Finset.sum_sub_distrib]
      rw [h2]
      have h3 : b * n ≤ c * n := mul_le_mul_of_nonneg_right hbc.le (Nat.cast_nonneg n)
      exact_mod_cast (by linarith : (0 : ℝ) < birkhoffSum f g n x - n * b)
    have h1 := setIntegral_birkhoffSumSup_nonneg μ hf.toMeasurePreserving
      (hg.sub (integrable_const b))
    have h2 : ({x | 0 < birkhoffSumSup f (g - fun _ => b) x} : Set α) =ᵐ[μ] univ :=
      eventuallyEqSet_univ.2 (mem_of_superset (eventuallyEqSet_univ.1 h) hsub)
    rw [setIntegral_congr_set h2, setIntegral_univ, integral_sub' hg (integrable_const b)] at h1
    simp at h1; linarith

/-- **Birkhoff's pointwise ergodic theorem**, for ergodic maps: the Birkhoff averages of an
integrable function converge almost everywhere to its integral. -/
theorem ae_tendsto_birkhoffAverage (hf : Ergodic f μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ f g n x) atTop (𝓝 (∫ y, g y ∂μ)) := by
  have h1 : ∀ᵐ x ∂μ, ∀ q : ℚ, ∫ y, g y ∂μ < q → x ∉ exceed f g q :=
    ae_all_iff.2 fun q => by
      by_cases h : ∫ y, g y ∂μ < q
      · filter_upwards [ae_not_exceed hf hg h] with x hx _ using hx
      · exact .of_forall fun x h' => absurd h' h
  have h2 : ∀ᵐ x ∂μ, ∀ q : ℚ, ∫ y, (-g) y ∂μ < q → x ∉ exceed f (-g) q :=
    ae_all_iff.2 fun q => by
      by_cases h : ∫ y, (-g) y ∂μ < q
      · filter_upwards [ae_not_exceed hf hg.neg h] with x hx _ using hx
      · exact .of_forall fun x h' => absurd h' h
  -- a one-sided bound from the exceedance sets
  have key : ∀ (u : α → ℝ) (x : α), (∀ q : ℚ, ∫ y, u y ∂μ < q → x ∉ exceed f u q) →
      ∀ b, ∫ y, u y ∂μ < b → ∀ᶠ n in atTop, birkhoffAverage ℝ f u n x < b := by
    intro u x h b hb
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hq2
    have h3 : ¬ ∃ᶠ n : ℕ in atTop, (c : ℝ) * n < birkhoffSum f u n x := fun h4 =>
      h q hq1 ⟨c, hc1, h4⟩
    rw [not_frequently] at h3
    filter_upwards [h3, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine lt_of_le_of_lt ?_ hc2
    rw [birkhoffAverage, smul_eq_mul, inv_mul_le_iff₀ hn']
    linarith [not_lt.1 hn]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => key g x hx1 b hb⟩
  have := key (-g) x hx2 (-a) (by simpa [integral_neg] using ha)
  filter_upwards [this] with n hn
  have h4 : birkhoffAverage ℝ f (-g) n x = -birkhoffAverage ℝ f g n x := by
    simp [birkhoffAverage, birkhoffSum]
  rw [h4] at hn; linarith

end Ergodic

end

section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace Ergodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X}

/-- The Birkhoff averages of the Koopman operator on `L²` are the Birkhoff averages of the
function. -/
theorem _root_.MeasureTheory.MeasurePreserving.coeFn_birkhoffAverage_toLp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → X} (hmp : MeasurePreserving f μ μ)
    {g : X → ℝ} (hg : MemLp g 2 μ) (N : ℕ) :
    ((birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ f hmp).toContinuousLinearMap _root_.id N
      (hg.toLp g) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] birkhoffAverage ℝ f g N := by
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Lp.compMeasurePreservingₗᵢ ℝ f hmp).toContinuousLinearMap
  have hit : ∀ n : ℕ, (U^[n] (hg.toLp g) : X → ℝ) =ᵐ[μ] g ∘ f^[n] := by
    intro n
    induction n with
    | zero => simpa using hg.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ]
      have h1 := Lp.coeFn_compMeasurePreserving (U^[n] (hg.toLp g)) hmp
      exact h1.trans (hmp.quasiMeasurePreserving.ae_eq_comp ih)
  have hs : ∀ N : ℕ, ((∑ n ∈ Finset.range N, U^[n] (hg.toLp g) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x => ∑ n ∈ Finset.range N, g (f^[n] x) := by
    intro N
    induction N with
    | zero => simpa using! Lp.coeFn_zero ℝ 2 μ
    | succ N ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range N, U^[n] (hg.toLp g))
        (U^[N] (hg.toLp g)), ih, hit N] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_range_succ]; rfl
  have : birkhoffAverage ℝ U _root_.id N (hg.toLp g) =
      (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, U^[n] (hg.toLp g) := rfl
  change ((birkhoffAverage ℝ U _root_.id N (hg.toLp g) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] _
  rw [this]
  filter_upwards [Lp.coeFn_smul (N : ℝ)⁻¹ (∑ n ∈ Finset.range N, U^[n] (hg.toLp g)), hs N]
    with x h1 h2
  rw [h1, Pi.smul_apply, h2]; rfl

end Ergodic

end

section

open MeasureTheory Filter Topology ProbabilityTheory Set

open MeasurableSpace (invariants invariants_le measurableSet_invariants)

namespace MeasureTheory

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {f : X → X}

omit mX in
lemma abs_birkhoffAverage_le {g : X → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) (N : ℕ) (x : X) :
    |birkhoffAverage ℝ f g N x| ≤ C := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using h0
  · rw [inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ ∑ k ∈ Finset.range N, |g (f^[k] x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, C := Finset.sum_le_sum fun k _ => hC _
      _ = N * C := by simp

lemma measurable_birkhoffAverage (hf : Measurable f) {g : X → ℝ} (hg : Measurable g) (N : ℕ) :
    Measurable (birkhoffAverage ℝ f g N) := by
  have : birkhoffAverage ℝ f g N = fun x => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (f^[k] x) := rfl
  rw [this]
  exact (Finset.measurable_fun_sum _ fun k _ => hg.comp (hf.iterate k)).const_mul _

/-- The integral of a bounded function over an invariant set is that of its Birkhoff averages. -/
lemma MeasurePreserving.setIntegral_birkhoffAverage [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {B : Set X} (hB : MeasurableSet B) (hfB : f ⁻¹' B = B) {N : ℕ} (hN : N ≠ 0) :
    ∫ x in B, birkhoffAverage ℝ f g N x ∂μ = ∫ x in B, g x ∂μ := by
  have hr : MeasurePreserving f (μ.restrict B) (μ.restrict B) := by
    have := hf.restrict_preimage hB; rwa [hfB] at this
  have hgi : Integrable g (μ.restrict B) :=
    .of_bound hg.aestronglyMeasurable C (.of_forall hC)
  have h1 : ∀ n, ∫ x in B, g (f^[n] x) ∂μ = ∫ x in B, g x ∂μ := fun n => by
    have hm := hr.iterate n
    conv_rhs => rw [← hm.map_eq]
    rw [integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable]
  have hi : ∀ n, Integrable (fun x => g (f^[n] x)) (μ.restrict B) := fun n =>
    (hr.iterate n).integrable_comp_of_integrable hgi
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun n _ => hi n]
  simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Along a subsequence, the Birkhoff averages of a bounded function converge almost everywhere to
a function measurable with respect to the invariant sets. -/
theorem MeasurePreserving.exists_seq_tendsto_birkhoffAverage [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∃ (ns : ℕ → ℕ) (h : X → ℝ), StrictMono ns ∧ Measurable[invariants f] h ∧ (∀ x, |h x| ≤ C) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => birkhoffAverage ℝ f g (ns k) x) atTop (𝓝 (h x)) := by
  classical
  have hg2 : MemLp g 2 μ := .of_bound hg.aestronglyMeasurable C (.of_forall hC)
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Lp.compMeasurePreservingₗᵢ ℝ f hf).toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hlim := U.tendsto_birkhoffAverage_orthogonalProjection hU (hg2.toLp g)
  obtain ⟨ns, hns, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  set A : ℕ → X → ℝ := fun k => birkhoffAverage ℝ f g (ns k)
  have hA : ∀ k, Measurable (A k) := fun k => measurable_birkhoffAverage hf.measurable hg _
  set E : Set X := {x | ∃ l, Tendsto (fun k => A k x) atTop (𝓝 l)}
  have hE : MeasurableSet E := measurableSet_exists_tendsto hA
  -- the averages at `x` and at `f x` have the same limits
  have hsh : ∀ x l, Tendsto (fun k => A k (f x)) atTop (𝓝 l) ↔
      Tendsto (fun k => A k x) atTop (𝓝 l) := by
    intro x l
    have h0 : Tendsto (fun N => birkhoffAverage ℝ f g N (f x) - birkhoffAverage ℝ f g N x)
        atTop (𝓝 0) := by
      refine tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ ?_
      rw [isBounded_iff_forall_norm_le]
      exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC _⟩
    have h0 := h0.comp hns.tendsto_atTop
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [A] using h.sub h0
    · simpa [A] using h.add h0
  have hC0 : ∀ x : X, 0 ≤ C := fun x => (abs_nonneg _).trans (hC x)
  let h : X → ℝ := fun x => if hx : x ∈ E then hx.choose else 0
  have hlimh : ∀ x ∈ E, Tendsto (fun k => A k x) atTop (𝓝 (h x)) := fun x hx => by
    have : h x = hx.choose := dite_eq_left hx
    rw [this]; exact hx.choose_spec
  have hm : Measurable h := by
    have : ∀ x, Tendsto (fun k => E.indicator (A k) x) atTop (𝓝 (h x)) := fun x => by
      by_cases hx : x ∈ E
      · simpa [indicator_of_mem hx] using hlimh x hx
      · have : h x = 0 := dite_eq_right hx
        simp [indicator_of_notMem hx, this]
    exact measurable_of_tendsto_metrizable (fun k => (hA k).indicator hE) (tendsto_pi_nhds.2 this)
  have hinv : ∀ x, h (f x) = h x := fun x => by
    have hEx : f x ∈ E ↔ x ∈ E := exists_congr fun l => hsh x l
    by_cases hx : x ∈ E
    · exact tendsto_nhds_unique ((hsh x _).1 (hlimh _ (hEx.2 hx))) (hlimh x hx)
    · have a : h x = 0 := dite_eq_right hx
      have b : h (f x) = 0 := dite_eq_right fun h' => hx (hEx.1 h')
      rw [a, b]
  refine ⟨ns, h, hns, ?_, fun x => ?_, ?_⟩
  · refine MeasurableSpace.measurable_invariants_dom.2 ⟨hm, fun s _ => ?_⟩
    ext x; simp [hinv x]
  · by_cases hx : x ∈ E
    · exact le_of_tendsto (hlimh x hx).abs (.of_forall fun k => abs_birkhoffAverage_le hC _ x)
    · have : h x = 0 := dite_eq_right hx
      rw [this, abs_zero]; exact hC0 x
  · filter_upwards [h1, ae_all_iff.2 fun k => hf.coeFn_birkhoffAverage_toLp hg2 (ns k)] with x a b
    refine hlimh x ⟨_, a.congr fun k => ?_⟩
    exact b k

/-- A function measurable with respect to `m` is constant for almost every conditional law
given `m`. -/
theorem ae_ae_eq_condExpKernel {X : Type*} {m mX : MeasurableSpace X} [StandardBorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hm : m ≤ mX)
    {h : X → ℝ} (hh : Measurable[m] h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂condExpKernel μ m ω, h x = h ω := by
  have hh' : Measurable h := hh.mono hm le_rfl
  have hC2 : ∀ x, |h x ^ 2| ≤ C ^ 2 := fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have i1 : Integrable h μ := .of_bound hh'.aestronglyMeasurable C (.of_forall hC)
  have i2 : Integrable (fun x => h x ^ 2) μ :=
    .of_bound (hh'.pow_const 2).aestronglyMeasurable (C ^ 2) (.of_forall hC2)
  have e1 := condExp_ae_eq_integral_condExpKernel hm i1
  have e2 := condExp_ae_eq_integral_condExpKernel hm i2
  rw [condExp_of_stronglyMeasurable hm hh.stronglyMeasurable i1] at e1
  rw [condExp_of_stronglyMeasurable hm (hh.pow_const 2).stronglyMeasurable i2] at e2
  filter_upwards [e1, e2] with ω h1 h2
  have j1 : Integrable h (condExpKernel μ m ω) :=
    .of_bound hh'.aestronglyMeasurable C (.of_forall hC)
  have j2 : Integrable (fun x => h x ^ 2) (condExpKernel μ m ω) :=
    .of_bound (hh'.pow_const 2).aestronglyMeasurable (C ^ 2) (.of_forall hC2)
  have hz : ∫ x, (h x - h ω) ^ 2 ∂condExpKernel μ m ω = 0 := by
    have : ∀ x, (h x - h ω) ^ 2 = h x ^ 2 - 2 * h ω * h x + h ω ^ 2 := fun x => by ring
    simp_rw [this]
    have a1 := integral_add (j2.sub (j1.const_mul (2 * h ω))) (integrable_const (h ω ^ 2))
    have a2 := integral_sub j2 (j1.const_mul (2 * h ω))
    simp only [Pi.sub_apply] at a1
    rw [a1, a2, integral_const_mul, ← h1, ← h2]
    simp; ring
  have j3 : Integrable (fun x => (h x - h ω) ^ 2) (condExpKernel μ m ω) := by
    refine .of_bound ((hh'.sub_const _).pow_const 2).aestronglyMeasurable ((C + C) ^ 2)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC x) (hC ω))) 2
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) j3).1 hz] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

variable [StandardBorelSpace X]

/-- Almost every conditional law given the invariant sets is invariant. -/
theorem MeasurePreserving.ae_measurePreserving_condExpKernel [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) :
    ∀ᵐ ω ∂μ, MeasurePreserving f (condExpKernel μ (invariants f) ω)
      (condExpKernel μ (invariants f) ω) := by
  have hm := invariants_le f
  have key : ∀ s, MeasurableSet s → ∀ᵐ ω ∂μ, condExpKernel μ (invariants f) ω (f ⁻¹' s) =
      condExpKernel μ (invariants f) ω s := by
    intro s hs
    have h0 : μ⟦f ⁻¹' s | invariants f⟧ =ᵐ[μ] μ⟦s | invariants f⟧ := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm
        ((integrable_const (1 : ℝ)).indicator (hf.measurable hs))
        (fun _ _ _ => integrable_condExp.integrableOn) (fun B hB _ => ?_)
        stronglyMeasurable_condExp.aestronglyMeasurable).symm
      obtain ⟨hB', hfB⟩ := measurableSet_invariants.1 hB
      rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hs) hB]
      rw [setIntegral_indicator hs, setIntegral_indicator (hf.measurable hs)]
      simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
      have : B ∩ f ⁻¹' s = f ⁻¹' (B ∩ s) := by rw [preimage_inter, hfB]
      rw [this, measureReal_def, measureReal_def, hf.measure_preimage (hB'.inter hs).nullMeasurableSet]
    filter_upwards [condExpKernel_ae_eq_condExp hm (hf.measurable hs),
      condExpKernel_ae_eq_condExp hm hs, h0] with ω h1 h2 h3
    rw [← measureReal_eq_measureReal_iff, h1, h2, h3]
  have hc := countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet (α := X))
  have hg := generateFrom_generateSetAlgebra_eq (𝒜 := MeasurableSpace.countableGeneratingSet X)
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hg
  have hs : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet X),
      MeasurableSet s := fun s h => by
    have := MeasurableSpace.measurableSet_generateFrom h; rwa [hg] at this
  filter_upwards [(ae_ball_iff hc).2 fun s h => key s (hs s h)] with ω hω
  refine ⟨hf.measurable, ?_⟩
  refine ext_of_generate_finite _ hg.symm
    (fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht)
    (fun s h => ?_) ?_
  · rw [Measure.map_apply hf.measurable (hs s h)]; exact hω s h
  · rw [Measure.map_apply hf.measurable .univ, preimage_univ]

/-- **Ergodic decomposition.** Almost every conditional law given the invariant sets is
ergodic. -/
theorem MeasurePreserving.ae_ergodic_condExpKernel [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) :
    ∀ᵐ ω ∂μ, Ergodic f (condExpKernel μ (invariants f) ω) := by
  have hm := invariants_le f
  have hc := countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet (α := X))
  have hg := generateFrom_generateSetAlgebra_eq (𝒜 := MeasurableSpace.countableGeneratingSet X)
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hg
  have hs : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet X),
      MeasurableSet s := fun s h => by
    have := MeasurableSpace.measurableSet_generateFrom h; rwa [hg] at this
  have hpi : IsPiSystem (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)) :=
    fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  -- for each set of the algebra, the averages converge to a constant for almost every law
  have key : ∀ s, MeasurableSet s → ∀ᵐ ω ∂μ, ∃ (ns : ℕ → ℕ) (c : ℝ), StrictMono ns ∧
      ∀ᵐ x ∂condExpKernel μ (invariants f) ω,
        Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 c) := by
    intro s hs
    obtain ⟨ns, h, h1, h2, h3, h4⟩ := hf.exists_seq_tendsto_birkhoffAverage
      (g := s.indicator 1) (measurable_one.indicator hs) (C := 1) (fun x => by
        by_cases hx : x ∈ s <;> simp [hx])
    have h5 : ∀ᵐ ω ∂μ, ∀ᵐ x ∂condExpKernel μ (invariants f) ω,
        Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 (h x)) := by
      rw [← condExpKernel_comp_trim (μ := μ) hm] at h4
      exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp h4)
    filter_upwards [ae_ae_eq_condExpKernel hm h2 h3, h5] with ω a b
    exact ⟨ns, h ω, h1, by filter_upwards [a, b] with x a b; rwa [a] at b⟩
  filter_upwards [(ae_ball_iff hc).2 fun s h => key s (hs s h),
    hf.ae_measurePreserving_condExpKernel] with ω hω hinv
  set ν := condExpKernel μ (invariants f) ω with hν
  refine .of_preimage_eq hinv fun B hB hfB => ?_
  -- `B` is independent of every set of the algebra
  have ind : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet X),
      ν (s ∩ B) = (ν B • ν) s := by
    intro s h
    obtain ⟨ns, c, hns, hl⟩ := hω s h
    have hmi : Measurable (s.indicator (1 : X → ℝ)) := measurable_one.indicator (hs s h)
    have hb : ∀ x, |s.indicator (1 : X → ℝ) x| ≤ 1 := fun x => by by_cases hx : x ∈ s <;> simp [hx]
    have lim : ∀ D, MeasurableSet D → f ⁻¹' D = D → ν.real (s ∩ D) = c * ν.real D := by
      intro D hD hfD
      have t1 : Tendsto (fun k => ∫ x in D, birkhoffAverage ℝ f (s.indicator 1) (ns k) x ∂ν)
          atTop (𝓝 (∫ _x in D, c ∂ν)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => (measurable_birkhoffAverage hf.measurable hmi _).aestronglyMeasurable)
          (integrable_const _) (fun k => .of_forall fun x => abs_birkhoffAverage_le hb _ x)
          (ae_restrict_of_ae hl)
      have t2 : ∀ᶠ k in atTop, ∫ x in D, birkhoffAverage ℝ f (s.indicator 1) (ns k) x ∂ν =
          ν.real (s ∩ D) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [hinv.setIntegral_birkhoffAverage hmi hb hD hfD (by have := hns.le_apply (x := k); omega),
          integral_indicator_one (hs s h), measureReal_restrict_apply (hs s h)]
      have := tendsto_nhds_unique (t1.congr' t2) tendsto_const_nhds
      rw [← this]; simp [mul_comm]
    have e1 := lim B hB hfB
    have e2 := lim univ .univ rfl
    simp only [inter_univ, probReal_univ, mul_one] at e2
    rw [← e2] at e1
    rw [smul_apply, smul_eq_mul, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul, mul_comm]
    exact e1
  have all : ν.restrict B = ν B • ν := by
    refine ext_of_generate_finite _ hg.symm hpi (fun s h => ?_) ?_
    · rw [Measure.restrict_apply (hs s h)]; exact ind s h
    · simp
  have := congrArg (fun m : Measure X => m Bᶜ) all
  simp only [Measure.restrict_apply hB.compl, compl_inter_self, measure_empty, smul_apply,
    smul_eq_mul, zero_eq_mul] at this
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases this with h | h
  · exact .inl (ae_eq_empty.2 h)
  · exact .inr (ae_eq_univ.2 h)

/-- `μ` is the average of its ergodic components. -/
theorem bind_condExpKernel_invariants [IsFiniteMeasure μ] (f : X → X) :
    μ.bind (fun ω => condExpKernel μ (invariants f) ω) = μ := by
  refine Measure.ext fun s hs => ?_
  have hm := invariants_le f
  have := congrArg (fun m : Measure X => m s) (condExpKernel_comp_trim (μ := μ) hm)
  rw [Measure.bind_apply hs ((condExpKernel μ (invariants f)).measurable.mono hm le_rfl).aemeasurable]
  conv_rhs => rw [← this]
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact (lintegral_trim hm (Kernel.measurable_coe _ hs)).symm

omit [StandardBorelSpace X] in
/-- An invariant law whose Birkhoff averages of the indicator of `s` converge to a constant gives
`s` that constant as mass. -/
private lemma measureReal_eq_of_tendsto_birkhoffAverage {ν : Measure X} [IsProbabilityMeasure ν]
    (hinv : MeasurePreserving f ν ν) {s : Set X} (hs : MeasurableSet s) {ns : ℕ → ℕ}
    (hns : StrictMono ns) {h : X → ℝ} {c : ℝ}
    (hl : ∀ᵐ x ∂ν, Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 (h x)))
    (hc : ∀ᵐ x ∂ν, h x = c) : ν.real s = c := by
  have hmi : Measurable (s.indicator (1 : X → ℝ)) := measurable_one.indicator hs
  have hb : ∀ x, |s.indicator (1 : X → ℝ) x| ≤ 1 := fun x => by by_cases hx : x ∈ s <;> simp [hx]
  have t1 : Tendsto (fun k => ∫ x, birkhoffAverage ℝ f (s.indicator 1) (ns k) x ∂ν)
      atTop (𝓝 (∫ _x, c ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (measurable_birkhoffAverage hinv.measurable hmi _).aestronglyMeasurable)
      (integrable_const _) (fun k => .of_forall fun x => abs_birkhoffAverage_le hb _ x)
      (by filter_upwards [hl, hc] with x a b; rwa [b] at a)
  have t2 : ∀ᶠ k in atTop, ∫ x, birkhoffAverage ℝ f (s.indicator 1) (ns k) x ∂ν = ν.real s := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have := hinv.setIntegral_birkhoffAverage hmi hb .univ rfl (N := ns k)
      (by have := hns.le_apply (x := k); omega)
    rwa [setIntegral_univ, setIntegral_univ, integral_indicator_one hs] at this
  have := tendsto_nhds_unique (t1.congr' t2) tendsto_const_nhds
  rw [← this]; simp

/-- **Uniqueness of the ergodic decomposition.** If `μ` is an average of ergodic laws `κ a`, then for
almost every `a` the ergodic component of `μ` at `κ a`-almost every point is `κ a`. -/
theorem MeasurePreserving.ae_condExpKernel_eq_of_ergodic {α : Type*} [MeasurableSpace α]
    {π : Measure α} [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ) {κ : Kernel α X}
    [IsMarkovKernel κ] (hμ : π.bind κ = μ) (he : ∀ᵐ a ∂π, Ergodic f (κ a)) :
    ∀ᵐ a ∂π, ∀ᵐ x ∂κ a, condExpKernel μ (invariants f) x = κ a := by
  have hm := invariants_le f
  have hc := countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet (α := X))
  have hg := generateFrom_generateSetAlgebra_eq (𝒜 := MeasurableSpace.countableGeneratingSet X)
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hg
  have hs : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet X),
      MeasurableSet s := fun s h => by
    have := MeasurableSpace.measurableSet_generateFrom h; rwa [hg] at this
  have hpi : IsPiSystem (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)) :=
    fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  have key : ∀ s, MeasurableSet s → ∀ᵐ a ∂π, ∀ᵐ x ∂κ a,
      (condExpKernel μ (invariants f) x).real s = (κ a).real s := by
    intro s hs
    obtain ⟨ns, h, h1, h2, h3, h4⟩ := hf.exists_seq_tendsto_birkhoffAverage
      (g := s.indicator 1) (measurable_one.indicator hs) (C := 1) (fun x => by
        by_cases hx : x ∈ s <;> simp [hx])
    have h5 : ∀ᵐ ω ∂μ, ∀ᵐ x ∂condExpKernel μ (invariants f) ω,
        Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 (h x)) := by
      have h4 := h4
      rw [← condExpKernel_comp_trim (μ := μ) hm] at h4
      exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp h4)
    have h6 : ∀ᵐ ω ∂μ, (condExpKernel μ (invariants f) ω).real s = h ω := by
      filter_upwards [ae_ae_eq_condExpKernel hm h2 h3, h5,
        hf.ae_measurePreserving_condExpKernel] with ω a b c
      exact measureReal_eq_of_tendsto_birkhoffAverage c hs h1 b a
    have h4' : ∀ᵐ x ∂(π.bind κ),
        Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 (h x)) := by
      rwa [hμ]
    have h6' : ∀ᵐ x ∂(π.bind κ), (condExpKernel μ (invariants f) x).real s = h x := by rwa [hμ]
    filter_upwards [he, Measure.ae_ae_of_ae_comp h4', Measure.ae_ae_of_ae_comp h6'] with a e1 e2 e3
    obtain ⟨c, hc⟩ := e1.quasiErgodic.ae_eq_const_of_ae_eq_comp (g := h) (h2.mono hm le_rfl)
      (MeasurableSpace.comp_eq_of_measurable_invariants h2)
    have hc' := measureReal_eq_of_tendsto_birkhoffAverage e1.toMeasurePreserving hs h1 e2 hc
    filter_upwards [e3, hc] with x a b
    rw [a, b, hc']; rfl
  filter_upwards [(ae_ball_iff hc).2 fun s h => key s (hs s h)] with a ha
  filter_upwards [(ae_ball_iff hc).2 ha] with x hx
  refine ext_of_generate_finite _ hg.symm hpi (fun s h => ?_) (by simp)
  exact (measureReal_eq_measureReal_iff).1 (hx s h)

/-- A property of almost every ergodic component of `μ` holds for almost every law of any
decomposition of `μ` into ergodic laws. -/
theorem MeasurePreserving.ae_of_ae_condExpKernel {α : Type*} [MeasurableSpace α]
    {π : Measure α} [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ) {κ : Kernel α X}
    [IsMarkovKernel κ] (hμ : π.bind κ = μ) (he : ∀ᵐ a ∂π, Ergodic f (κ a)) {p : Measure X → Prop}
    (hp : ∀ᵐ x ∂μ, p (condExpKernel μ (invariants f) x)) : ∀ᵐ a ∂π, p (κ a) := by
  have h1 : ∀ᵐ a ∂π, ∀ᵐ x ∂κ a, p (condExpKernel μ (invariants f) x) := by
    have h2 : ∀ᵐ x ∂(π.bind κ), p (condExpKernel μ (invariants f) x) := by rwa [hμ]
    exact Measure.ae_ae_of_ae_comp h2
  filter_upwards [h1, hf.ae_condExpKernel_eq_of_ergodic hμ he] with a h2 h3
  obtain ⟨x, hx, hx'⟩ := (h2.and h3).exists
  rwa [hx'] at hx

end MeasureTheory

end

section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace MeasureTheory

namespace NaturalExtension

variable {X : Type*} {T : X → X} {ρ : X → ℝ}

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The product is metrizable. -/
instance metrizableSpace_int : TopologicalSpace.MetrizableSpace (ℤ → X) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

end NaturalExtension

end MeasureTheory

end

section

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SymbolicDynamics.TwoSided

variable {α : Type*}

/-- The `n` letters of a two-sided sequence starting at position `a`. -/
def seg (a : ℤ) (n : ℕ) (x : ℤ → α) : Fin n → α := fun i => x (a + i)

/-- The cylinder of sequences that read the word `w` from position `a` on. -/
def segCylinder (a : ℤ) {n : ℕ} (w : Fin n → α) : Set (ℤ → α) := seg a n ⁻¹' {w}

/-- Membership in a cylinder, letter by letter. -/
lemma mem_segCylinder {a : ℤ} {n : ℕ} {w : Fin n → α} {x : ℤ → α} :
    x ∈ segCylinder a w ↔ ∀ i : Fin n, x (a + i) = w i := by
  simp [segCylinder, seg, funext_iff]

/-- The letters `k, …, k + m - 1` of a word of length `n`. -/
def subword {m n : ℕ} (k : ℕ) (h : k + m ≤ n) (w : Fin n → α) : Fin m → α :=
  fun i => w ⟨k + i, by omega⟩

/-- A centred window lies inside every larger centred window. -/
lemma subword_seg {m N : ℕ} (h : m ≤ N) (x : ℤ → α) :
    subword (N - m) (by omega) (seg (-N) (2 * N) x) = seg (-m) (2 * m) x := by
  funext i
  simp only [subword, seg]
  congr 1
  push_cast
  omega

/-- Sets determined by a finite centred window. -/
def windowSets (α : Type*) : Set (Set (ℤ → α)) :=
  {S | ∃ (n : ℕ) (T : Set (Fin (2 * n) → α)), S = seg (-n) (2 * n) ⁻¹' T}

/-- Sets determined by a finite centred window form a π-system. -/
lemma isPiSystem_windowSets : IsPiSystem (windowSets α) := by
  rintro _ ⟨m, T, rfl⟩ _ ⟨n, U, rfl⟩ _
  refine ⟨max m n, subword (max m n - m) (by omega) ⁻¹' T ∩
    subword (max m n - n) (by omega) ⁻¹' U, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage]
  rw [subword_seg (le_max_left m n), subword_seg (le_max_right m n)]

variable [MeasurableSpace α]

/-- Windows depend measurably on the sequence. -/
lemma measurable_seg (a : ℤ) (n : ℕ) : Measurable (seg a n : (ℤ → α) → Fin n → α) :=
  Measurable.of_eval fun i => measurable_pi_apply (a + i)

variable [Fintype α] [MeasurableSingletonClass α]

/-- Every set determined by a window is measurable. -/
lemma measurableSet_seg_preimage (a : ℤ) {n : ℕ} (T : Set (Fin n → α)) :
    MeasurableSet (seg a n ⁻¹' T) :=
  measurable_seg a n T.toFinite.measurableSet

/-- Cylinders are measurable. -/
lemma measurableSet_segCylinder (a : ℤ) {n : ℕ} (w : Fin n → α) :
    MeasurableSet (segCylinder a w) :=
  measurableSet_seg_preimage a _

/-- The product σ-algebra is generated by sets determined by finite centred windows. -/
lemma pi_eq_generateFrom_windowSets :
    (MeasurableSpace.pi : MeasurableSpace (ℤ → α)) =
      MeasurableSpace.generateFrom (windowSets α) := by
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨z, A, -, rfl⟩
    refine ⟨z.natAbs + 1, {w | w ⟨(z + (z.natAbs + 1 : ℕ)).toNat, by omega⟩ ∈ A}, ?_⟩
    ext x
    simp only [mem_preimage, mem_ofPred_eq, seg]
    have : -((z.natAbs + 1 : ℕ) : ℤ) + (((z + (z.natAbs + 1 : ℕ)).toNat : ℕ) : ℤ) = z := by
      omega
    rw [this]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, T, rfl⟩
    exact measurableSet_seg_preimage _ T

/-- The measure of a set determined by a window is the sum of its cylinder weights. -/
lemma measure_seg_preimage (μ : Measure (ℤ → α)) (a : ℤ) {n : ℕ} (T : Set (Fin n → α)) :
    μ (seg a n ⁻¹' T) = ∑ w ∈ T.toFinite.toFinset, μ (segCylinder a w) := by
  have : seg a n ⁻¹' T = ⋃ w ∈ T.toFinite.toFinset, segCylinder a w := by
    ext x; simp [segCylinder]
  rw [this, measure_biUnion_finset]
  · intro v _ w _ hvw
    exact Disjoint.preimage _ (disjoint_singleton.mpr hvw)
  · intro w _; exact measurableSet_segCylinder a w

/-- Two finite measures on a finite-alphabet two-sided sequence space are equal as soon as they
agree on every cylinder. -/
theorem ext_of_segCylinder {μ ν : Measure (ℤ → α)} [IsFiniteMeasure μ]
    (h : ∀ (a : ℤ) (n : ℕ) (w : Fin n → α), μ (segCylinder a w) = ν (segCylinder a w)) :
    μ = ν := by
  refine ext_of_generate_finite _ pi_eq_generateFrom_windowSets isPiSystem_windowSets ?_ ?_
  · rintro _ ⟨n, T, rfl⟩
    simp only [measure_seg_preimage, h]
  · have := h 0 0 Fin.elim0
    have e : segCylinder 0 (Fin.elim0 : Fin 0 → α) = univ := by
      ext x; simp [mem_segCylinder]
    rwa [e] at this

/-! ### The natural extension -/

section NatExt

open scoped NNReal ENNReal

variable [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [BorelSpace α] in
/-- Cylinders are clopen. -/
lemma isClopen_segCylinder (a : ℤ) {n : ℕ} (w : Fin n → α) : IsClopen (segCylinder a w) := by
  have hc : Continuous (seg a n : (ℤ → α) → Fin n → α) :=
    continuous_pi fun i => continuous_apply (a + i)
  exact (isClopen_discrete {w}).preimage hc

end NatExt

/-! ### Weak convergence and cylinders -/

section Weak

variable [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]

/-- On a finite-alphabet two-sided sequence space, weak convergence of probability measures is
convergence of every cylinder weight. -/
theorem tendsto_iff_forall_segCylinder {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (ℤ → α)} {μ : ProbabilityMeasure (ℤ → α)} :
    Tendsto μs L (𝓝 μ) ↔ ∀ (a : ℤ) (n : ℕ) (w : Fin n → α),
      Tendsto (fun i => μs i (segCylinder a w)) L (𝓝 (μ (segCylinder a w))) := by
  refine ⟨fun h a n w =>
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h (isClopen_segCylinder a w),
    fun h => tendsto_nhds_of_unique_mapClusterPt fun ν hν => ?_⟩
  obtain ⟨U, hU, hUν⟩ := mapClusterPt_iff_ultrafilter.mp hν
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_segCylinder fun a n w => ?_
  have h1 :=
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hUν (isClopen_segCylinder a w)
  have h2 := (h a n w).mono_left hU
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, tendsto_nhds_unique h1 h2]

end Weak

end SymbolicDynamics.TwoSided

end
