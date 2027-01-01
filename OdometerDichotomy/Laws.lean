module

public import OdometerDichotomy.Cocycles
public import OdometerDichotomy.Derivative
public import OdometerDichotomy.Ergodic
public import OdometerDichotomy.Hull
public import OdometerDichotomy.Lifts

@[expose] public section

/-! # Ergodic laws, the exchange of letters and mass -/

section

namespace OdometerDichotomy

namespace DZ

namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology ProbabilityTheory

open scoped ENNReal

variable {t : ℝ} {ξ : ℤ → Measure (ℤ → Bool)} {w : ℤ → ℝ}

lemma cpl_MX {μ : Measure (ℤ → Bool)} (h : μ ∈ MX) : μ.map cpl ∈ MX := by
  have := MX.prob h
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_cpl'.aemeasurable).2 inferInstance,
    mp_cpl h.2.1, ?_⟩
  rw [Measure.map_apply measurable_cpl' measurableSet_Xs.compl]
  exact measure_mono_null (fun x (hx : cpl x ∉ Xs) => fun h' => hx (cpl_mem_Xs h')) h.2.2

lemma cpl_mem_Bs {x : ℤ → Bool} : cpl x ∈ Bs ↔ x ∈ Bs := by
  simp [Bs, cpl]

lemma palm_cpl {μ : Measure (ℤ → Bool)} (h : μ ∈ MX) : Palm (μ.map cpl) = Palm μ := by
  refine Measure.ext fun S hS => ?_
  have e : cpl ⁻¹' Bs = Bs := Set.ext fun x => cpl_mem_Bs
  rw [Palm_apply _ hS, Palm_apply _ hS, Measure.map_apply measurable_cpl' measurableSet_Bs, e,
    Measure.map_apply measurable_cpl' (measurableSet_Bs.inter (measurable_Dz hS)), preimage_inter, e]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_Xs h] with x hx
  refine and_congr_right fun hB => ?_
  change Dz (cpl x) ∈ S ↔ Dz x ∈ S
  rw [Dz_cpl]

end Ray

end DZ

end OdometerDichotomy

end

section

namespace OdometerDichotomy

namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics

open scoped ENNReal

variable {μ : Measure (ℤ → Bool)}

/-! ### The key law of `ν` -/

lemma nu_cpl : nu.map cpl = nu := nu_allSym 0

end FG

end OdometerDichotomy

end

section

namespace OdometerDichotomy.FL

open OdometerDichotomy.TT OdometerDichotomy.TZ OdometerDichotomy.FG Set MeasureTheory Filter Topology ProbabilityTheory

open OdometerDichotomy.OM (cpl_cpl Dz_cpl)

open OdometerDichotomy.DZ.Ray (cpl_MX palm_cpl)

open scoped ENNReal

/-- Measures on two-sided sequences. -/
abbrev _root_.OdometerDichotomy.Law := Measure (ℤ → Bool)

variable {μ ξ η ζ : Law}

/-- `η` is an ergodic measure on `X`. -/
def _root_.OdometerDichotomy.Gd (η : Law) : Prop := η ∈ MX ∧ Ergodic (zsh 1) η

lemma _root_.OdometerDichotomy.Gd.palm (h : Gd η) : Gd (Palm η) := ⟨MX.palm_mem h.1,FG.palm_ergodic h.1 h.2⟩

lemma _root_.OdometerDichotomy.Gd.iter (h : Gd η) (i : ℕ) : Gd (Palm^[i] η) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.palm

lemma _root_.OdometerDichotomy.Gd.cpl (h : Gd η) : Gd (η.map cpl) := ⟨cpl_MX h.1,cpl_ergodic h.2⟩

/-- Two mixtures of ergodic laws with the same barycentre have the same law. -/
theorem law_eq {α : Type*} [MeasurableSpace α] {π : Measure α} {κ : Kernel α (ℤ → Bool)}
    [IsMarkovKernel κ] [IsFiniteMeasure μ] (hμ : MeasurePreserving (zsh 1) μ μ)
    (h : π.bind κ = μ) (he : ∀ᵐ a ∂π, Ergodic (zsh 1) (κ a)) : π.map κ = μ.map (cK μ) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply κ.measurable hs,Measure.map_apply (cK μ).measurable hs]
  have m : MeasurableSet (cK μ ⁻¹' s) := (cK μ).measurable hs
  have z : (π.bind κ) (cK μ ⁻¹' s) = μ (cK μ ⁻¹' s) := congrArg (fun q : Law => q (cK μ ⁻¹' s)) h
  rw [← z,Measure.bind_apply m κ.aemeasurable]
  rw [← lintegral_indicator_one (κ.measurable hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ.ae_condExpKernel_eq_of_ergodic h he] with a ha
  have e : (cK μ ⁻¹' s : Set (ℤ → Bool)) =ᵐ[κ a] {_x | κ a ∈ s} := by
    filter_upwards [ha] with x hx
    have : cK μ x = κ a := hx
    change cK μ x ∈ s ↔ κ a ∈ s; rw [this]
  subst h
  rw [measure_congr e]
  by_cases g : κ a ∈ s
  · simp [g]
  · simp [g]

/-- The measure `nu` is a probability measure. -/
instance nuP : IsProbabilityMeasure nu := MX.prob nu_mem

/-- The component of Dekking's law. -/
noncomputable def Kp (ω : ℤ → Bool) : Law := cK nu ω

lemma measurable_Kp : Measurable Kp := (cK nu).measurable

lemma kp_good : ∀ᵐ ω ∂nu, Gd (Kp ω) := by
  filter_upwards [cK_mem nu_mem,cK_ergodic nu_mem] with ω a b using ⟨a,b⟩

/-- The average over the components. -/
noncomputable def Ex (Φ : Law → ℝ) : ℝ := ∫ ω, Φ (Kp ω) ∂nu

lemma ex_congr {Φ Ψ : Law → ℝ} (h : ∀ η, Gd η → Φ η = Ψ η) : Ex Φ = Ex Ψ :=
  integral_congr_ae (kp_good.mono fun _ a => h _ a)

lemma ex_int {Φ : Law → ℝ} (hΦ : Measurable Φ) {C : ℝ} (h : ∀ η, Gd η → |Φ η| ≤ C) :
    Integrable (fun ω => Φ (Kp ω)) nu :=
  .of_bound (hΦ.comp measurable_Kp).aestronglyMeasurable C (kp_good.mono fun _ a => h _ a)

/-- The law of the components is invariant under the exchange of the letters. -/
theorem ex_cpl {Φ : Law → ℝ} (hΦ : Measurable Φ) : Ex (fun η => Φ (η.map cpl)) = Ex Φ := by
  let κ : Kernel (ℤ → Bool) (ℤ → Bool) := (cK nu).map cpl
  have hκ : ∀ a, κ a = (Kp a).map cpl := fun a => Kernel.map_apply _ measurable_cpl' a
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurable_cpl'
  have b : nu.bind κ = nu := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.bind_apply hS κ.aemeasurable]
    conv_rhs => rw [← nu_cpl,Measure.map_apply measurable_cpl' hS,← bind_cK (μ := nu),
      Measure.bind_apply (measurable_cpl' hS) (cK nu).aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [hκ,Measure.map_apply measurable_cpl' hS]; rfl
  have e := law_eq (μ := nu) nu_mem.2.1 b (kp_good.mono fun a h => by rw [hκ]; exact h.cpl.2)
  have i1 : ∫ η, Φ η ∂(nu.map κ) = ∫ ω, Φ (κ ω) ∂nu :=
    integral_map κ.aemeasurable hΦ.aestronglyMeasurable
  have i2 : ∫ η, Φ η ∂(nu.map (cK nu)) = ∫ ω, Φ (cK nu ω) ∂nu :=
    integral_map (cK nu).aemeasurable hΦ.aestronglyMeasurable
  rw [e] at i1
  unfold Ex
  simp only [← hκ]
  rw [← i1,i2]; rfl

lemma mb_nu : mb nu = 3/2 := by
  have a := freq_add nu_mem
  have b : nu.real {x | x 0 = false} = freq nu := by
    unfold freq
    rw [measureReal_def,measureReal_def]
    conv_lhs => rw [← nu_cpl,Measure.map_apply measurable_cpl' (measurableSet_letter false)]
    congr 2; ext x; simp [cpl]
  unfold mb; rw [b] at a; linarith

/-- The change of law under the derivative. -/
theorem ex_palm {Φ : Law → ℝ} (hΦ : Measurable Φ) :
    Ex (fun η => Φ (Palm η)/mb (Palm η)) = 2/3*Ex Φ := by
  obtain ⟨h1,κ',hm,h2,h3,h4⟩ := palm_decomp nu_mem bind_cK (cK_ergodic nu_mem)
  rw [Palm_nu] at h4
  let w : (ℤ → Bool) → ℝ≥0∞ := fun a => cK nu a Bs/nu Bs
  have hw : Measurable w := ((cK nu).measurable_coe measurableSet_Bs).div_const _
  have e := law_eq (μ := nu) nu_mem.2.1 h4
    ((withDensity_absolutelyContinuous _ _).ae_le h3)
  have i1 : ∫ η, Φ η ∂((nu.withDensity w).map κ') = ∫ ω, Φ (κ' ω) ∂nu.withDensity w :=
    integral_map κ'.aemeasurable hΦ.aestronglyMeasurable
  have i2 : ∫ η, Φ η ∂(nu.map (cK nu)) = ∫ ω, Φ (cK nu ω) ∂nu :=
    integral_map (cK nu).aemeasurable hΦ.aestronglyMeasurable
  have fin : ∀ᵐ a ∂nu, w a < ∞ := .of_forall fun a =>
    ENNReal.div_lt_top (measure_ne_top _ _) (MX.Bs_pos nu_mem)
  rw [e,i2,integral_withDensity_eq_integral_toReal_smul hw fin] at i1
  have q : nu.real Bs = 2/3 := by rw [Bs_real nu_mem,Palm_nu,mb_nu]; norm_num
  change _ = 2/3*∫ ω, Φ (cK nu ω) ∂nu
  rw [i1,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h2,kp_good] with a b c
  have r : (w a).toReal = (mb (Palm (Kp a)))⁻¹/(2/3) := by
    change (cK nu a Bs/nu Bs).toReal = _
    rw [ENNReal.toReal_div,← q,← Bs_real c.1]; rfl
  rw [r,b,smul_eq_mul]
  change Φ (Palm (Kp a))/_ = 2/3*(_*Φ (Palm (Kp a)))
  ring

lemma measurable_Palm : Measurable (Palm : Law → Law) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [Palm_apply _ hS]
  exact (Measure.measurable_coe measurableSet_Bs).inv.mul
    (Measure.measurable_coe (measurableSet_Bs.inter (measurable_Dz hS)))

lemma mb_cpl (h : η ∈ MX) : mb (η.map cpl) = 3-mb η := by
  have a := freq_add h
  have b : freq (η.map cpl) = η.real {x | x 0 = false} := by
    unfold freq
    rw [measureReal_def,measureReal_def,Measure.map_apply measurable_cpl' (measurableSet_letter true)]
    congr 2; ext x; simp [cpl]
  unfold mb; rw [b]; linarith

end OdometerDichotomy.FL

end
