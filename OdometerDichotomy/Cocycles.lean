module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Subadditive
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import OdometerDichotomy.Derivative
public import OdometerDichotomy.Hull
public import OdometerDichotomy.Kolakoski
public import OdometerDichotomy.Lifts

@[expose] public section

/-! # Coboundaries over the shift -/

section

namespace OdometerDichotomy.FL

open OdometerDichotomy.TT OdometerDichotomy.TZ OdometerDichotomy.FG Set MeasureTheory Filter Topology

variable {μ ξ η : Measure (ℤ → Bool)}

/-- φ is a coboundary: g(Sy) = φ(y) g(y) almost everywhere, in signs. -/
def Cob (η : Measure (ℤ → Bool)) (φ : (ℤ → Bool) → Bool) : Prop :=
  ∃ g : (ℤ → Bool) → Bool, Measurable g ∧ ∀ᵐ y ∂η, g (zsh 1 y) = (φ y ^^ g y)

lemma meas_not {α : Type*} [MeasurableSpace α] {f : α → Bool} (hf : Measurable f) :
    Measurable fun x => !f x := (measurable_of_countable (! ·)).comp hf

lemma meas_at (i : ℤ) : Measurable fun x : ℤ → Bool => x i := measurable_pi_apply i

lemma back_one (x : ℤ → Bool) : zsh (-1) (zsh 1 x) = x := by
  funext z; simp only [zsh_apply]; congr 1; omega

lemma one_one (x : ℤ → Bool) : zsh 1 (zsh 1 x) = zsh 2 x := by
  funext z; simp only [zsh_apply]; congr 1; omega

lemma two_back' (x : ℤ → Bool) : zsh 2 (zsh (-1) x) = zsh 1 x := by
  funext z; simp only [zsh_apply]; congr 1; omega

lemma base_ae (hξ : ξ ∈ MX) {p : (ℤ → Bool) → Prop} :
    (∀ᵐ x ∂mB ξ, p x) ↔ ∀ᵐ x ∂ξ, x ∈ Bs → p x := by
  have := MX.prob hξ
  rw [ae_iff,mB_apply,mul_eq_zero,or_iff_right (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)),
    ae_iff]
  have e : {x | ¬ p x} ∩ Bs = {x | ¬ (x ∈ Bs → p x)} := by
    ext x
    exact ⟨fun h g => h.1 (g h.2),fun h => ⟨fun g => h fun _ => g,by_contra fun g => h fun j => absurd j g⟩⟩
  rw [e]

lemma ae_Q (hξ : ξ ∈ MX) : ∀ᵐ x ∂mB ξ, x ∈ Q (x 0) :=
  (base_ae hξ).2 ((ae_Xs hξ).mono fun _ hx hB => ⟨hx,mem_Bs_iff.1 hB,rfl⟩)

lemma palm_ae {p : (ℤ → Bool) → Prop} (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂Palm ξ, p y) ↔ ∀ᵐ x ∂mB ξ, p (Dz x) := by
  rw [palm_eq_map]
  exact ae_map_iff measurable_Dz.aemeasurable hp

lemma Dz_zero (x : ℤ → Bool) : Dz x 0 = decide (x 0 = x 1) := by simp [Dz]

lemma fr_lf {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : fr (lf c y) = lf (!c) (zsh 1 y) := by
  unfold FG.fr
  rw [Dz_lf h,lf_step h]

/-- Over a locked derivative the letter at a run start is a function of the derived point. -/
lemma lock_letter (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : Locked (Palm ξ)) :
    ∃ q : (ℤ → Bool) → Bool, Measurable q ∧ (∀ᵐ x ∂mB ξ, x 0 = q (Dz x)) ∧
      ∀ᵐ y ∂Palm ξ, q (zsh 1 y) = !q y := by
  obtain ⟨q,hq,g⟩ := (lemma1_3b hξ he h).2
  have g0 : ∀ᵐ x ∂mB ξ, x 0 = q (Dz x) := (base_ae hξ).2 (g.mono fun x hx hB => by
    have := hx hB 0
    rwa [rs_zero,zsh_zero] at this)
  refine ⟨q,hq,g0,(palm_ae (measurableSet_eq_fun (hq.comp (measurable_zsh 1)) (meas_not hq))).2 ?_⟩
  filter_upwards [g0,(base_mp hξ).quasiMeasurePreserving.ae g0,ae_Q hξ] with x a b hx
  obtain ⟨s1,s2⟩ := fr_spec hx
  change q (zsh 1 (Dz x)) = !q (Dz x)
  rw [← a,← s2,← b]
  exact s1.2.2

lemma measurable_sec {q : (ℤ → Bool) → Bool} (hq : Measurable q) :
    Measurable fun y => lf (q y) y := by
  have e : (fun y => lf (q y) y) = fun y => if q y = true then lf true y else lf false y := by
    funext y; cases h : q y <;> simp
  rw [e]
  exact Measurable.ite (hq (measurableSet_singleton true)) (measurable_lf _) (measurable_lf _)

end OdometerDichotomy.FL

end

section

namespace OdometerDichotomy.FL

open OdometerDichotomy.TT OdometerDichotomy.TZ OdometerDichotomy.FG Set MeasureTheory Filter Topology

open OdometerDichotomy.OM (cpl_cpl Dz_cpl)

variable {μ ξ η ζ : Measure (ℤ → Bool)}

/-- The constant character -1. -/
def neg (_ : ℤ → Bool) : Bool := true

lemma locked_iff : Locked η ↔ Cob η neg := by
  constructor
  · rintro ⟨f,hf,v,h⟩
    refine ⟨fun y => decide (f y = 1),?_,?_⟩
    · exact (measurable_of_countable fun n : ℤ => decide (n = 1)).comp hf
    · filter_upwards [h] with y e
      rw [e]
      rcases v y with u | u <;> rw [u] <;> rfl
  · rintro ⟨g,hg,h⟩
    refine ⟨fun y => if g y then 1 else -1,?_,?_,?_⟩
    · exact (measurable_of_countable fun b : Bool => if b then (1 : ℤ) else -1).comp hg
    · intro y; dsimp only; split_ifs <;> simp
    · filter_upwards [h] with y e
      rw [e]
      cases g y <;> rfl

lemma inv_const {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → α} (h : Ergodic f m)
    {g : α → Bool} (hg : Measurable g) (e : ∀ᵐ x ∂m, g (f x) = g x) :
    ∃ c, ∀ᵐ x ∂m, g x = c := by
  obtain ⟨c,hc⟩ := h.ae_eq_const_of_ae_eq_comp₀ hg.nullMeasurable e
  exact ⟨c,hc⟩

lemma cpl_ergodic (he : Ergodic (zsh 1) η) : Ergodic (zsh 1) (η.map cpl) := by
  have m : Measurable cpl := measurable_cpl'
  refine erg_mk ⟨measurable_zsh 1,?_⟩ fun S hS hfS => ?_
  · rw [Measure.map_map (measurable_zsh 1) m,show zsh 1 ∘ cpl = cpl ∘ zsh 1 from rfl,
      ← Measure.map_map m (measurable_zsh 1),he.toMeasurePreserving.map_eq]
  · rw [Measure.map_apply m hS,Measure.map_apply m hS.compl]
    exact he.toPreErgodic.measure_self_or_compl_eq_zero (m hS).nullMeasurableSet
      (by rw [show zsh 1 ⁻¹' (cpl ⁻¹' S) = cpl ⁻¹' S from congrArg (cpl ⁻¹' ·) hfS])

end OdometerDichotomy.FL

end
