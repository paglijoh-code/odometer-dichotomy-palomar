module

public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import OdometerDichotomy.Ergodic
public import OdometerDichotomy.Hull
public import OdometerDichotomy.Kolakoski
public import OdometerDichotomy.Smooth

@[expose] public section

/-! # Laws and letter averages along rows -/

section

namespace OdometerDichotomy

namespace FG

open TT Set MeasureTheory Filter Topology SymbolicDynamics ProbabilityTheory

open OM (cpl_cpl)

open MeasurableSpace (invariants invariants_le)

variable {μ : Measure (ℤ → Bool)}

/-! ### Components -/

/-- The ergodic component of `μ` at `ω`. -/
noncomputable def cmp (μ : Measure (ℤ → Bool)) [IsFiniteMeasure μ] (ω : ℤ → Bool) :
    Measure (ℤ → Bool) := condExpKernel μ (invariants (zsh 1)) ω

end FG

end OdometerDichotomy

end

section

namespace OdometerDichotomy.BD

open List MeasureTheory Filter Topology Set SymbolicDynamics OdometerDichotomy.TT

open scoped Classical

/-! ### Empirical measures -/

lemma tendsto_real {ι : Type*} {L : Filter ι} {μs : ι → ProbabilityMeasure (ℤ → Bool)}
    {ν : ProbabilityMeasure (ℤ → Bool)} (h : Tendsto μs L (𝓝 ν)) {S : Set (ℤ → Bool)}
    (hS : IsClopen S) :
    Tendsto (fun i => (μs i : Measure (ℤ → Bool)).real S) L
      (𝓝 ((ν : Measure (ℤ → Bool)).real S)) :=
  (NNReal.continuous_coe.tendsto _).comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h hS)

end OdometerDichotomy.BD

end

section

namespace OdometerDichotomy

namespace RO

open List

/-! ### The mirrored-cut identity (1) -/

lemma valsum_seg {a b : ℕ} (h : a ≤ b) : valsum (seg a b) = P b - P a := by
  have := congrArg valsum (pre_append_seg h)
  rw [valsum_append] at this
  simp only [P]; omega

end RO

end OdometerDichotomy

end

section

namespace OdometerDichotomy

open Finset

/-! ### Item 1: letter-mean band -/

/-- Among three consecutive letters of K both letters occur. -/
lemma three_both (j : ℕ) : k j ≠ k (j + 1) ∨ k (j + 1) ≠ k (j + 2) := by
  obtain ⟨c, h1, h2⟩ := exists_run j
  have hj := k_run h1 h2
  have h3 := P_succ_le c
  have hn : k (P (c + 1)) = !c.bodd := by rw [k_P]; simp [Nat.bodd_succ]
  by_cases h : j + 1 < P (c + 1)
  · have e : P (c + 1) = j + 2 := by omega
    rw [e] at hn
    right; rw [hn, k_run (c := c) (by omega) h]; cases c.bodd <;> simp
  · have e : P (c + 1) = j + 1 := by omega
    rw [e] at hn
    left; rw [hn, hj]; cases c.bodd <;> simp

lemma no_222 (j : ℕ) : k j = false ∨ k (j + 1) = false ∨ k (j + 2) = false := by
  rcases three_both j with h | h
  · cases hj : k j <;> cases hj1 : k (j + 1) <;> simp_all
  · cases hj : k (j + 1) <;> cases hj1 : k (j + 2) <;> simp_all

/-- `t` consecutive letters of K contain at least `(t − 2)/3` ones. -/
lemma count_false_seg (a t : ℕ) : t ≤ 3 * (seg a (a + t)).count false + 2 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 3 with h | h
    · omega
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show 3 + t' = t' + 3 by omega, ← add_assoc, seg_snoc3, List.count_append]
      have := ih t' (by omega)
      have h3 : 1 ≤ [k (a + t'), k (a + t' + 1), k (a + t' + 2)].count false := by
        rcases no_222 (a + t') with e | e | e <;> simp [List.count_cons, e] <;> split_ifs <;>
          omega
      omega

/-- **Letter-mean band.** A factor of length `ℓ` has letter sum `s` with
`4ℓ − 2 ≤ 3s ≤ 5ℓ + 2`. -/
theorem mean_band (a ℓ : ℕ) :
    4 * ℓ ≤ 3 * valsum (seg a (a + ℓ)) + 2 ∧ 3 * valsum (seg a (a + ℓ)) ≤ 5 * ℓ + 2 := by
  have c1 := count_true_seg a ℓ
  have c2 := count_false_seg a ℓ
  have hl := length_seg a (a + ℓ)
  have hc := List.count_add_count_not (seg a (a + ℓ)) true
  have hv := valsum_eq (seg a (a + ℓ))
  simp only [Bool.not_true] at hc
  constructor <;> omega

end OdometerDichotomy

end

section

namespace OdometerDichotomy.Dek

open Finset Filter Topology

/-! ### The two rows -/

lemma u_le_succ (g : ℕ) : u g ≤ u (g + 1) := (u_lt_succ g).le

/-! ### (13) -/

lemma N_step (g : ℕ) (h : 3 ≤ N g) : N g + 1 ≤ N (g + 1) := by
  have h1 := (mean_band (u g) (N g)).1
  rw [RO.valsum_seg (Nat.le_add_right _ _)] at h1
  have h2 : u g + N g = u (g + 1) := by have := u_le_succ g; unfold N; omega
  rw [h2, ← u_succ (g + 1), ← u_succ g] at h1
  change 4 * N g ≤ 3 * N (g + 1) + 2 at h1
  omega

lemma N_ge (g : ℕ) : g + 3 ≤ N (g + 3) := by
  induction g with
  | zero => decide
  | succ g ih => have := N_step (g + 3) (by omega); rw [show g + 1 + 3 = g + 3 + 1 by ring]; omega

end OdometerDichotomy.Dek

end

section

namespace OdometerDichotomy

namespace FG

open TT Set MeasureTheory

/-- `K`, reflected at its first letter. -/
def Kz (z : ℤ) : Bool := k z.natAbs

lemma Kz_nat (n : ℕ) : Kz n = k n := rfl

lemma Kz_neg (n : ℕ) : Kz (-(n : ℤ)) = k n := by simp [Kz]

lemma Kz_of_nonpos {z : ℤ} (hz : z ≤ 0) : Kz z = k (-z).toNat := by rw [Kz]; congr 1; omega

/-- Two consecutive letters at the start of a run. -/
lemma k_eq_iff (j : ℕ) : k (P j) = k (P j + 1) ↔ k j = true := by
  cases h : k j
  · have : P j + 1 = P (j + 1) := by rw [P_succ, h]; rfl
    rw [this, k_P, k_P]; simp
  · rw [k_P, k_P_succ h]; simp

lemma no_three (n : ℕ) : ¬ (k n = k (n + 1) ∧ k (n + 1) = k (n + 2)) := by
  rintro ⟨h1, h2⟩
  have h := DB.smooth_seg n (n + 3) 0 3
  have e : seg n (n + 3) = List.replicate 3 (k n) := by
    rw [seg_cons (by omega), seg_cons (by omega), show n + 3 = n + 1 + 1 + 1 by ring, seg_single]
    simp [List.replicate, ← h2, ← h1]
  rw [Function.iterate_zero, id, e] at h
  have := h (by cases k n <;> decide)
  omega

lemma noTri_Kz : NoTri Kz := by
  intro z
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    exact no_three n
  · rcases eq_or_ne z (-1) with rfl | h
    · rintro ⟨h1, -⟩
      exact absurd h1 (by decide)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -z - 2 by omega)
      rintro ⟨h1, h2⟩
      refine no_three n ?_
      rw [Kz_of_nonpos (by omega), Kz_of_nonpos (by omega)] at h1 h2
      rw [show (-z).toNat = n + 2 by omega, show (-(z + 1)).toNat = n + 1 by omega] at h1
      rw [show (-(z + 1)).toNat = n + 1 by omega, show (-(z + 2)).toNat = n by omega] at h2
      exact ⟨h2.symm, h1.symm⟩

lemma isRS_Kz : IsRS Kz 0 := by unfold IsRS; decide

lemma rs_Dz_nat (j : ℕ) : rs Kz j = P j ∧ Dz Kz j = k j := by
  have hD : ∀ j : ℕ, rs Kz j = P j → Dz Kz j = k j := fun j h => by
    rw [Dz, h, show ((P j : ℕ) : ℤ) + 1 = ((P j + 1 : ℕ) : ℤ) by push_cast; rfl, Kz_nat, Kz_nat]
    have := k_eq_iff j
    cases hk : k j <;> simp [this, hk]
  induction j with
  | zero => exact ⟨by simp [P_zero], hD 0 (by simp [P_zero])⟩
  | succ j ih =>
    have : rs Kz ((j + 1 : ℕ) : ℤ) = P (j + 1) := by
      push_cast
      rw [rs_succ_eq noTri_Kz isRS_Kz, ih.1, ih.2, P_succ]; push_cast; rfl
    exact ⟨this, hD _ this⟩

lemma rs_Kz_neg (j : ℕ) : rs Kz (-(j : ℤ)) = 1 - P (j + 1) := by
  induction j with
  | zero => simp; decide
  | succ j ih =>
    rw [show -((j + 1 : ℕ) : ℤ) = -(j : ℤ) - 1 by push_cast; ring, rs_pred noTri_Kz isRS_Kz, ih,
      prv, P_succ (j + 1)]
    have h1 : 1 ≤ P (j + 1) := (by omega : 1 ≤ j + 1).trans (le_P _)
    have e1 : Kz (1 - (P (j + 1) : ℤ) - 2) = k (P (j + 1) + 1) := by
      rw [Kz_of_nonpos (by omega)]; congr 1; omega
    have e2 : Kz (1 - (P (j + 1) : ℤ) - 1) = k (P (j + 1)) := by
      rw [Kz_of_nonpos (by omega)]; congr 1; omega
    rw [e1, e2]
    have := k_eq_iff (j + 1)
    cases hk : k (j + 1)
    · rw [ite_eq_right (fun h => by simp [this.mp h.symm] at hk)]; simp
    · rw [ite_eq_left (this.mpr hk).symm]; simp; ring

/-- `K` is its own derivative on both sides. -/
theorem Dz_Kz : Dz Kz = Kz := by
  funext z
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    exact (rs_Dz_nat n).2
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -z - 1 by omega)
    obtain rfl : z = -((n + 1 : ℕ) : ℤ) := by push_cast; omega
    have h := rs_succ_eq noTri_Kz isRS_Kz (-((n + 1 : ℕ) : ℤ))
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, rs_Kz_neg, rs_Kz_neg,
      P_succ (n + 1)] at h
    rw [Kz_neg]
    push_cast at h
    have h2 : (val (k (n + 1)) : ℤ) = val (Dz Kz (-((n + 1 : ℕ) : ℤ))) := by push_cast; linarith
    revert h2
    cases k (n + 1) <;> cases Dz Kz (-((n + 1 : ℕ) : ℤ)) <;> simp

lemma wd_infix (x : ℤ → Bool) {a b : ℤ} {n m : ℕ} (h1 : b ≤ a) (h2 : a + n ≤ b + m) :
    wd x a n <:+: wd x b m := by
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
  obtain ⟨q, rfl⟩ : ∃ q, m = p + n + q := ⟨m - (p + n), by omega⟩
  rw [wd_add, wd_add, show b + (p : ℤ) = a by omega]
  exact ⟨_, _, rfl⟩

lemma smooth_central (j : ℕ) : Smooth (wd Kz (-(j : ℤ)) (2 * j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have key : ∀ i : ℕ, Smooth (wd Kz (-(i : ℤ)) (2 * i + 1)) →
        Smooth (wd Kz (-((P (i + 1) - 1 : ℕ) : ℤ)) (2 * (P (i + 1) - 1) + 1)) := by
      intro i hi
      have hP : i + 1 ≤ P (i + 1) := le_P _
      have hNX : NoTri (zsh (rs Kz (-(i : ℤ))) Kz) := noTri_Kz.zsh _
      have h0X : IsRS (zsh (rs Kz (-(i : ℤ))) Kz) 0 :=
        isRS_zsh.mpr (by simpa using isRS_rs noTri_Kz isRS_Kz (-(i : ℤ)))
      have e := wd_rs hNX h0X (2 * i + 1)
      rw [Dz_shift noTri_Kz isRS_Kz, Dz_Kz, wd_zsh, wd_zsh, rs_shift noTri_Kz isRS_Kz, zero_add,
        zero_add, show -(i : ℤ) + ((2 * i + 1 : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        (rs_Dz_nat _).1, rs_Kz_neg] at e
      have hs := DB.smooth_E hi (zsh (1 - (P (i + 1) : ℤ)) Kz 0)
      rw [← e] at hs
      convert hs using 2 <;> omega
    rcases Nat.lt_or_ge j 2 with h | h
    · have h1 : Smooth (wd Kz (-((1 : ℕ) : ℤ)) (2 * 1 + 1)) := by
        rw [show wd Kz (-((1 : ℕ) : ℤ)) (2 * 1 + 1) = [true, false, true] by decide]
        exact DB.smooth_of_iter 2 (by decide) (by decide)
      interval_cases j
      · refine DB.smooth_infix ?_ h1
        rw [show wd Kz (-((1 : ℕ) : ℤ)) (2 * 1 + 1) = [true, false, true] by decide,
          show wd Kz (-((0 : ℕ) : ℤ)) (2 * 0 + 1) = [false] by decide]
        exact ⟨[true], [true], rfl⟩
      · exact h1
    · have hs := key (j - 1) (ih _ (by omega))
      rw [show j - 1 + 1 = j by omega] at hs
      have hg : j + 1 ≤ P j := by
        have := P_mono h
        have h3 : ∀ d, P 2 + d ≤ P (2 + d) := fun d => by
          induction d with
          | zero => simp
          | succ d ih => rw [show 2 + (d + 1) = 2 + d + 1 by ring, P_succ (2 + d)]
                         have := val_pos (k (2 + d)); omega
        have := h3 (j - 2)
        rw [P_two, show 2 + (j - 2) = j by omega] at this; omega
      exact DB.smooth_infix (wd_infix _ (by omega) (by omega)) hs

/-- The two-sided word `Kz` is smooth. -/
theorem Kz_mem_Xs : Kz ∈ Xs := by
  intro a n
  set j := a.natAbs + n
  exact DB.smooth_infix (wd_infix _ (by omega) (by push_cast; omega)) (smooth_central j)

end FG

end OdometerDichotomy

end

section

namespace OdometerDichotomy

namespace FG

open TT Set MeasureTheory Filter Topology SymbolicDynamics

open scoped ENNReal Classical

/-- The uniform law on the sites of row `r`. -/
noncomputable def rho (r : ℕ) : Measure (ℤ → Bool) :=
  (N r : ℝ≥0∞)⁻¹ • ∑ s ∈ row r, Measure.dirac (zsh s Kz)

lemma card_row (r : ℕ) : (row r).card = N r := by simp [row, N]

lemma N_real_pos (r : ℕ) : (0 : ℝ) < N r := by exact_mod_cast N_pos r

lemma rho_apply (r : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    rho r S = (N r : ℝ≥0∞)⁻¹ * ((row r).filter fun s : ℕ => zsh s Kz ∈ S).card := by
  rw [rho, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.dirac_apply' _ hS, indicator_apply]; simp

lemma rho_real (r : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (rho r).real S = ((row r).filter fun s : ℕ => zsh s Kz ∈ S).card / N r := by
  rw [measureReal_def, rho_apply r hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- The instance `IsProbabilityMeasure` for `rho r`. -/
instance (r : ℕ) : IsProbabilityMeasure (rho r) := by
  constructor
  rw [rho_apply r MeasurableSet.univ]
  simp only [mem_univ, Finset.filter_true, card_row]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (N_pos r).ne') (ENNReal.natCast_ne_top _)

/-- The row law as a point of the space of probability measures. -/
noncomputable def rhoP (r : ℕ) : ProbabilityMeasure (ℤ → Bool) := ⟨rho r, inferInstance⟩

@[simp] lemma coe_rhoP (r : ℕ) : (rhoP r : Measure (ℤ → Bool)) = rho r := rfl

/-- **The weak limits of the row laws.** -/
def LL : Set (Measure (ℤ → Bool)) :=
  {μ | ∃ ν : ProbabilityMeasure (ℤ → Bool), (ν : Measure (ℤ → Bool)) = μ ∧
    MapClusterPt ν atTop rhoP}

lemma LL_iff {ν : ProbabilityMeasure (ℤ → Bool)} : (ν : Measure (ℤ → Bool)) ∈ LL ↔
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ Tendsto rhoP U (𝓝 ν) := by
  rw [← mapClusterPt_iff_ultrafilter]
  constructor
  · rintro ⟨ν', h, h'⟩
    rwa [← ProbabilityMeasure.toMeasure_injective h]
  · exact fun h => ⟨ν, rfl, h⟩

/-- Along every ultrafilter the row laws converge. -/
lemma exists_lim (U : Ultrafilter ℕ) : ∃ ν : ProbabilityMeasure (ℤ → Bool),
    Tendsto rhoP U (𝓝 ν) := by
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map rhoP) (by simp)
  exact ⟨ν, hν⟩

lemma LL_nonempty : LL.Nonempty := by
  obtain ⟨ν, hν⟩ := exists_lim (Ultrafilter.of atTop)
  exact ⟨ν, LL_iff.mpr ⟨_, Ultrafilter.of_le _, hν⟩⟩

/-- A row limit is a limit of clopen tables along an ultrafilter. -/
lemma LL_tables {μ : Measure (ℤ → Bool)} (h : μ ∈ LL) : ∃ U : Ultrafilter ℕ,
    (U : Filter ℕ) ≤ atTop ∧ ∀ S : Set (ℤ → Bool), IsClopen S →
      Tendsto (fun r => (rho r).real S) U (𝓝 (μ.real S)) := by
  obtain ⟨ν, rfl, h⟩ := h
  obtain ⟨U, hU, hν⟩ := LL_iff.mp (⟨ν, rfl, h⟩ : (ν : Measure (ℤ → Bool)) ∈ LL)
  exact ⟨U, hU, fun S hS => BD.tendsto_real hν hS⟩

lemma tendsto_N : Tendsto N atTop atTop :=
  tendsto_atTop_mono' _ (by
    filter_upwards [eventually_ge_atTop 3] with g hg
    have := Dek.N_ge (g - 3); rw [show g - 3 + 3 = g by omega] at this; exact this) tendsto_id

/-- Row laws are almost shift invariant. -/
lemma rho_shift (r : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    |(rho r).real (zsh 1 ⁻¹' S) - (rho r).real S| ≤ 1 / N r := by
  have hN := N_real_pos r
  rw [rho_real r (measurable_zsh 1 hS), rho_real r hS, ← sub_div, abs_div, abs_of_pos hN]
  refine div_le_div_of_nonneg_right ?_ hN.le
  have hc : ∀ (T : Set (ℤ → Bool)), (((row r).filter fun s : ℕ => zsh s Kz ∈ T).card : ℝ) =
      ∑ s ∈ Finset.Ico (u r) (u (r + 1)), T.indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz) :=
    fun T => by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [indicator_apply]; simp
  rw [hc, hc]
  have e : ∀ s : ℕ, (zsh 1 ⁻¹' S).indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz) =
      S.indicator (1 : (ℤ → Bool) → ℝ) (zsh ((s + 1 : ℕ) : ℤ) Kz) := fun s => by
    simp only [indicator_apply, mem_preimage, zsh_zsh]; push_cast; rw [add_comm]; rfl
  simp only [e]
  rw [← Finset.sum_sub_distrib, Finset.sum_Ico_sub
    (fun s : ℕ => S.indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz)) (u_lt_succ r).le]
  simp only [indicator_apply]
  split_ifs <;> simp

/-- **Row limits are invariant laws on smooth words.** -/
theorem LL_subset_MX : LL ⊆ MX := by
  intro μ hμ
  obtain ⟨U, hU, ht⟩ := LL_tables hμ
  have hp : IsProbabilityMeasure μ := by obtain ⟨ν, rfl, -⟩ := hμ; infer_instance
  have hN : Tendsto (fun r => (1 : ℝ) / N r) U (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_N)).mono_left hU
  refine ⟨hp, ⟨measurable_zsh 1, ?_⟩, ?_⟩
  · have := hp
    have : IsProbabilityMeasure (μ.map (zsh 1)) :=
      ⟨by rw [Measure.map_apply (measurable_zsh 1) MeasurableSet.univ]; simp⟩
    refine TwoSided.ext_of_segCylinder fun a n w => ?_
    have hc := TwoSided.isClopen_segCylinder a w
    have hm := TwoSided.measurableSet_segCylinder a w
    rw [Measure.map_apply (measurable_zsh 1) hm]
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    have h1 := (ht _ (hc.preimage (OM.continuous_zsh 1))).sub (ht _ hc)
    have h2 := squeeze_zero_norm (fun r => by rw [Real.norm_eq_abs]; exact rho_shift r hm) hN
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  · have : Xsᶜ ⊆ ⋃ q : ℤ × ℕ, (fun x => wd x q.1 q.2) ⁻¹' {w | ¬ Smooth w} := by
      intro x hx
      simp only [Xs, mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨a, n, h⟩ := hx
      exact mem_iUnion.mpr ⟨(a, n), h⟩
    refine measure_mono_null this (measure_iUnion_null fun q => ?_)
    have hc : IsClopen ((fun x : ℤ → Bool => wd x q.1 q.2) ⁻¹' {w | ¬ Smooth w}) := by
      have hf : Continuous fun x : ℤ → Bool => (fun i : Fin q.2 => x (q.1 + i)) :=
        continuous_pi fun i => continuous_apply _
      exact (isClopen_discrete {v : Fin q.2 → Bool | ¬ Smooth (List.ofFn v)}).preimage hf
    have h0 : ∀ r, (rho r).real ((fun x : ℤ → Bool => wd x q.1 q.2) ⁻¹' {w | ¬ Smooth w}) = 0 := by
      intro r
      rw [rho_real r hc.isOpen.measurableSet, Finset.filter_false_of_mem, Finset.card_empty]
      · simp
      · intro s _ h; exact h (zsh_mem_Xs Kz_mem_Xs s q.1 q.2)
    have h1 := ht _ hc
    simp only [h0] at h1
    exact (measureReal_eq_zero_iff).mp (tendsto_nhds_unique h1 tendsto_const_nhds)

/-! ### The derivative -/

lemma Palm_real (μ : Measure (ℤ → Bool)) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (Palm μ).real S = (μ.real Bs)⁻¹ * μ.real (Bs ∩ Dz ⁻¹' S) := by
  rw [measureReal_def, Palm_apply μ hS, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl

end FG

end OdometerDichotomy

end
