module

public import OdometerDichotomy.Averages
public import OdometerDichotomy.Derivative
public import OdometerDichotomy.Ergodic
public import OdometerDichotomy.Hull
public import OdometerDichotomy.Kolakoski
public import OdometerDichotomy.Smooth

@[expose] public section

/-! # Lifts of laws to the next row -/

section

namespace OdometerDichotomy

namespace LZ

open List TT Set

/-- Cut points: `P 0 = 0` and `P (k+1) = P k + y_k` (letters as numbers `1`, `2`). -/
lemma exists_cuts (y : ℤ → Bool) :
    ∃ P : ℤ → ℤ, P 0 = 0 ∧ ∀ k, P (k + 1) = P k + val (y k) := by
  refine ⟨fun k => if 0 ≤ k then ∑ i ∈ Finset.range k.toNat, (val (y i) : ℤ)
    else - ∑ i ∈ Finset.range (-k).toNat, (val (y (-(i : ℤ) - 1)) : ℤ), by simp, fun k => ?_⟩
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    have h1 : (0 : ℤ) ≤ k + 1 := by omega
    have h2 : (0 : ℤ) ≤ k := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [show ((k : ℤ) + 1).toNat = k + 1 by omega, Finset.sum_range_succ]; simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    have h2 : ¬ (0 : ℤ) ≤ -(m : ℤ) - 1 := by omega
    simp only [h2, ↓reduceIte]
    rw [show (-(-(m : ℤ) - 1)).toNat = m + 1 by omega, Finset.sum_range_succ]
    split_ifs with h
    · have : m = 0 := by omega
      subst this; simp
    · rw [show (-(-(m : ℤ) - 1 + 1)).toNat = m by omega]; ring

lemma val_cases (b : Bool) : (val b : ℤ) = 1 ∨ (val b : ℤ) = 2 := by cases b <;> simp [val]

/-- **Two-sided run expansion.** -/
theorem exists_lift (c : Bool) (y : ℤ → Bool) :
    ∃ x : ℤ → Bool, NoTri x ∧ IsRS x 0 ∧ x 0 = c ∧ Dz x = y := by
  obtain ⟨P, P0, hP⟩ := exists_cuts y
  have hmono : StrictMono P := strictMono_int_of_lt_succ fun k => by
    rw [hP]; rcases val_cases (y k) with h | h <;> omega
  have hidx : ∀ z, ∃ k, P k ≤ z ∧ z < P (k + 1) := by
    intro z
    induction z using Int.induction_on with
    | zero => exact ⟨0, P0.le, by rw [hP, P0]; rcases val_cases (y 0) with h | h <;> omega⟩
    | succ z ih =>
      obtain ⟨k, h1, h2⟩ := ih
      rcases lt_or_ge ((z : ℤ) + 1) (P (k + 1)) with h | h
      · exact ⟨k, by omega, h⟩
      · exact ⟨k + 1, h, by
          have := hP (k + 1); rcases val_cases (y (k + 1)) with h | h <;> omega⟩
    | pred z ih =>
      obtain ⟨k, h1, h2⟩ := ih
      rcases le_or_gt (P k) (-(z : ℤ) - 1) with h | h
      · exact ⟨k, h, by omega⟩
      · refine ⟨k - 1, ?_, by rw [sub_add_cancel]; omega⟩
        have := hP (k - 1); rw [sub_add_cancel] at this
        rcases val_cases (y (k - 1)) with h | h <;> omega
  choose I hI1 hI2 using hidx
  have uniq : ∀ z k, P k ≤ z → z < P (k + 1) → I z = k := by
    intro z k h1 h2
    have a := hmono.lt_iff_lt.mp (h1.trans_lt (hI2 z))
    have b := hmono.lt_iff_lt.mp ((hI1 z).trans_lt h2)
    omega
  have hIP : ∀ k, I (P k) = k := fun k => uniq _ _ le_rfl (hmono (by omega))
  set x : ℤ → Bool := fun z => c ^^ (I z).bodd with hx
  have hsucc : ∀ z, I (z + 1) = I z ∨ I (z + 1) = I z + 1 := by
    intro z
    rcases lt_or_ge (z + 1) (P (I z + 1)) with h | h
    · exact Or.inl (uniq _ _ ((hI1 z).trans (by omega)) h)
    · refine Or.inr (uniq _ _ h ?_)
      have := hP (I z + 1); have := hI2 z
      rcases val_cases (y (I z + 1)) with h | h <;> omega
  have hsame : ∀ z, x z = x (z + 1) → I (z + 1) = I z := by
    intro z h
    rcases hsucc z with h1 | h1
    · exact h1
    · exfalso; simp only [hx, h1, Int.bodd_add] at h
      revert h; cases c <;> cases (I z).bodd <;> simp
  have hN : NoTri x := by
    rintro z ⟨h1, h2⟩
    have a := hsame z h1
    have b := hsame (z + 1) (by rw [h2]; congr 1; ring)
    have e1 := hI1 z
    have e2 := hI2 (z + 1 + 1)
    rw [b, a, hP] at e2
    rcases val_cases (y (I z)) with h | h <;> omega
  have hI0 : I 0 = 0 := by have := hIP 0; rwa [P0] at this
  have h0 : IsRS x 0 := by
    intro h
    have := hsame (0 - 1) (by rw [h]; rfl)
    rw [sub_add_cancel, hI0] at this
    have := hI2 (0 - 1); rw [← ‹0 = I (0 - 1)›, hP, P0] at this
    have := hI1 (0 - 1); rw [← ‹0 = I (0 - 1)›, P0] at this
    omega
  have hD : ∀ k, x (P k) = x (P k + 1) ↔ y k = true := by
    intro k
    constructor
    · intro h
      have := hsame _ h; rw [hIP] at this
      have h2 := hI2 (P k + 1); rw [this, hP] at h2
      cases hy : y k
      · rw [hy] at h2; simp [val] at h2
      · rfl
    · intro h
      have : I (P k + 1) = k := uniq _ _ (by omega) (by rw [hP, h]; simp [val])
      simp only [hx, this, hIP]
  have hnxt : ∀ k, nxt x (P k) = P (k + 1) := by
    intro k
    rw [nxt, hP]
    by_cases h : x (P k) = x (P k + 1)
    · rw [ite_eq_left h, (hD k).mp h]; simp [val]
    · rw [ite_eq_right h]
      have : y k = false := by simpa using fun h' => h ((hD k).mpr h')
      rw [this]; simp [val]
  have hrs : ∀ k, rs x k = P k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp [P0]
    | succ k ih => rw [rs_succ hN h0, ih, hnxt]
    | pred k ih =>
      have e : nxt x (P (-(k : ℤ) - 1)) = P (-k) := by rw [hnxt, sub_add_cancel]
      have hp : IsRS x (P (-(k : ℤ) - 1)) := by
        intro h
        have := hsame (P (-(k : ℤ) - 1) - 1) (by rw [h, sub_add_cancel])
        rw [sub_add_cancel, hIP] at this
        have := hI1 (P (-(k : ℤ) - 1) - 1)
        rename_i q
        rw [← q] at this; omega
      rw [rs_pred hN h0, ih, ← e, prv_nxt hp]
  refine ⟨x, hN, h0, by simp [hx, hI0], ?_⟩
  funext k
  rw [Dz, hrs]
  cases hy : y k
  · simpa using fun h => by rw [(hD k).mp h] at hy; cases hy
  · simpa using (hD k).mpr hy

/-- If the derivative is smooth, so is the sequence. -/
theorem mem_Xs_of_Dz {x : ℤ → Bool} (hN : NoTri x) (h0 : IsRS x 0) (h : Dz x ∈ Xs) : x ∈ Xs := by
  intro a n
  -- a run start `rs x j ≤ a`
  obtain ⟨j, hj⟩ : ∃ j, rs x j ≤ a := by
    refine ⟨-(a.natAbs : ℤ), ?_⟩
    have : ∀ m : ℕ, rs x (-(m : ℤ)) ≤ -m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have := rs_lt_succ hN h0 (-((m + 1 : ℕ) : ℤ))
        rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at this
        push_cast at *; omega
    have := this a.natAbs; omega
  set x' := zsh (rs x j) x with hx'
  have hN' : NoTri x' := hN.zsh _
  have h0' : IsRS x' 0 := isRS_zsh.mpr (by simpa using isRS_rs hN h0 j)
  have hD' : Dz x' = zsh j (Dz x) := Dz_shift hN h0 j
  have hge : ∀ m : ℕ, (m : ℤ) ≤ rs x' m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => have := rs_lt_succ hN' h0' m; push_cast; omega
  set N := (a - rs x j).toNat + n
  have hs : Smooth (wd x' 0 (rs x' N).toNat) := by
    rw [wd_rs hN' h0', hD']
    exact DB.smooth_E (zsh_mem_Xs h j 0 N) _
  refine DB.smooth_infix ?_ hs
  have hN2 := hge N
  obtain ⟨r, hr⟩ : ∃ r, (rs x' N).toNat = (a - rs x j).toNat + n + r :=
    ⟨(rs x' N).toNat - N, by omega⟩
  rw [hr, wd_add, wd_add]
  refine ⟨wd x' 0 (a - rs x j).toNat, wd x' (0 + ((a - rs x j).toNat + n : ℕ)) r, ?_⟩
  congr 2
  rw [hx', wd_zsh]; congr 1; omega

/-- **Smooth lift.** For a smooth `y` and a colour `c` there is a smooth `x` with a run of colour
`c` starting at `0` and derivative `y`. -/
theorem exists_smooth_lift (c : Bool) {y : ℤ → Bool} (hy : y ∈ Xs) :
    ∃ x ∈ Xs, IsRS x 0 ∧ x 0 = c ∧ Dz x = y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := exists_lift c y
  exact ⟨x, mem_Xs_of_Dz h1 h2 (h4 ▸ hy), h2, h3, h4⟩

end LZ

end OdometerDichotomy

end

section

namespace OdometerDichotomy

namespace FG

open TT TZ Set MeasureTheory Filter Topology

open OM (cpl_cpl Dz_cpl)

open scoped ENNReal

variable {μ : Measure (ℤ → Bool)} {A E : Set (ℤ → Bool)}

lemma measurable_cpl' : Measurable cpl := OM.continuous_cpl.measurable

lemma isRS_cpl {x : ℤ → Bool} {p : ℤ} : IsRS (cpl x) p ↔ IsRS x p := by simp [IsRS, cpl]

lemma cpl_mem_Xs {x : ℤ → Bool} (hx : x ∈ Xs) : cpl x ∈ Xs := by
  have hN := noTri_of_mem_Xs hx
  have h1 : cpl (hd x) ∈ Xs := by
    refine LZ.mem_Xs_of_Dz ?_ (isRS_cpl.mpr (isRS_hd hN)) ?_
    · rintro z ⟨h1, h2⟩
      exact noTri_hd hN z ⟨by simpa [cpl] using h1, by simpa [cpl] using h2⟩
    · rw [Dz_cpl]; exact Dz_mem_Xs (zsh_mem_Xs hx _) (isRS_hd hN)
  have h2 := zsh_mem_Xs h1 (-st x)
  have : zsh (-st x) (cpl (hd x)) = cpl x := by
    funext z; simp [cpl, hd]
  rwa [this] at h2

lemma cpl_mem_Xs_iff {x : ℤ → Bool} : cpl x ∈ Xs ↔ x ∈ Xs :=
  ⟨fun h => by simpa [cpl_cpl] using cpl_mem_Xs h, cpl_mem_Xs⟩

/-! ### Invariant sets -/

/-- Measurable, strictly shift-invariant sets. -/
def Inv (A : Set (ℤ → Bool)) : Prop := MeasurableSet A ∧ zsh 1 ⁻¹' A = A

lemma Inv.meas (h : Inv A) : MeasurableSet A := h.1

lemma Inv.iff (h : Inv A) (z : ℤ) (x : ℤ → Bool) : zsh z x ∈ A ↔ x ∈ A := by
  have h1 : ∀ y, zsh 1 y ∈ A ↔ y ∈ A := fun y => by
    change y ∈ zsh 1 ⁻¹' A ↔ _; rw [h.2]
  have hz : ∀ (n : ℕ) y, zsh n y ∈ A ↔ y ∈ A := fun n => by
    induction n with
    | zero => intro y; simp
    | succ n ih => intro y; rw [Nat.cast_succ, ← zsh_zsh, ih, h1]
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · exact hz n _
  · rw [← hz n (zsh (-(n : ℤ)) x), zsh_zsh]; simp

lemma Inv.mk' (hA : MeasurableSet A) (h : ∀ x, zsh 1 x ∈ A ↔ x ∈ A) : Inv A := ⟨hA, ext h⟩

lemma Inv.cpl (h : Inv A) : Inv (cpl ⁻¹' A) :=
  .mk' (measurable_cpl' h.1) fun x => by
    simp only [mem_preimage, OM.cpl_zsh]; exact h.iff 1 _

lemma Inv.compl (h : Inv A) : Inv Aᶜ := .mk' h.1.compl fun x => by
  simp only [mem_compl_iff, h.iff]

lemma Inv.inter {B : Set (ℤ → Bool)} (h : Inv A) (h' : Inv B) : Inv (A ∩ B) :=
  .mk' (h.1.inter h'.1) fun x => by simp only [mem_inter_iff, h.iff, h'.iff]

lemma Inv.diff {B : Set (ℤ → Bool)} (h : Inv A) (h' : Inv B) : Inv (A \ B) := h.inter h'.compl

lemma inv_Xs : Inv Xs := .mk' measurableSet_Xs fun x =>
  ⟨fun h => by simpa [zsh_zsh] using zsh_mem_Xs h (-1), fun h => zsh_mem_Xs h 1⟩

/-- Pull-back of an invariant set through the derivative. -/
def pull (A : Set (ℤ → Bool)) : Set (ℤ → Bool) := Xs ∩ DD ⁻¹' A

lemma Inv.pull (h : Inv A) : Inv (pull A) := by
  refine .mk' (measurableSet_Xs.inter (measurable_DD h.1)) fun x => ?_
  simp only [FG.pull, mem_inter_iff, mem_preimage, inv_Xs.iff]
  refine and_congr_right fun hx => ?_
  have hN := noTri_of_mem_Xs hx
  obtain ⟨k, hk⟩ := exists_inRun hN 1
  rw [hk.DD_eq hN, h.iff]

/-- One-sided invariant sets. -/
structure OneSided (A : Set (ℤ → Bool)) : Prop where
  inv : Inv A
  disj : ∀ x ∈ A, cpl x ∉ A

lemma OneSided.cpl (h : OneSided A) : OneSided (cpl ⁻¹' A) :=
  ⟨h.inv.cpl, fun x hx => by simp only [mem_preimage, cpl_cpl]; exact fun h' => h.disj x h' hx⟩

/-- A law is symmetric if one-sided invariant sets are null. -/
def Sym (μ : Measure (ℤ → Bool)) : Prop := ∀ A, OneSided A → μ A = 0

/-- Under a symmetric law every invariant set is complement-invariant, almost surely. -/
lemma Sym.ae_iff (h : Sym μ) (hA : Inv A) : ∀ᵐ x ∂μ, (cpl x ∈ A ↔ x ∈ A) := by
  have h1 : OneSided (A \ cpl ⁻¹' A) := ⟨hA.diff hA.cpl, fun x hx h' => hx.2 h'.1⟩
  have h2 := h _ h1
  have h3 := h _ h1.cpl
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2, measure_eq_zero_iff_ae_notMem.mp h3]
    with x a1 a2
  simp only [Set.mem_sdiff, mem_preimage, cpl_cpl] at a1 a2
  tauto

lemma mp_cpl (hμ : MeasurePreserving (zsh 1) μ μ) :
    MeasurePreserving (zsh 1) (μ.map cpl) (μ.map cpl) := by
  refine ⟨measurable_zsh 1, ?_⟩
  conv_rhs => rw [← hμ.map_eq]
  rw [Measure.map_map (measurable_zsh 1) measurable_cpl',
    Measure.map_map measurable_cpl' (measurable_zsh 1)]
  rfl

/-- **A symmetric law is complement-invariant.** -/
theorem Sym.map_cpl [IsProbabilityMeasure μ] (hμ : MeasurePreserving (zsh 1) μ μ) (h : Sym μ) :
    μ.map cpl = μ := by
  set ν := μ.map cpl with hνd
  have hpν : IsProbabilityMeasure ν := ⟨by
    rw [hνd, Measure.map_apply measurable_cpl' MeasurableSet.univ]; simp⟩
  have hν : MeasurePreserving (zsh 1) ν ν := mp_cpl hμ
  have hs : MeasurePreserving (zsh 1) (μ + ν) (μ + ν) :=
    ⟨measurable_zsh 1, by rw [Measure.map_add _ _ (measurable_zsh 1), hμ.map_eq, hν.map_eq]⟩
  have hac : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  set φ := μ.rnDeriv (μ + ν)
  have hφ : Measurable φ := Measure.measurable_rnDeriv _ _
  have hinv := hμ.rnDeriv_comp_aeEq hs
  -- the set `φ > 1/2`, made strictly invariant
  have hB0 : MeasurableSet {x | 1 / 2 < φ x} := measurableSet_lt measurable_const hφ
  obtain ⟨B, hB, hBe, hBi⟩ := hs.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae
    (measurable_zsh 1) hB0.nullMeasurableSet (by
      filter_upwards [hinv] with x hx
      change 1 / 2 < φ (zsh 1 x) ↔ 1 / 2 < φ x
      rw [show φ (zsh 1 x) = φ x from hx])
  have hIB : Inv B := ⟨hB, hBi⟩
  have e1 : ν B = μ B := by
    rw [hνd, Measure.map_apply measurable_cpl' hB]
    exact measure_congr (by filter_upwards [h.ae_iff hIB] with x hx; exact hx)
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite μ (μ + ν)
  have hd : ∀ S, MeasurableSet S → μ S = ∫⁻ x in S, φ x ∂(μ + ν) := fun S hS => by
    rw [← withDensity_apply _ hS, Measure.withDensity_rnDeriv_eq _ _ hac]
  have h0 : (μ + ν) B = 0 := by
    by_contra hne
    have hlt : ∫⁻ x in B, 1 / 2 ∂(μ + ν) < ∫⁻ x in B, φ x ∂(μ + ν) := by
      refine lintegral_strict_mono (fun h' => hne (Measure.restrict_eq_zero.mp h')) hφ.aemeasurable ?_ ?_
      · rw [lintegral_const]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
      · rw [ae_restrict_iff' hB]
        filter_upwards [hBe.mem_iff] with x hx hxB
        exact hx.mp hxB
    rw [← hd B hB, lintegral_const, Measure.restrict_apply_univ, add_apply, e1, ← two_mul,
      ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul] at hlt
    exact lt_irrefl _ hlt
  have hle : ∀ S, MeasurableSet S → μ S ≤ ν S := fun S hS => by
    have : μ S ≤ 1 / 2 * (μ S + ν S) := by
      rw [hd S hS]
      refine (setLIntegral_mono_ae measurable_const.aemeasurable
        (g := fun _ => 1 / 2) ?_).trans ?_
      · have hB' : (μ + ν) {x | 1 / 2 < φ x} = 0 := by rw [← measure_congr hBe]; exact h0
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hB'] with x hx _
        exact not_lt.mp hx
      · rw [lintegral_const, Measure.restrict_apply_univ, add_apply, ← hd S hS]
    have h2 : 2 * μ S ≤ μ S + ν S := by
      calc 2 * μ S ≤ 2 * (1 / 2 * (μ S + ν S)) := by gcongr
        _ = _ := by rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rw [two_mul] at h2
    exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).mp h2
  exact (Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr hle)).symm

/-! ### Lifts through the derivative -/

/-- Smooth words with a run of letter `c` starting at the origin. -/
def Q (c : Bool) : Set (ℤ → Bool) := {x | x ∈ Xs ∧ IsRS x 0 ∧ x 0 = c}

lemma measurableSet_Q (c : Bool) : MeasurableSet (Q c) := by
  have : Q c = Xs ∩ (Bs ∩ {x | x 0 = c}) := by
    ext x; simp only [Q, mem_inter_iff, mem_Bs_iff, Set.mem_ofPred_eq]
  rw [this]
  exact measurableSet_Xs.inter (measurableSet_Bs.inter (measurableSet_letter c))

lemma rs_congr {x y : ℤ → Bool} (hx : NoTri x) (hy : NoTri y) (h0 : IsRS x 0) (h0' : IsRS y 0)
    (h : Dz x = Dz y) (k : ℤ) : rs x k = rs y k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [rs_succ_eq hx h0, rs_succ_eq hy h0', ih, h]
  | pred k ih =>
    have e1 := rs_succ_eq hx h0 (-(k : ℤ) - 1)
    have e2 := rs_succ_eq hy h0' (-(k : ℤ) - 1)
    rw [sub_add_cancel] at e1 e2
    rw [h] at e1; omega

/-- A smooth lift is determined by its first letter. -/
lemma lift_unique {x y : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) (hy : y ∈ Q c) (h : Dz x = Dz y) :
    x = y := by
  have hNx := noTri_of_mem_Xs hx.1
  have hNy := noTri_of_mem_Xs hy.1
  have hr := rs_congr hNx hNy hx.2.1 hy.2.1 h
  funext z
  obtain ⟨k, hk⟩ := exists_inRun hNx z
  have hdx := hd_of_isRS hx.2.1
  have hdy := hd_of_isRS hy.2.1
  have hk' : InRun y z k := by
    rw [InRun, hdy, st_of_isRS hy.2.1, ← hr, ← hr]
    rwa [InRun, hdx, st_of_isRS hx.2.1] at hk
  rw [hk.letter hNx, hk'.letter hNy, hx.2.2, hy.2.2]

lemma cpl_mem_Q {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) : cpl x ∈ Q (!c) :=
  ⟨cpl_mem_Xs hx.1, isRS_cpl.mpr hx.2.1, by simp [cpl, hx.2.2]⟩

/-- Next run of a lift. -/
lemma next_mem_Q {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) :
    zsh (val (Dz x 0)) x ∈ Q (!c) ∧ Dz (zsh (val (Dz x 0)) x) = zsh 1 (Dz x) := by
  have hN := noTri_of_mem_Xs hx.1
  have e : rs x 1 = val (Dz x 0) := by
    have := rs_succ_eq hN hx.2.1 0; simpa using this
  have hl := letter_rs_succ hN hx.2.1 0
  rw [zero_add, rs_zero, hx.2.2] at hl
  rw [← e]
  exact ⟨⟨zsh_mem_Xs hx.1 _, isRS_zsh.mpr (by simpa using isRS_rs hN hx.2.1 1), by simpa using hl⟩,
    Dz_shift hN hx.2.1 1⟩

/-- Points whose lift with first letter `c` lies in `A`. -/
def Im (A : Set (ℤ → Bool)) (c : Bool) : Set (ℤ → Bool) := Dz '' (A ∩ Q c)

lemma measurableSet_Im (hA : MeasurableSet A) (c : Bool) : MeasurableSet (Im A c) :=
  (hA.inter (measurableSet_Q c)).image_of_measurable_injOn measurable_Dz
    fun _ hx _ hy h => lift_unique hx.2 hy.2 h

lemma mem_Im {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) : Dz x ∈ Im A c ↔ x ∈ A :=
  ⟨fun ⟨_, hy, h⟩ => lift_unique hy.2 hx h ▸ hy.1, fun h => ⟨x, ⟨h, hx⟩, rfl⟩⟩

lemma Im_subset (c : Bool) : Im A c ⊆ Xs := by
  rintro _ ⟨x, hx, rfl⟩; exact Dz_mem_Xs hx.2.1 hx.2.2.1

lemma exists_lift_Q {y : ℤ → Bool} (hy : y ∈ Xs) (c : Bool) : ∃ x ∈ Q c, Dz x = y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := LZ.exists_smooth_lift c hy
  exact ⟨x, ⟨h1, h2, h3⟩, h4⟩

/-- **The step of the lifts.** -/
lemma Im_step {y : ℤ → Bool} (c : Bool) :
    zsh 1 y ∈ Im A (!c) ↔ y ∈ Im (zsh (val (y 0)) ⁻¹' A) c := by
  by_cases hy : y ∈ Xs
  · obtain ⟨x, hx, rfl⟩ := exists_lift_Q hy c
    obtain ⟨h1, h2⟩ := next_mem_Q hx
    rw [← h2, mem_Im h1, mem_Im hx]; rfl
  · refine iff_of_false (fun h => hy ?_) fun h => hy (Im_subset _ h)
    exact (inv_Xs.iff 1 y).mp (Im_subset _ h)

/-! ### Lock sets -/

/-- Lock sets. -/
structure Lk (E : Set (ℤ → Bool)) : Prop where
  meas : MeasurableSet E
  two : ∀ x, zsh 1 (zsh 1 x) ∈ E ↔ x ∈ E
  disj : ∀ x ∈ E, zsh 1 x ∉ E

lemma Lk.zsh_iff (h : Lk E) (k : ℤ) (x : ℤ → Bool) :
    zsh k x ∈ E ↔ if k.bodd then zsh 1 x ∈ E else x ∈ E := by
  have h2 : ∀ (n : ℕ) y, zsh (2 * n) y ∈ E ↔ y ∈ E := fun n => by
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [← h.two y, ← ih (zsh 1 (zsh 1 y)), zsh_zsh, zsh_zsh,
        show 2 * (n : ℤ) + 1 + 1 = 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring]
  have h3 : ∀ (n : ℤ) y, zsh (2 * n) y ∈ E ↔ y ∈ E := fun n y => by
    rcases Int.eq_nat_or_neg n with ⟨n, rfl | rfl⟩
    · exact h2 n y
    · rw [← h2 n (zsh (2 * -(n : ℤ)) y), zsh_zsh]; simp
  have hk := Int.bodd_add_div2 k
  cases hb : k.bodd
  · rw [hb] at hk; simp only [Bool.cond_false, zero_add] at hk
    rw [← hk, h3]; simp
  · rw [hb] at hk; simp only [Bool.cond_true] at hk
    rw [← hk, add_comm, ← zsh_zsh, h3]; simp

lemma Lk.shift (h : Lk E) : Lk (zsh 1 ⁻¹' E) :=
  ⟨measurable_zsh 1 h.meas, fun _ => h.two _, fun _ hx h' => h.disj _ hx h'⟩

/-- Set form.** The points whose lift with letter `c` lies in a one-sided set form
a lock set. -/
lemma OneSided.lock (h : OneSided A) (c : Bool) : Lk (Im A c) := by
  have hs : ∀ y c, zsh 1 y ∈ Im A (!c) ↔ y ∈ Im A c := fun y c => by
    rw [Im_step]
    have : zsh (val (y 0)) ⁻¹' A = A := by ext x; exact h.inv.iff _ x
    rw [this]
  have hs' : ∀ y c, zsh 1 y ∈ Im A c ↔ y ∈ Im A (!c) := fun y c => by
    have := hs y (!c); rwa [Bool.not_not] at this
  refine ⟨measurableSet_Im h.inv.meas c, fun x => by rw [hs', hs], fun y hy h' => ?_⟩
  rw [hs'] at h'
  obtain ⟨x, hx, rfl⟩ := hy
  rw [← Dz_cpl, mem_Im (cpl_mem_Q hx.2)] at h'
  exact h.disj x hx.1 h'

lemma OneSided.lock_shift (h : OneSided A) (c : Bool) : zsh 1 ⁻¹' Im A c = Im A (!c) := by
  ext y
  have := Im_step (A := A) (y := y) (!c)
  rw [Bool.not_not] at this
  rw [mem_preimage, this]
  have : zsh (val (y 0)) ⁻¹' A = A := by ext x; exact h.inv.iff _ x
  rw [this]

/-- The one-sided set above a lock set. -/
def up (E : Set (ℤ → Bool)) : Set (ℤ → Bool) :=
  Xs ∩ ({x | x 0 = true} ∩ DD ⁻¹' E ∪ {x | x 0 = false} ∩ DD ⁻¹' (zsh 1 ⁻¹' E))

lemma Lk.up (h : Lk E) : OneSided (up E) := by
  refine ⟨.mk' ?_ fun x => ?_, fun x hx h' => ?_⟩
  · exact measurableSet_Xs.inter (((measurableSet_letter true).inter (measurable_DD h.meas)).union
      ((measurableSet_letter false).inter (measurable_DD (measurable_zsh 1 h.meas))))
  · simp only [FG.up, mem_inter_iff, inv_Xs.iff]
    refine and_congr_right fun hx => ?_
    have hN := noTri_of_mem_Xs hx
    obtain ⟨k, hk⟩ := exists_inRun hN 1
    simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, hk.DD_eq hN]
    have hl : zsh 1 x 0 = (x 0 ^^ k.bodd) := by rw [← hk.letter hN]; simp
    rw [hl, zsh_zsh, h.zsh_iff k, h.zsh_iff (1 + k), Int.bodd_add]
    cases x 0 <;> cases k.bodd <;> simp
  · simp only [FG.up, mem_inter_iff, mem_union, Set.mem_ofPred_eq, mem_preimage, DD_cpl] at hx h'
    have e : cpl x 0 = !x 0 := rfl
    rw [e] at h'
    have := h.disj (DD x)
    cases hx0 : x 0 <;> simp [hx0] at hx h' <;> tauto

/-- Null sets of the derivative. -/
lemma palm_null (hμ : μ ∈ MX) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    Palm μ S = 0 ↔ μ (Bs ∩ Dz ⁻¹' S) = 0 := by
  have := MX.prob hμ
  rw [Palm_apply μ hS, mul_eq_zero, ENNReal.inv_eq_zero]
  simp [measure_ne_top]

/-- Set form.** The derivative of a symmetric law has no lock. -/
theorem Sym.palm_lock (hμ : μ ∈ MX) (h : Sym μ) (hE : Lk E) : Palm μ E = 0 := by
  rw [palm_null hμ hE.meas]
  have h1 := h _ hE.up
  have h2 := h _ hE.up.cpl
  refine measure_mono_null (t := up E ∪ (cpl ⁻¹' up E ∪ Xsᶜ)) ?_
    (measure_union_null h1 (measure_union_null h2 hμ.2.2))
  rintro x ⟨hB, hE'⟩
  by_cases hx : x ∈ Xs
  · have hD : DD x = Dz x := by rw [DD, hd_of_isRS (mem_Bs_iff.mp hB)]
    simp only [up, mem_union, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, DD_cpl,
      cpl_mem_Xs_iff, hx, hD, true_and]
    have hE' : Dz x ∈ E := hE'
    have e : cpl x 0 = !x 0 := rfl
    rw [e]
    cases x 0 <;> simp [hE']
  · exact Or.inr (Or.inr hx)

/-! ### Positive invariant sets and the derivative -/

/-- A positive invariant set meets the run starts in positive mass. -/
lemma Inv.inter_Bs (hμ : μ ∈ MX) (h : Inv A) (hA : μ A ≠ 0) : μ (A ∩ Bs) ≠ 0 := by
  intro h0
  refine hA (measure_mono_null (t := Xsᶜ ∪ ((A ∩ Bs) ∪ zsh (-1) ⁻¹' (A ∩ Bs))) ?_ ?_)
  · intro x hx
    by_cases hX : x ∈ Xs
    · right
      by_cases hB : IsRS x 0
      · exact Or.inl ⟨hx, mem_Bs_iff.mpr hB⟩
      · refine Or.inr ⟨(h.iff _ _).mpr hx, mem_Bs_iff.mpr (isRS_zsh.mpr ?_)⟩
        intro h'
        rw [IsRS, not_not] at hB
        refine noTri_of_mem_Xs hX (-2) ⟨?_, ?_⟩
        · simpa using h'
        · simpa using hB
    · exact Or.inl hX
  · refine measure_union_null hμ.2.2 (measure_union_null h0 ?_)
    rw [(mp_zsh hμ (-1)).measure_preimage (h.meas.inter measurableSet_Bs).nullMeasurableSet]
    exact h0

/-- The derivative charges a set iff the law charges its pull-back. -/
lemma palm_pull (hμ : μ ∈ MX) (h : Inv A) : Palm μ A = 0 ↔ μ (pull A) = 0 := by
  rw [palm_null hμ h.meas]
  have e : pull A ∩ Bs = Xs ∩ (Bs ∩ Dz ⁻¹' A) := by
    ext x
    simp only [pull, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [DD, hd_of_isRS (mem_Bs_iff.mp h3)] at h2; exact ⟨h1, h3, h2⟩
    · rintro ⟨h1, h3, h2⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [DD, hd_of_isRS (mem_Bs_iff.mp h3)]; exact h2
  constructor
  · intro h0
    by_contra hne
    refine h.pull.inter_Bs hμ hne ?_
    rw [e]; exact measure_mono_null inter_subset_right h0
  · intro h0
    refine measure_mono_null (t := (pull A ∩ Bs) ∪ Xsᶜ) ?_
      (measure_union_null (measure_mono_null inter_subset_left h0) hμ.2.2)
    intro x hx
    by_cases hX : x ∈ Xs
    · left; rw [e]; exact ⟨hX, hx⟩
    · exact Or.inr hX

/-! ### No locked-free-free -/

/-- Sign of the lift with letter `c` relative to a lock set: `1`, `-1`, or `0` off the support. -/
noncomputable def sg (E : Set (ℤ → Bool)) (c : Bool) (y : ℤ → Bool) : ℤ :=
  (Im E c).indicator 1 y - (Im (zsh 1 ⁻¹' E) c).indicator 1 y

lemma measurable_sg (hE : Lk E) (c : Bool) : Measurable (sg E c) :=
  (measurable_one.indicator (measurableSet_Im hE.meas c)).sub
    (measurable_one.indicator (measurableSet_Im hE.shift.meas c))

lemma sg_eq (hE : Lk E) {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) :
    (x ∈ E ∧ zsh 1 x ∉ E ∧ sg E c (Dz x) = 1) ∨ (x ∉ E ∧ zsh 1 x ∈ E ∧ sg E c (Dz x) = -1) ∨
      (x ∉ E ∧ zsh 1 x ∉ E ∧ sg E c (Dz x) = 0) := by
  classical
  have h1 : (Dz x ∈ Im E c) ↔ x ∈ E := mem_Im hx
  have h2 : (Dz x ∈ Im (zsh 1 ⁻¹' E) c) ↔ zsh 1 x ∈ E := mem_Im hx
  have h3 := hE.disj x
  simp only [sg, indicator_apply, h1, h2]
  by_cases a : x ∈ E <;> by_cases b : zsh 1 x ∈ E <;> simp [a, b] at h3 ⊢

lemma sg_cases (E : Set (ℤ → Bool)) (c : Bool) (y : ℤ → Bool) :
    sg E c y = 0 ∨ sg E c y = 1 ∨ sg E c y = -1 := by
  classical
  simp only [sg, indicator_apply]; split_ifs <;> simp

lemma sg_step (hE : Lk E) (c : Bool) (y : ℤ → Bool) :
    sg E (!c) (zsh 1 y) = (if y 0 then 1 else -1) * sg E c y := by
  classical
  have a1 := Im_step (A := E) (y := y) c
  have a2 := Im_step (A := zsh 1 ⁻¹' E) (y := y) c
  have e2 : zsh 1 ⁻¹' (zsh 1 ⁻¹' E) = E := by ext x; exact hE.two x
  have e3 : zsh 2 ⁻¹' E = E := by
    ext x; have := hE.two x; rw [zsh_zsh] at this; exact this
  have e4 : zsh 2 ⁻¹' (zsh 1 ⁻¹' E) = zsh 1 ⁻¹' E := by
    ext x; have := hE.two (zsh 1 x); rw [zsh_zsh, zsh_zsh] at this
    simp only [mem_preimage, zsh_zsh]; exact this
  simp only [sg, indicator_apply, a1, a2]
  cases y 0
  · simp only [val]; simp [e2]
  · simp only [val]; simp [e3, e4]

/-- If a law is carried by a one-sided set, then its first and
second derivatives are not both symmetric. -/
theorem no_LFF (hμ : μ ∈ MX) (hA : OneSided A) (h1 : μ Aᶜ = 0) (hs1 : Sym (Palm μ))
    (hs2 : Sym (Palm (Palm μ))) : False := by
  have := MX.prob hμ
  have hM1 := MX.palm_mem hμ
  have hM2 := MX.palm_mem hM1
  have := MX.prob hM1
  have := MX.prob hM2
  have c1 := hs1.map_cpl hM1.2.1
  have c2 := hs2.map_cpl hM2.2.1
  set E := Im A true
  have hE : Lk E := hA.lock true
  have hE' : zsh 1 ⁻¹' E = Im A false := hA.lock_shift true
  -- the lock set and its shift carry `Palm μ`
  have f1 : Palm μ (E ∪ zsh 1 ⁻¹' E)ᶜ = 0 := by
    rw [palm_null hμ (hE.meas.union hE.shift.meas).compl]
    refine measure_mono_null (t := Aᶜ ∪ Xsᶜ) ?_ (measure_union_null h1 hμ.2.2)
    rintro x ⟨hB, hx⟩
    by_contra hc
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
    refine hx ?_
    have hQ : x ∈ Q (x 0) := ⟨hc.2, mem_Bs_iff.mp hB, rfl⟩
    have := (mem_Im (A := A) hQ).mpr hc.1
    cases h : x 0
    · rw [h] at this; right; rw [hE']; exact this
    · rw [h] at this; left; exact this
  have f1c : Palm μ (cpl ⁻¹' (E ∪ zsh 1 ⁻¹' E)ᶜ) = 0 := by
    rw [← Measure.map_apply measurable_cpl' (hE.meas.union hE.shift.meas).compl, c1]; exact f1
  -- both signs are defined, almost surely
  have f2 : ∀ c, Palm (Palm μ) {y | sg E c y = 0} = 0 := fun c => by
    have hm : MeasurableSet {y | sg E c y = 0} := measurable_sg hE c (measurableSet_singleton 0)
    rw [palm_null hM1 hm]
    refine measure_mono_null (t := ((E ∪ zsh 1 ⁻¹' E)ᶜ ∪ cpl ⁻¹' (E ∪ zsh 1 ⁻¹' E)ᶜ) ∪ Xsᶜ) ?_
      (measure_union_null (measure_union_null f1 f1c) hM1.2.2)
    rintro x ⟨hB, hx⟩
    by_contra hc
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage] at hc
    obtain ⟨⟨h2, h3⟩, h4⟩ := hc
    have hQ : x ∈ Q (x 0) := ⟨h4, mem_Bs_iff.mp hB, rfl⟩
    have hx : sg E c (Dz x) = 0 := hx
    by_cases h : x 0 = c
    · rw [h] at hQ
      rcases sg_eq hE hQ with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩
      · omega
      · omega
      · tauto
    · have hQ' := cpl_mem_Q hQ
      rw [show (!x 0) = c by revert h; cases x 0 <;> cases c <;> simp] at hQ'
      rw [← Dz_cpl] at hx
      rcases sg_eq hE hQ' with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩
      · omega
      · omega
      · tauto
  -- the invariant sign
  set ε : (ℤ → Bool) → ℤ := fun y => sg E true y * sg E false y with hε
  have hεm : Measurable ε := (measurable_sg hE true).mul (measurable_sg hE false)
  have hst : ∀ y, sg E true (zsh 1 y) = (if y 0 then 1 else -1) * sg E false y :=
    fun y => sg_step hE false y
  have hsf : ∀ y, sg E false (zsh 1 y) = (if y 0 then 1 else -1) * sg E true y :=
    fun y => sg_step hE true y
  have hεi : ∀ y, ε (zsh 1 y) = ε y := fun y => by
    simp only [hε, hst, hsf]; split_ifs <;> ring
  have hZ : Inv {y | ε y = 1} := .mk' (hεm (measurableSet_singleton 1)) fun y => by
    simp only [Set.mem_ofPred_eq, hεi]
  have f3 := hs2.ae_iff hZ
  -- the lock of the second derivative
  set H : Set (ℤ → Bool) := {y | ε y ≠ 0 ∧ ε (cpl y) ≠ 0 ∧ ε (cpl y) = ε y ∧
    sg E true y * sg E true (cpl y) = 1}
  have hmc : ∀ {f : (ℤ → Bool) → ℤ}, Measurable f → Measurable fun y => f (cpl y) :=
    fun h => h.comp measurable_cpl'
  have key : ∀ y, zsh 1 y ∈ H ↔ ε y ≠ 0 ∧ ε (cpl y) ≠ 0 ∧ ε (cpl y) = ε y ∧
      sg E true y * sg E true (cpl y) = -1 := fun y => by
    simp only [H, Set.mem_ofPred_eq, OM.cpl_zsh, hεi, hst]
    refine and_congr_right fun a1 => and_congr_right fun a2 => and_congr_right fun a3 => ?_
    have e : cpl y 0 = !y 0 := rfl
    simp only [hε] at a1 a2 a3
    rw [e]
    rcases sg_cases E true y with h | h | h <;> rcases sg_cases E false y with h' | h' | h' <;>
      rcases sg_cases E true (cpl y) with g | g | g <;>
      rcases sg_cases E false (cpl y) with g' | g' | g' <;>
      simp only [h, h', g, g'] at a1 a2 a3 ⊢ <;> cases y 0 <;> simp at a1 a2 a3 ⊢
  have hH : Lk H := by
    refine ⟨?_, fun y => ?_, fun y hy h' => ?_⟩
    · exact ((hεm (measurableSet_singleton 0)).compl).inter
        (((hmc hεm) (measurableSet_singleton 0)).compl.inter
          ((measurableSet_eq_fun (hmc hεm) hεm).inter
            (((measurable_sg hE true).mul (hmc (measurable_sg hE true)))
              (measurableSet_singleton 1))))
    · rw [key]
      simp only [OM.cpl_zsh, hεi, hst, H, Set.mem_ofPred_eq]
      refine and_congr_right fun a1 => and_congr_right fun a2 => and_congr_right fun a3 => ?_
      have e : cpl y 0 = !y 0 := rfl
      simp only [hε] at a1 a2 a3
      rw [e]
      rcases sg_cases E true y with h | h | h <;> rcases sg_cases E false y with h' | h' | h' <;>
        rcases sg_cases E true (cpl y) with g | g | g <;>
        rcases sg_cases E false (cpl y) with g' | g' | g' <;>
        simp only [h, h', g, g'] at a1 a2 a3 ⊢ <;> cases y 0 <;> simp at a1 a2 a3 ⊢
    · have := ((key y).mp h').2.2.2
      have := hy.2.2.2
      omega
  have g1 := hs1.palm_lock hM1 hH
  have g2 := hs1.palm_lock hM1 hH.shift
  have f2c : ∀ c, Palm (Palm μ) (cpl ⁻¹' {y | sg E c y = 0}) = 0 := fun c => by
    have hm : MeasurableSet {y | sg E c y = 0} := measurable_sg hE c (measurableSet_singleton 0)
    rw [← Measure.map_apply measurable_cpl' hm, c2]
    exact f2 c
  have : ∀ᵐ y ∂(Palm (Palm μ)), False := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp g1, measure_eq_zero_iff_ae_notMem.mp g2,
      measure_eq_zero_iff_ae_notMem.mp (f2 true), measure_eq_zero_iff_ae_notMem.mp (f2 false),
      measure_eq_zero_iff_ae_notMem.mp (f2c true), measure_eq_zero_iff_ae_notMem.mp (f2c false), f3]
      with y a1 a2 a3 a4 a5 a6 a7
    rw [mem_preimage, key] at a2
    simp only [H, Set.mem_ofPred_eq, mem_preimage, hε] at a1 a2 a3 a4 a5 a6 a7
    rcases sg_cases E true y with h | h | h <;> rcases sg_cases E false y with h' | h' | h' <;>
      rcases sg_cases E true (cpl y) with g | g | g <;>
      rcases sg_cases E false (cpl y) with g' | g' | g' <;>
      simp [h, h', g, g'] at a1 a2 a3 a4 a5 a6 a7
  rw [ae_iff] at this
  simp at this

end FG

end OdometerDichotomy

end

section

namespace OdometerDichotomy

namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics

open OM (cpl_cpl Dz_cpl)

open scoped ENNReal

variable {μ ν : Measure (ℤ → Bool)}

/-! ### The fair expansion -/

open Classical in
/-- The smooth lift with first letter `c`. -/
noncomputable def lf (c : Bool) (y : ℤ → Bool) : ℤ → Bool :=
  if h : y ∈ Xs then (exists_lift_Q h c).choose else fun _ => c

lemma lf_mem {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : lf c y ∈ Q c := by
  rw [lf, dite_eq_left h]; exact (exists_lift_Q h c).choose_spec.1

lemma Dz_lf {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : Dz (lf c y) = y := by
  rw [lf, dite_eq_left h]; exact (exists_lift_Q h c).choose_spec.2

lemma lf_Dz {x : ℤ → Bool} {c : Bool} (h : x ∈ Q c) : lf c (Dz x) = x :=
  have hX : Dz x ∈ Xs := Dz_mem_Xs h.1 h.2.1
  lift_unique (lf_mem hX c) h (Dz_lf hX c)

lemma measurable_lf (c : Bool) : Measurable (lf c) := by
  classical
  intro S hS
  have : lf c ⁻¹' S = Im S c ∪ (Xsᶜ ∩ {_y | (fun _ => c) ∈ S}) := by
    ext y
    by_cases h : y ∈ Xs
    · have h1 := mem_Im (A := S) (lf_mem h c)
      rw [Dz_lf h] at h1
      simp [h, h1]
    · have h1 : y ∉ Im S c := fun h' => h (Im_subset _ h')
      simp [h, h1, lf]
  rw [this]
  exact (measurableSet_Im hS c).union (measurableSet_Xs.compl.inter (MeasurableSet.const _))

/-- Second site of the first run. -/
noncomputable def lg (c : Bool) (y : ℤ → Bool) : ℤ → Bool := zsh 1 (lf c y)

lemma measurable_lg (c : Bool) : Measurable (lg c) := (measurable_zsh 1).comp (measurable_lf c)

lemma lf_step {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) :
    zsh (val (y 0)) (lf c y) = lf (!c) (zsh 1 y) := by
  obtain ⟨h1, h2⟩ := next_mem_Q (lf_mem h c)
  rw [Dz_lf h] at h1 h2
  rw [← h2, lf_Dz h1]

/-- Letter sets. -/
def Lt (b : Bool) : Set (ℤ → Bool) := {y | y 0 = b}

lemma measurableSet_Lt (b : Bool) : MeasurableSet (Lt b) := measurableSet_letter b

/-- The unnormalised fair expansion. -/
noncomputable def ext0 (ν : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  (ν.map (lf false) + ν.map (lf true)) +
    ((ν.restrict (Lt true)).map (lg false) + (ν.restrict (Lt true)).map (lg true))

/-- The fair expansion. -/
noncomputable def ext (ν : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  (ext0 ν univ)⁻¹ • ext0 ν

lemma ext0_apply {S : Set (ℤ → Bool)} (hS : MeasurableSet S) : ext0 ν S =
    (ν (lf false ⁻¹' S) + ν (lf true ⁻¹' S)) +
      (ν (lg false ⁻¹' S ∩ Lt true) + ν (lg true ⁻¹' S ∩ Lt true)) := by
  simp only [ext0, add_apply]
  rw [Measure.map_apply (measurable_lf _) hS, Measure.map_apply (measurable_lf _) hS,
    Measure.map_apply (measurable_lg _) hS, Measure.map_apply (measurable_lg _) hS,
    Measure.restrict_apply (measurable_lg _ hS), Measure.restrict_apply (measurable_lg _ hS)]

lemma ext0_shift (hν : ν ∈ MX) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    ext0 ν (zsh 1 ⁻¹' S) = ext0 ν S := by
  have := MX.prob hν
  have hS1 := measurable_zsh 1 hS
  rw [ext0_apply hS1, ext0_apply hS]
  -- first sites split by the length of the run
  have a1 : ∀ c, ν (lf c ⁻¹' (zsh 1 ⁻¹' S)) =
      ν (zsh 1 ⁻¹' (lf (!c) ⁻¹' S) ∩ Lt false) + ν (lg c ⁻¹' S ∩ Lt true) := fun c => by
    rw [← measure_inter_add_sdiff _ (measurableSet_Lt false)]
    congr 1
    · refine measure_congr ?_
      filter_upwards [ae_Xs hν] with y hy
      refine and_congr_left fun (h0 : y 0 = false) => ?_
      have := lf_step hy c
      rw [h0] at this
      change zsh 1 (lf c y) ∈ S ↔ lf (!c) (zsh 1 y) ∈ S
      rw [← this]; simp [val]
    · congr 1; ext y; simp [Lt, lg]
  have a2 : ∀ c, ν (lg c ⁻¹' (zsh 1 ⁻¹' S) ∩ Lt true) =
      ν (zsh 1 ⁻¹' (lf (!c) ⁻¹' S) ∩ Lt true) := fun c => by
    refine measure_congr ?_
    filter_upwards [ae_Xs hν] with y hy
    refine and_congr_left fun (h0 : y 0 = true) => ?_
    have := lf_step hy c
    rw [h0] at this
    change zsh 1 (zsh 1 (lf c y)) ∈ S ↔ lf (!c) (zsh 1 y) ∈ S
    rw [← this, zsh_zsh]; simp [val]
  have a3 : ∀ c, ν (zsh 1 ⁻¹' (lf (!c) ⁻¹' S) ∩ Lt false) + ν (zsh 1 ⁻¹' (lf (!c) ⁻¹' S) ∩ Lt true)
      = ν (lf (!c) ⁻¹' S) := fun c => by
    rw [← hν.2.1.measure_preimage (measurable_lf (!c) hS).nullMeasurableSet,
      ← measure_inter_add_sdiff (zsh 1 ⁻¹' (lf (!c) ⁻¹' S)) (measurableSet_Lt false)]
    congr 2; ext y; simp [Lt]
  rw [a1, a1, a2, a2]
  have b1 := a3 false
  have b2 := a3 true
  simp only [Bool.not_false, Bool.not_true] at b1 b2 ⊢
  rw [← b1, ← b2]; ring

lemma ext0_univ (hν : ν ∈ MX) : ext0 ν univ ≠ 0 ∧ ext0 ν univ ≠ ∞ := by
  have := MX.prob hν
  rw [ext0_apply MeasurableSet.univ]
  simp only [preimage_univ, measure_univ]
  refine ⟨by simp, ?_⟩
  exact ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩⟩

lemma ext_mem (hν : ν ∈ MX) : ext ν ∈ MX := by
  obtain ⟨h0, h1⟩ := ext0_univ hν
  refine ⟨⟨?_⟩, ⟨measurable_zsh 1, Measure.ext fun S hS => ?_⟩, ?_⟩
  · rw [ext, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]
  · rw [Measure.map_apply (measurable_zsh 1) hS, ext, smul_apply, smul_apply, ext0_shift hν hS]
  · rw [ext, smul_apply, smul_eq_mul, ext0_apply measurableSet_Xs.compl]
    have h : ∀ c, ν (lf c ⁻¹' Xsᶜ) = 0 := fun c =>
      measure_mono_null (t := Xsᶜ) (fun y hy h => hy (lf_mem h c).1) hν.2.2
    have h' : ∀ c, ν (lg c ⁻¹' Xsᶜ ∩ Lt true) = 0 := fun c =>
      measure_mono_null (t := Xsᶜ) (fun y hy h => hy.1 (zsh_mem_Xs (lf_mem h c).1 1)) hν.2.2
    rw [h, h, h', h']; simp

lemma lf_not {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : cpl (lf c y) = lf (!c) y := by
  have := lf_Dz (cpl_mem_Q (lf_mem h c))
  rw [Dz_cpl, Dz_lf h] at this; exact this.symm

lemma ext_cpl (hν : ν ∈ MX) : (ext ν).map cpl = ext ν := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_cpl' hS, ext, smul_apply, smul_apply,
    ext0_apply (measurable_cpl' hS), ext0_apply hS]
  have h1 : ∀ c, ν (lf c ⁻¹' (cpl ⁻¹' S)) = ν (lf (!c) ⁻¹' S) := fun c => by
    refine measure_congr ?_
    filter_upwards [ae_Xs hν] with y hy
    change cpl (lf c y) ∈ S ↔ _; rw [lf_not hy]; rfl
  have h2 : ∀ c, ν (lg c ⁻¹' (cpl ⁻¹' S) ∩ Lt true) = ν (lg (!c) ⁻¹' S ∩ Lt true) := fun c => by
    refine measure_congr ?_
    filter_upwards [ae_Xs hν] with y hy
    refine and_congr_left fun _ => ?_
    change cpl (zsh 1 (lf c y)) ∈ S ↔ _; rw [OM.cpl_zsh, lf_not hy]; rfl
  rw [h1, h1, h2, h2]; simp only [Bool.not_false, Bool.not_true]
  rw [add_comm (ν (lf true ⁻¹' S)), add_comm (ν (lg true ⁻¹' S ∩ Lt true))]

lemma Palm_ext (hν : ν ∈ MX) : Palm (ext ν) = ν := by
  have := MX.prob hν
  obtain ⟨h0, h1⟩ := ext0_univ hν
  have key : ∀ S, MeasurableSet S → ext0 ν (Bs ∩ Dz ⁻¹' S) = 2 * ν S := fun S hS => by
    rw [ext0_apply (measurableSet_Bs.inter (measurable_Dz hS))]
    have e1 : ∀ c, ν (lf c ⁻¹' (Bs ∩ Dz ⁻¹' S)) = ν S := fun c => by
      refine measure_congr ?_
      filter_upwards [ae_Xs hν] with y hy
      change (lf c y ∈ Bs ∧ Dz (lf c y) ∈ S) ↔ y ∈ S
      rw [Dz_lf hy, mem_Bs_iff]; exact and_iff_right (lf_mem hy c).2.1
    have e2 : ∀ c, ν (lg c ⁻¹' (Bs ∩ Dz ⁻¹' S) ∩ Lt true) = 0 := fun c => by
      refine measure_mono_null (t := Xsᶜ) (fun y hy hX => ?_) hν.2.2
      obtain ⟨⟨h3, -⟩, h4⟩ := hy
      have h4 : y 0 = true := h4
      have hQ := lf_mem hX c
      have h3 : IsRS (zsh 1 (lf c y)) 0 := mem_Bs_iff.mp h3
      rw [isRS_zsh] at h3
      refine h3 ?_
      have : Dz (lf c y) 0 = true := by rw [Dz_lf hX, h4]
      simpa [Dz] using this
    rw [e1, e1, e2, e2]; ring
  refine Measure.ext fun S hS => ?_
  have k1 := key univ MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at k1
  rw [Palm_apply _ hS, ext, smul_apply, smul_apply, key S hS, k1, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), inv_inv]
  calc ext0 ν univ * 2⁻¹ * ((ext0 ν univ)⁻¹ * (2 * ν S))
      = (ext0 ν univ * (ext0 ν univ)⁻¹) * (2⁻¹ * 2) * ν S := by ring
    _ = ν S := by
      rw [ENNReal.mul_inv_cancel h0 h1, ENNReal.inv_mul_cancel (by simp) (by simp)]; simp

/-! ### Weak limits in `MX` -/

variable {ι : Type*} {L : Filter ι} [NeBot L] {m : ι → ProbabilityMeasure (ℤ → Bool)}
  {l : ProbabilityMeasure (ℤ → Bool)}

lemma isClopen_wd (a : ℤ) (n : ℕ) (p : List Bool → Prop) :
    IsClopen {x : ℤ → Bool | p (wd x a n)} := by
  have hf : Continuous fun x : ℤ → Bool => (fun i : Fin n => x (a + i)) :=
    continuous_pi fun i => continuous_apply _
  exact (isClopen_discrete {v : Fin n → Bool | p (List.ofFn v)}).preimage hf

/-- `MX` is weakly closed. -/
theorem MX_of_tendsto (h : Tendsto m L (𝓝 l)) (hm : ∀ i, (m i : Measure (ℤ → Bool)) ∈ MX) :
    (l : Measure (ℤ → Bool)) ∈ MX := by
  refine ⟨inferInstance, ⟨measurable_zsh 1, ?_⟩, ?_⟩
  · have : IsProbabilityMeasure ((l : Measure (ℤ → Bool)).map (zsh 1)) :=
      ⟨by rw [Measure.map_apply (measurable_zsh 1) MeasurableSet.univ]; simp⟩
    refine TwoSided.ext_of_segCylinder fun a n w => ?_
    have hc := TwoSided.isClopen_segCylinder a w
    have hm' := TwoSided.measurableSet_segCylinder a w
    rw [Measure.map_apply (measurable_zsh 1) hm']
    refine (measureReal_eq_measureReal_iff).mp ?_
    refine tendsto_nhds_unique (BD.tendsto_real h (hc.preimage (OM.continuous_zsh 1)))
      ((BD.tendsto_real h hc).congr fun i => ?_)
    rw [measureReal_def, measureReal_def, (hm i).2.1.measure_preimage hm'.nullMeasurableSet]
  · have : Xsᶜ ⊆ ⋃ q : ℤ × ℕ, {x | ¬ Smooth (wd x q.1 q.2)} := by
      intro x hx
      simp only [Xs, mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨a, n, h⟩ := hx
      exact mem_iUnion.mpr ⟨(a, n), h⟩
    refine measure_mono_null this (measure_iUnion_null fun q => ?_)
    have h1 := BD.tendsto_real h (isClopen_wd q.1 q.2 fun w => ¬ Smooth w)
    have h0 : ∀ i, (m i : Measure (ℤ → Bool)).real {x | ¬ Smooth (wd x q.1 q.2)} = 0 :=
      fun i => (measureReal_eq_zero_iff).mpr
        (measure_mono_null (t := Xsᶜ) (fun x hx (hX : x ∈ Xs) => hx (hX _ _)) (hm i).2.2)
    simp only [h0] at h1
    exact (measureReal_eq_zero_iff).mp (tendsto_nhds_unique h1 tendsto_const_nhds)

/-- The derivative is weakly continuous on `MX`. -/
theorem tendsto_palm (h : Tendsto m L (𝓝 l)) (hm : ∀ i, (m i : Measure (ℤ → Bool)) ∈ MX) :
    ∃ (l' : ProbabilityMeasure (ℤ → Bool)) (m' : ι → ProbabilityMeasure (ℤ → Bool)),
      (l' : Measure (ℤ → Bool)) = Palm l ∧ (∀ i, (m' i : Measure (ℤ → Bool)) = Palm (m i)) ∧
        Tendsto m' L (𝓝 l') := by
  have hl := MX_of_tendsto h hm
  refine ⟨⟨Palm l, MX.prob (MX.palm_mem hl)⟩, fun i => ⟨Palm (m i), MX.prob (MX.palm_mem (hm i))⟩,
    rfl, fun _ => rfl, ?_⟩
  refine TwoSided.tendsto_iff_forall_segCylinder.mpr fun a n w => ?_
  have hc := TwoSided.isClopen_segCylinder a w
  have hms := TwoSided.measurableSet_segCylinder a w
  have hB : (l : Measure (ℤ → Bool)).real Bs ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hl, measure_ne_top _ _⟩
  have h2 := ((BD.tendsto_real h OM.isClopen_Bs).inv₀ hB).mul
    (BD.tendsto_real h (OM.isClopen_Bs.inter (hc.preimage OM.continuous_Dz)))
  simp only [← Palm_real _ hms] at h2
  exact NNReal.tendsto_coe.mp h2

theorem tendsto_palm_iter (j : ℕ) (h : Tendsto m L (𝓝 l))
    (hm : ∀ i, (m i : Measure (ℤ → Bool)) ∈ MX) :
    ∃ (l' : ProbabilityMeasure (ℤ → Bool)) (m' : ι → ProbabilityMeasure (ℤ → Bool)),
      (l' : Measure (ℤ → Bool)) = Palm^[j] l ∧
      (∀ i, (m' i : Measure (ℤ → Bool)) = Palm^[j] (m i)) ∧ Tendsto m' L (𝓝 l') := by
  induction j generalizing m l with
  | zero => exact ⟨l, m, rfl, fun _ => rfl, h⟩
  | succ j ih =>
    obtain ⟨l1, m1, e1, e2, h1⟩ := tendsto_palm h hm
    obtain ⟨l2, m2, e3, e4, h2⟩ := ih h1 fun i => by rw [e2]; exact MX.palm_mem (hm i)
    refine ⟨l2, m2, by rw [e3, e1, Function.iterate_succ_apply], fun i => ?_, h2⟩
    rw [e4, e2, Function.iterate_succ_apply]

/-! ### Existence and uniqueness -/

/-- All derivatives are complement-invariant. -/
def AllSym (μ : Measure (ℤ → Bool)) : Prop := ∀ j, (Palm^[j] μ).map cpl = Palm^[j] μ

theorem exists_nu : ∃ μ ∈ MX, AllSym μ := by
  obtain ⟨μ0, h0⟩ := LL_nonempty
  have h0 := LL_subset_MX h0
  have hM : ∀ n, ext^[n] μ0 ∈ MX := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => rw [Function.iterate_succ_apply']; exact ext_mem ih
  have hP : ∀ j n, Palm^[j] (ext^[n + j] μ0) = ext^[n] μ0 := fun j => by
    induction j with
    | zero => intro n; rfl
    | succ j ih =>
      intro n
      rw [Function.iterate_succ_apply, ← add_assoc, Function.iterate_succ_apply', Palm_ext (hM _),
        ih]
  let m : ℕ → ProbabilityMeasure (ℤ → Bool) := fun n => ⟨ext^[n] μ0, MX.prob (hM n)⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨l, -, hl⟩ := isCompact_univ.ultrafilter_le_nhds (U.map m) (by simp)
  have hl : Tendsto m U (𝓝 l) := hl
  refine ⟨l, MX_of_tendsto hl hM, fun j => ?_⟩
  obtain ⟨l', m', e1, e2, h'⟩ := tendsto_palm_iter j hl hM
  rw [← e1]
  have : IsProbabilityMeasure ((l' : Measure (ℤ → Bool)).map cpl) :=
    ⟨by rw [Measure.map_apply measurable_cpl' MeasurableSet.univ]; simp⟩
  refine TwoSided.ext_of_segCylinder fun a n w => ?_
  have hc := TwoSided.isClopen_segCylinder a w
  have hms := TwoSided.measurableSet_segCylinder a w
  rw [Measure.map_apply measurable_cpl' hms]
  refine (measureReal_eq_measureReal_iff).mp ?_
  refine tendsto_nhds_unique (BD.tendsto_real h' (hc.preimage OM.continuous_cpl))
    ((BD.tendsto_real h' hc).congr' ?_)
  filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop (j + 1))] with i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = (n + 1) + j := ⟨i - (j + 1), by omega⟩
  have e : (m' (n + 1 + j) : Measure (ℤ → Bool)) = ext (ext^[n] μ0) := by
    rw [e2]; exact (hP j (n + 1)).trans (Function.iterate_succ_apply' _ _ _)
  rw [e, measureReal_def, measureReal_def, ← Measure.map_apply measurable_cpl' hms, ext_cpl (hM n)]

lemma pl_of_allSym (hμ : μ ∈ MX) (hs : AllSym μ) (m : ℕ) (u : Fin m → Fin 3) (c : Bool) :
    pl μ m u c = (1 / 3) ^ m / 2 := by
  have := MX.prob hμ
  have h1 := cor_2_6 hμ hs m u
  have h2 := pm_eq (μ := μ) m u
  have h3 := pl_symm (ν := μ) (hs 0) m u false
  simp only [Bool.not_false] at h3
  cases c <;> linarith

/-- **Uniqueness.** Two laws with the same address-letter tables are equal. -/
theorem eq_of_pl (hμ : μ ∈ MX) (hν : ν ∈ MX) (h : ∀ m u c, pl μ m u c = pl ν m u c) : μ = ν := by
  classical
  have := MX.prob hμ
  have := MX.prob hν
  refine TwoSided.ext_of_segCylinder fun a n w => ?_
  set S := TwoSided.segCylinder a w
  have hS : MeasurableSet S := TwoSided.measurableSet_segCylinder a w
  refine (measureReal_eq_measureReal_iff).mp ?_
  set R := a.natAbs + n with hR
  -- good labels at depth `m`
  let J : (m : ℕ) → Finset ((Fin m → Fin 3) × Bool) := fun m => Finset.univ.filter fun q =>
    ∃ x ∈ Xs, addr m x = q.1 ∧ x 0 = q.2 ∧ x ∉ Short m R ∧ x ∈ S
  let T : ℕ → Set (ℤ → Bool) := fun m => {x | (addr m x, x 0) ∈ J m}
  have hT : ∀ m, MeasurableSet (T m) := fun m =>
    ((measurable_addr m).prodMk (measurable_pi_apply 0)) (J m).measurableSet
  have key : ∀ m x, x ∈ Xs → x ∉ Short m R → (x ∈ S ↔ x ∈ T m) := by
    intro m x hx hs
    simp only [T, J, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨x, hx, rfl, rfl, hs, h⟩, ?_⟩
    rintro ⟨y, hy, h1, h2, -, h4⟩
    have := (addr_eq m hx hy h1.symm).2.2
    simp only [Short, Set.mem_ofPred_eq, not_or, not_lt] at hs
    simp only [S, TwoSided.mem_segCylinder] at h4 ⊢
    intro i
    have hi := i.2
    have h5 := this (a + i) (by omega) (by omega)
    rw [h2] at h5
    rw [← h4 i]; exact (Bool.xor_left_inj).mp h5
  have est : ∀ {μ : Measure (ℤ → Bool)}, μ ∈ MX → ∀ m,
      |μ.real S - μ.real (T m)| ≤ μ.real (Short m R) := fun {μ} hμ m => by
    have := MX.prob hμ
    refine (abs_measureReal_sub_le_measureReal_symmDiff hS.nullMeasurableSet
      (hT m).nullMeasurableSet).trans ?_
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs hμ] with x hx h1
    by_contra h2
    have := key m x hx h2
    rcases h1 with h1 | h1
    · exact h1.2 (this.mp h1.1)
    · exact h1.2 (this.mpr h1.1)
  have hTe : ∀ m, μ.real (T m) = ν.real (T m) := fun m => by
    have : ∀ {μ : Measure (ℤ → Bool)}, μ ∈ MX → μ.real (T m) = ∑ q ∈ J m, pl μ m q.1 q.2 :=
      fun {μ} hμ => by
        have := MX.prob hμ
        have e : T m = ⋃ q ∈ J m, {x | addr m x = q.1 ∧ x 0 = q.2} := by
          ext x; simp only [T, mem_iUnion, Set.mem_ofPred_eq, exists_prop]
          exact ⟨fun h => ⟨_, h, rfl, rfl⟩, fun ⟨q, h, h1, h2⟩ => by rw [h1, h2]; exact h⟩
        rw [e, measureReal_biUnion_finset]
        · rfl
        · rintro q _ q' _ hq
          refine disjoint_left.mpr fun x h1 h2 => hq ?_
          exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
        · exact fun q _ => (measurableSet_addr m q.1).inter (measurableSet_letter q.2)
    rw [this hμ, this hν]; exact Finset.sum_congr rfl fun q _ => h m q.1 q.2
  have hlim := (tendsto_short hμ R).add (tendsto_short hν R)
  rw [add_zero] at hlim
  have : |μ.real S - ν.real S| ≤ 0 := ge_of_tendsto' hlim fun m => by
    have h1 := abs_le.mp (est hμ m)
    have h2 := abs_le.mp (est hν m)
    rw [hTe m] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- **The symmetric law `ν`.** -/
noncomputable def nu : Measure (ℤ → Bool) := exists_nu.choose

lemma nu_mem : nu ∈ MX := exists_nu.choose_spec.1

lemma nu_allSym : AllSym nu := exists_nu.choose_spec.2

/-- The only law with all derivatives complement-invariant is `ν`. -/
theorem eq_nu (hμ : μ ∈ MX) (hs : AllSym μ) : μ = nu :=
  eq_of_pl hμ nu_mem fun m u c => by
    rw [pl_of_allSym hμ hs, pl_of_allSym nu_mem nu_allSym]

lemma AllSym.palm (h : AllSym μ) : AllSym (Palm μ) := fun j => by
  rw [← Function.iterate_succ_apply]; exact h (j + 1)

/-- `ν` is a fixed point of the derivative. -/
theorem Palm_nu : Palm nu = nu := eq_nu (MX.palm_mem nu_mem) nu_allSym.palm

end FG

end OdometerDichotomy

end

section

namespace OdometerDichotomy

namespace FG

open TT TZ Set MeasureTheory Filter Topology ProbabilityTheory

open OM (cpl_cpl Dz_cpl)

open MeasurableSpace (invariants invariants_le)

open scoped ENNReal

variable {μ ξ : Measure (ℤ → Bool)} {A E : Set (ℤ → Bool)}

/-! ### Ergodic laws -/

lemma erg_or (he : Ergodic (zsh 1) ξ) (hA : Inv A) : ξ A = 0 ∨ ξ Aᶜ = 0 :=
  he.toPreErgodic.measure_self_or_compl_eq_zero hA.1.nullMeasurableSet (by rw [hA.2])

lemma erg_mk {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → α}
    (hf : MeasurePreserving f m m)
    (h : ∀ S, MeasurableSet S → f ⁻¹' S = S → m S = 0 ∨ m Sᶜ = 0) : Ergodic f m := by
  refine .of_preimage_eq hf fun S hS hfS => ?_
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases h S hS hfS with h | h
  · exact .inl (ae_eq_empty.2 h)
  · exact .inr (ae_eq_univ.2 h)

/-- The derivative of an ergodic law is ergodic. -/
theorem palm_ergodic (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) : Ergodic (zsh 1) (Palm ξ) := by
  refine erg_mk (MX.palm_mem hξ).2.1 fun S hS hfS => ?_
  have hI : Inv S := ⟨hS, hfS⟩
  rw [palm_pull hξ hI, palm_pull hξ hI.compl]
  rcases erg_or he hI.pull with h | h
  · exact .inl h
  · exact .inr (measure_mono_null (t := (pull S)ᶜ) (fun x hx hx' => hx.2 hx'.2) h)

/-! ### The base system -/

/-- The first-return map to the run starts. -/
def fr (x : ℤ → Bool) : ℤ → Bool := zsh (val (Dz x 0)) x

/-- The base measure. -/
noncomputable def mB (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) := (μ Bs)⁻¹ • μ.restrict Bs

lemma palm_eq_map (μ : Measure (ℤ → Bool)) : Palm μ = (mB μ).map Dz := by
  rw [Palm, mB, Measure.map_smul]
  exact measurable_Dz.aemeasurable

lemma mB_apply (μ : Measure (ℤ → Bool)) (S : Set (ℤ → Bool)) :
    mB μ S = (μ Bs)⁻¹ * μ (S ∩ Bs) := by
  rw [mB, smul_apply, Measure.restrict_apply' measurableSet_Bs, smul_eq_mul]

lemma fr_eq (x : ℤ → Bool) : fr x = if x 0 = x 1 then zsh 2 x else zsh 1 x := by
  unfold fr Dz
  by_cases h : x 0 = x 1 <;> simp [h, val]

lemma measurable_fr : Measurable fr := by
  have : fr = fun x => if x 0 = x 1 then zsh 2 x else zsh 1 x := funext fr_eq
  rw [this]
  exact Measurable.ite (measurableSet_two (· = ·) 0 1) (measurable_zsh 2) (measurable_zsh 1)

/-- The return map sends run starts to run starts and flips the letter; on the derivative it is the
shift. -/
lemma fr_spec {x : ℤ → Bool} {c : Bool} (hx : x ∈ Q c) :
    fr x ∈ Q (!c) ∧ Dz (fr x) = zsh 1 (Dz x) := next_mem_Q hx

/-- **The base measure is invariant under the return map.** -/
theorem base_mp (hμ : μ ∈ MX) : MeasurePreserving fr (mB μ) (mB μ) := by
  refine ⟨measurable_fr, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply measurable_fr hS, mB_apply, mB_apply]
  congr 1
  have hP : MeasurableSet {x : ℤ → Bool | x 0 = x 1} := measurableSet_two (· = ·) 0 1
  have hP' : MeasurableSet {x : ℤ → Bool | x (-2) = x (-1)} := measurableSet_two (· = ·) (-2) (-1)
  rw [← measure_inter_add_sdiff _ hP, ← measure_inter_add_sdiff (S ∩ Bs) hP',
    ← (mp_zsh hμ 2).measure_preimage ((hS.inter measurableSet_Bs).inter hP').nullMeasurableSet,
    ← (mp_zsh hμ 1).measure_preimage ((hS.inter measurableSet_Bs).diff hP').nullMeasurableSet]
  congr 1
  · refine measure_congr ?_
    filter_upwards [ae_Xs hμ] with x hx
    have hN := noTri_of_mem_Xs hx
    have n1 := hN (-1)
    have n2 := hN 0
    norm_num at n1 n2
    change ((fr x ∈ S ∧ x (-1) ≠ x 0) ∧ x 0 = x 1) ↔
      ((zsh 2 x ∈ S ∧ x (-1 + 2) ≠ x (0 + 2)) ∧ x (-2 + 2) = x (-1 + 2))
    simp only [show (-1 + 2 : ℤ) = 1 by norm_num, show (0 + 2 : ℤ) = 2 by norm_num,
      show (-2 + 2 : ℤ) = 0 by norm_num]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; rw [fr_eq, ite_eq_left c] at a; exact ⟨⟨a, n2 c⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩
      rw [fr_eq, ite_eq_left c]; exact ⟨⟨a, fun h => n1 h c⟩, c⟩
  · refine congrArg _ ?_
    ext x
    change ((fr x ∈ S ∧ x (-1) ≠ x 0) ∧ ¬ x 0 = x 1) ↔
      ((zsh 1 x ∈ S ∧ x (-1 + 1) ≠ x (0 + 1)) ∧ ¬ x (-2 + 1) = x (-1 + 1))
    norm_num
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; rw [fr_eq, ite_eq_right c] at a; exact ⟨⟨a, c⟩, b⟩
    · rintro ⟨⟨a, b⟩, c⟩; rw [fr_eq, ite_eq_right b]; exact ⟨⟨a, c⟩, b⟩

/-! ### The derivative of a mixture -/

/-- If `μ` is the average of the ergodic laws `κ a`, then `Dμ` is the average of
the ergodic laws `D(κ a)` with the positive weights `κ a (B) / μ(B)`. -/
theorem palm_decomp {α : Type*} [MeasurableSpace α] {π : Measure α} {κ : Kernel α (ℤ → Bool)}
    [IsMarkovKernel κ] (hμ : μ ∈ MX) (h : π.bind κ = μ) (he : ∀ᵐ a ∂π, Ergodic (zsh 1) (κ a)) :
    (∀ᵐ a ∂π, κ a ∈ MX ∧ κ a Bs / μ Bs ≠ 0) ∧ ∃ κ' : Kernel α (ℤ → Bool), IsMarkovKernel κ' ∧
      (∀ᵐ a ∂π, κ' a = Palm (κ a)) ∧ (∀ᵐ a ∂π, Ergodic (zsh 1) (κ' a)) ∧
      (π.withDensity fun a => κ a Bs / μ Bs).bind κ' = Palm μ := by
  classical
  have := MX.prob hμ
  have hM : ∀ᵐ a ∂π, κ a ∈ MX := by
    have h1 : ∀ᵐ x ∂(π.bind κ), x ∈ Xs := by rw [h]; exact ae_Xs hμ
    filter_upwards [he, Measure.ae_ae_of_ae_comp h1] with a h2 h3
    exact ⟨inferInstance, h2.toMeasurePreserving, h3⟩
  have hB : Measurable fun a => κ a Bs := κ.measurable_coe measurableSet_Bs
  let κ0 : Kernel α (ℤ → Bool) := ⟨fun a => Palm (κ a), Measure.measurable_of_measurable_coe _
    fun S hS => by
      simp only [Palm_apply _ hS]
      exact hB.inv.mul (κ.measurable_coe (measurableSet_Bs.inter (measurable_Dz hS)))⟩
  have hs : MeasurableSet {a | κ a Bs ≠ 0} := (hB (measurableSet_singleton 0)).compl
  let κ' : Kernel α (ℤ → Bool) := Kernel.piecewise hs κ0 (Kernel.const α (Measure.dirac fun _ => true))
  have e1 : ∀ a, κ a Bs ≠ 0 → κ' a = Palm (κ a) := fun a ha => by
    simp only [κ', Kernel.piecewise_apply]; exact ite_eq_left ha
  have e2 : ∀ᵐ a ∂π, κ' a = Palm (κ a) := by
    filter_upwards [hM] with a ha; exact e1 a (MX.Bs_pos ha)
  refine ⟨?_, κ', ⟨fun a => ?_⟩, e2, ?_, ?_⟩
  · filter_upwards [hM] with a ha
    exact ⟨ha, (ENNReal.div_pos (MX.Bs_pos ha) (measure_ne_top _ _)).ne'⟩
  · by_cases ha : κ a Bs = 0
    · have : κ' a = Measure.dirac fun _ => true := by
        simp only [κ', Kernel.piecewise_apply]; exact ite_eq_right (by simpa using ha)
      rw [this]; infer_instance
    · rw [e1 a ha]
      refine ⟨?_⟩
      rw [Palm_apply _ .univ, preimage_univ, inter_univ, ENNReal.inv_mul_cancel ha (measure_ne_top _ _)]
  · filter_upwards [e2, hM, he] with a h1 h2 h3
    rw [h1]; exact palm_ergodic h2 h3
  · refine Measure.ext fun S hS => ?_
    have hm := measurableSet_Bs.inter (measurable_Dz hS)
    rw [Measure.bind_apply hS κ'.aemeasurable, lintegral_withDensity_eq_lintegral_mul _
      (hB.div_const _) (κ'.measurable_coe hS), Palm_apply μ hS]
    conv_rhs => rw [← h, Measure.bind_apply hm κ.aemeasurable, h]
    rw [← lintegral_const_mul _ (κ.measurable_coe hm)]
    refine lintegral_congr_ae ?_
    filter_upwards [e2, hM] with a h1 h2
    rw [Pi.mul_apply, h1, Palm_apply _ hS, ENNReal.div_eq_inv_mul, mul_assoc, ← mul_assoc (κ a Bs),
      ENNReal.mul_inv_cancel (MX.Bs_pos h2) (measure_ne_top _ _), one_mul]

/-- The components of `μ` as a kernel. -/
noncomputable def cK (μ : Measure (ℤ → Bool)) [IsFiniteMeasure μ] : Kernel (ℤ → Bool) (ℤ → Bool) :=
  ⟨fun ω => cmp μ ω, (condExpKernel μ (invariants (zsh 1))).measurable.mono (invariants_le _) le_rfl⟩

/-- The kernel of the ergodic decomposition is a Markov kernel. -/
instance [IsFiniteMeasure μ] : IsMarkovKernel (cK μ) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (condExpKernel μ (invariants (zsh 1)) ω))⟩

lemma bind_cK [IsFiniteMeasure μ] : μ.bind (cK μ) = μ := bind_condExpKernel_invariants (zsh 1)

lemma cK_ergodic (hμ : μ ∈ MX) [IsFiniteMeasure μ] : ∀ᵐ ω ∂μ, Ergodic (zsh 1) (cK μ ω) :=
  hμ.2.1.ae_ergodic_condExpKernel

lemma cK_mem (hμ : μ ∈ MX) [IsFiniteMeasure μ] : ∀ᵐ ω ∂μ, cK μ ω ∈ MX := by
  filter_upwards [(palm_decomp hμ bind_cK (cK_ergodic hμ)).1] with ω h using h.1

/-- Null sets.** A property of almost every component of `Dμ` holds for `Dξ`, for
almost every component `ξ` of `μ`. -/
theorem palm_components (hμ : μ ∈ MX) [IsFiniteMeasure μ] [IsFiniteMeasure (Palm μ)]
    {p : Measure (ℤ → Bool) → Prop} (hp : ∀ᵐ ω ∂Palm μ, p (cmp (Palm μ) ω)) :
    ∀ᵐ ω ∂μ, p (Palm (cmp μ ω)) := by
  obtain ⟨h1, κ', hm, h2, h3, h4⟩ := palm_decomp hμ bind_cK (cK_ergodic hμ)
  have hd : Measurable fun ω => cK μ ω Bs / μ Bs :=
    ((cK μ).measurable_coe measurableSet_Bs).div_const _
  have h5 := (MX.palm_mem hμ).2.1.ae_of_ae_condExpKernel h4
    ((withDensity_absolutelyContinuous _ _).ae_le h3) hp
  rw [ae_withDensity_iff hd] at h5
  filter_upwards [h5, h1, h2] with ω a b c
  have := a b.2; rwa [c] at this

/-! ### Locks -/

/-- `f` is a lock of `η`: a sign function with `f ∘ S = -f` almost surely. -/
def IsLock (η : Measure (ℤ → Bool)) (f : (ℤ → Bool) → ℤ) : Prop :=
  Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧ ∀ᵐ x ∂η, f (zsh 1 x) = - f x

/-- `η` is locked if it has a lock, and free otherwise. -/
def Locked (η : Measure (ℤ → Bool)) : Prop := ∃ f, IsLock η f

lemma ae_all_zsh (hξ : ξ ∈ MX) {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂ξ, p x) :
    ∀ᵐ x ∂ξ, ∀ k : ℤ, p (zsh k x) :=
  ae_all_iff.2 fun k => (mp_zsh hξ k).quasiMeasurePreserving.ae h

lemma Locked.exists_lk (hξ : ξ ∈ MX) (h : Locked ξ) : ∃ E, Lk E ∧ ξ E ≠ 0 := by
  have := MX.prob hξ
  obtain ⟨f, hm, hs, ha⟩ := h
  set E : Set (ℤ → Bool) := {x | ∀ k : ℤ, f (zsh (2 * k) x) = 1 ∧ f (zsh (2 * k + 1) x) = -1}
  have hE : MeasurableSet E := by
    have : E = ⋂ k : ℤ, ((zsh (2 * k)) ⁻¹' (f ⁻¹' {1})) ∩ ((zsh (2 * k + 1)) ⁻¹' (f ⁻¹' {-1})) := by
      ext x; simp [E]
    rw [this]
    exact .iInter fun k => (measurable_zsh _ (hm (measurableSet_singleton _))).inter
      (measurable_zsh _ (hm (measurableSet_singleton _)))
  have hL : Lk E := by
    refine ⟨hE, fun x => ?_, fun x hx h' => ?_⟩
    · simp only [E, Set.mem_ofPred_eq, zsh_zsh]
      constructor
      · intro h k; have := h (k - 1)
        rwa [show 2 * (k - 1) + (1 + 1) = 2 * k by ring,
          show 2 * (k - 1) + 1 + (1 + 1) = 2 * k + 1 by ring] at this
      · intro h k; have := h (k + 1)
        rwa [show 2 * (k + 1) = 2 * k + (1 + 1) by ring,
          show 2 * k + (1 + 1) + 1 = 2 * k + 1 + (1 + 1) by ring] at this
    · have a := (hx 0).2
      have b := (h' 0).1
      rw [zsh_zsh] at b; norm_num at a b; omega
  refine ⟨E, hL, fun h0 => ?_⟩
  have h1 : ξ (zsh 1 ⁻¹' E) = 0 := by
    rw [(mp_zsh hξ 1).measure_preimage hE.nullMeasurableSet]; exact h0
  have h2 : ξ univ = 0 := by
    refine measure_mono_null (t := E ∪ zsh 1 ⁻¹' E ∪ {x | ¬ ∀ k : ℤ, f (zsh 1 (zsh k x)) = - f (zsh k x)})
      (fun x _ => ?_) (measure_union_null (measure_union_null h0 h1) (ae_all_zsh hξ ha))
    by_cases hx : ∀ k : ℤ, f (zsh 1 (zsh k x)) = - f (zsh k x)
    · left
      have hx' : ∀ k : ℤ, f (zsh (k + 1) x) = - f (zsh k x) := fun k => by
        rw [← hx k, zsh_zsh, add_comm]
      have h2 : ∀ k : ℤ, f (zsh (2 * k) x) = f x := fun k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ i ih =>
          rw [show 2 * ((i : ℤ) + 1) = 2 * i + 1 + 1 by ring, hx', hx', neg_neg, ih]
        | pred i ih =>
          rw [← ih, show 2 * (-(i : ℤ)) = 2 * (-(i : ℤ) - 1) + 1 + 1 by ring, hx', hx', neg_neg]
      rcases hs x with h | h
      · left; intro k; rw [hx', h2, h]; exact ⟨rfl, rfl⟩
      · right; intro k
        rw [zsh_zsh, zsh_zsh, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h2, hx', h2, h]
        exact ⟨rfl, rfl⟩
    · exact .inr hx
  simp at h2

lemma Lk.locked (he : Ergodic (zsh 1) ξ) (hE : Lk E) (h0 : ξ E ≠ 0) : Locked ξ := by
  classical
  have hI : Inv (E ∪ zsh 1 ⁻¹' E) := .mk' (hE.meas.union (measurable_zsh 1 hE.meas)) fun x => by
    simp only [mem_union, mem_preimage, hE.two]; exact or_comm
  have h1 : ξ (E ∪ zsh 1 ⁻¹' E)ᶜ = 0 := (erg_or he hI).resolve_left fun h =>
    h0 (measure_mono_null subset_union_left h)
  refine ⟨fun x => if x ∈ E then 1 else -1, measurable_const.ite hE.meas measurable_const,
    fun x => by by_cases h : x ∈ E <;> simp [h], ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with x hx
  rw [notMem_compl_iff] at hx
  by_cases h : x ∈ E
  · simp [h, hE.disj x h]
  · have : zsh 1 x ∈ E := hx.resolve_left h
    simp [h, this]

lemma one_full (he : Ergodic (zsh 1) ξ) (hA : OneSided A) (h0 : ξ A ≠ 0) : ξ Aᶜ = 0 :=
  (erg_or he hA.inv).resolve_left h0

/-- For an ergodic law, symmetric means complement-invariant. -/
theorem sym_iff_cpl (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) : Sym ξ ↔ ξ.map cpl = ξ := by
  have := MX.prob hξ
  refine ⟨fun h => h.map_cpl hξ.2.1, fun h A hA => ?_⟩
  by_contra h0
  have h1 := one_full he hA h0
  have h2 : ξ (cpl ⁻¹' A) = ξ A := by
    conv_rhs => rw [← h]
    rw [Measure.map_apply measurable_cpl' hA.inv.meas]
  exact h0 (h2 ▸ measure_mono_null (t := Aᶜ) (fun x hx hx' => hA.disj x hx' hx) h1)

/-- Under an ergodic law, symmetric means that the derivative is free. -/
theorem sym_iff_free (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) : Sym ξ ↔ ¬ Locked (Palm ξ) := by
  constructor
  · intro h hl
    obtain ⟨E, hE, h0⟩ := hl.exists_lk (MX.palm_mem hξ)
    exact h0 (h.palm_lock hξ hE)
  · intro hl A hA
    by_contra h0
    have h1 := hA.inv.inter_Bs hξ h0
    have h2 : ∀ c, ξ (Bs ∩ Dz ⁻¹' Im A c) = 0 := fun c => by
      rw [← palm_null hξ (hA.lock c).meas]
      by_contra h
      exact hl ((hA.lock c).locked (palm_ergodic hξ he) h)
    refine h1 (measure_mono_null (t := (Bs ∩ Dz ⁻¹' Im A true) ∪ (Bs ∩ Dz ⁻¹' Im A false) ∪ Xsᶜ) ?_
      (measure_union_null (measure_union_null (h2 _) (h2 _)) hξ.2.2))
    rintro x ⟨hx, hB⟩
    by_cases hX : x ∈ Xs
    · left
      have hQ : x ∈ Q (x 0) := ⟨hX, mem_Bs_iff.mp hB, rfl⟩
      have := (mem_Im (A := A) hQ).2 hx
      cases h : x 0 <;> rw [h] at this
      · exact .inr ⟨hB, this⟩
      · exact .inl ⟨hB, this⟩
    · exact .inr hX

/-- `ξ = Cξ` if and only if `Dξ` is free. -/
theorem lemma1_3 (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) : ξ.map cpl = ξ ↔ ¬ Locked (Palm ξ) := by
  rw [← sym_iff_cpl hξ he, sym_iff_free hξ he]

lemma exists_oneSided (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : Locked (Palm ξ)) :
    ∃ E, Lk E ∧ (ξ (up E)ᶜ = 0 ∨ ξ (cpl ⁻¹' up E)ᶜ = 0) := by
  obtain ⟨E, hE, h0⟩ := h.exists_lk (MX.palm_mem hξ)
  refine ⟨E, hE, ?_⟩
  by_contra hc
  push Not at hc
  have a := (erg_or he hE.up.inv).resolve_right hc.1
  have b := (erg_or he hE.up.cpl.inv).resolve_right hc.2
  rw [Ne, palm_null hξ hE.meas] at h0
  refine h0 (measure_mono_null (t := up E ∪ (cpl ⁻¹' up E ∪ Xsᶜ)) ?_
    (measure_union_null a (measure_union_null b hξ.2.2)))
  rintro x ⟨hB, hE'⟩
  by_cases hx : x ∈ Xs
  · have hD : DD x = Dz x := by rw [DD, hd_of_isRS (mem_Bs_iff.mp hB)]
    simp only [up, mem_union, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, DD_cpl,
      cpl_mem_Xs_iff, hx, hD, true_and]
    have hE' : Dz x ∈ E := hE'
    have e : cpl x 0 = !x 0 := rfl
    rw [e]
    cases x 0 <;> simp [hE']
  · exact Or.inr (Or.inr hx)

/-- If `Dξ` is locked then `ξ ≠ Cξ`, and the letter of the run emitted by any
position of the derived sequence is a measurable function of the derived point. -/
theorem lemma1_3b (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : Locked (Palm ξ)) :
    ξ.map cpl ≠ ξ ∧ ∃ q : (ℤ → Bool) → Bool, Measurable q ∧
      ∀ᵐ x ∂ξ, x ∈ Bs → ∀ k : ℤ, x (rs x k) = q (zsh k (Dz x)) := by
  classical
  refine ⟨fun hc => (lemma1_3 hξ he).1 hc h, ?_⟩
  suffices H : ∃ q : (ℤ → Bool) → Bool, Measurable q ∧ ∀ᵐ x ∂ξ, x ∈ Bs → x 0 = q (Dz x) by
    obtain ⟨q, hq, h1⟩ := H
    refine ⟨q, hq, ?_⟩
    filter_upwards [ae_all_zsh hξ h1, ae_Xs hξ] with x h2 hx hB k
    have hN := noTri_of_mem_Xs hx
    have h0 := mem_Bs_iff.mp hB
    have := h2 (rs x k) (mem_Bs_iff.mpr (isRS_zsh.mpr (by rw [zero_add]; exact isRS_rs hN h0 k)))
    rwa [Dz_shift hN h0, zsh_apply, zero_add] at this
  obtain ⟨E, hE, h1⟩ := exists_oneSided hξ he h
  have hm : Measurable fun y : ℤ → Bool => decide (y ∈ E) :=
    measurable_to_bool (by simpa [preimage] using hE.meas)
  have key : ∀ x ∈ Bs, x ∈ up E → x 0 = decide (Dz x ∈ E) := fun x hB hx => by
    have hD : DD x = Dz x := by rw [DD, hd_of_isRS (mem_Bs_iff.mp hB)]
    rcases hx.2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [mem_preimage, hD] at b; rw [show x 0 = true from a]; simp [b]
    · rw [mem_preimage, mem_preimage, hD] at b
      have : Dz x ∉ E := fun h => hE.disj _ h b
      rw [show x 0 = false from a]; simp [this]
  rcases h1 with h1 | h1
  · refine ⟨_, hm, ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with x hx hB
    exact key x hB (notMem_compl_iff.mp hx)
  · refine ⟨fun y => !decide (y ∈ E), (measurable_of_countable (! ·)).comp hm, ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with x hx hB
    have := key (cpl x) (mem_Bs_iff.mpr (isRS_cpl.mpr (mem_Bs_iff.mp hB))) (notMem_compl_iff.mp hx)
    rw [Dz_cpl] at this
    have e : cpl x 0 = !x 0 := rfl
    rw [e] at this; rw [← this, Bool.not_not]

/-! ### No locked-free-free -/

/-- An ergodic law is almost surely its own ergodic component. -/
lemma cmp_of_ergodic (hξ : ξ ∈ MX) [IsFiniteMeasure ξ] (he : Ergodic (zsh 1) ξ) :
    ∀ᵐ ω ∂ξ, cmp ξ ω = ξ := by
  have := MX.prob hξ
  have h := hξ.2.1.ae_condExpKernel_eq_of_ergodic (π := Measure.dirac ()) (κ := Kernel.const Unit ξ)
    (by rw [Measure.dirac_bind (Kernel.measurable _)]; rfl) (by simpa using he)
  simpa [cmp] using h

/-- Every ergodic law is the derivative of an ergodic law. -/
theorem exists_ergodic_lift (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) :
    ∃ η ∈ MX, Ergodic (zsh 1) η ∧ Palm η = ξ := by
  have hM := ext_mem hξ
  have := MX.prob hM
  have := MX.prob hξ
  have hP := Palm_ext hξ
  have : IsFiniteMeasure (Palm (FG.ext ξ)) := by rw [hP]; infer_instance
  have h1 : ∀ᵐ ω ∂Palm (FG.ext ξ), cmp (Palm (FG.ext ξ)) ω = Palm (FG.ext ξ) :=
    cmp_of_ergodic (by rw [hP]; exact hξ) (by rw [hP]; exact he)
  obtain ⟨ω, a, b, c⟩ := ((palm_components hM (p := (· = Palm (FG.ext ξ))) h1).and
    ((cK_mem hM).and (cK_ergodic hM))).exists
  exact ⟨_, b, c, a.trans hP⟩

/-- An ergodic law cannot be locked while its first two derivatives are
free. -/
theorem lemma1_4 (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h0 : Locked ξ) (h1 : ¬ Locked (Palm ξ))
    (h2 : ¬ Locked (Palm (Palm ξ))) : False := by
  obtain ⟨η, hη, he', rfl⟩ := exists_ergodic_lift hξ he
  have s1 := (sym_iff_free hξ he).2 h1
  have s2 := (sym_iff_free (MX.palm_mem hξ) (palm_ergodic hξ he)).2 h2
  obtain ⟨E, hE, h | h⟩ := exists_oneSided hη he' h0
  · exact no_LFF hη hE.up h s1 s2
  · exact no_LFF hη hE.up.cpl h s1 s2

/-- If `ξ ≠ Cξ`, then `Dξ` is locked, and so is one of `D²ξ`, `D³ξ`. -/
theorem locked_after (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (h : ξ.map cpl ≠ ξ) :
    Locked (Palm ξ) ∧ (Locked (Palm^[2] ξ) ∨ Locked (Palm^[3] ξ)) := by
  have h1 : Locked (Palm ξ) := by
    by_contra hc; exact h ((lemma1_3 hξ he).2 hc)
  refine ⟨h1, ?_⟩
  by_contra hc
  push Not at hc
  exact lemma1_4 (MX.palm_mem hξ) (palm_ergodic hξ he) h1 hc.1 hc.2

/-! ### Symmetric at every level, components -/

/-- An ergodic law all of whose derivatives are complement-invariant is `ν`; if there
is such a law, `ν` is ergodic. -/
theorem lemma1_5 (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ)
    (h : ∀ j, (Palm^[j] ξ).map cpl = Palm^[j] ξ) : ξ = nu ∧ Ergodic (zsh 1) nu := by
  have := eq_nu hξ h
  exact ⟨this, this ▸ he⟩

end FG

end OdometerDichotomy

end
