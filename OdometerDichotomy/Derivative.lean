module

public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import OdometerDichotomy.Hull
public import OdometerDichotomy.Kolakoski

@[expose] public section

/-! # The derivative on two-sided sequences -/

section

namespace OdometerDichotomy

namespace TZ

open TT Set

/-- Start of the run containing the origin (`-1` or `0`). -/
def st (x : ℤ → Bool) : ℤ := if x (-1) = x 0 then -1 else 0

/-- `x` read from the start of the run containing the origin. -/
def hd (x : ℤ → Bool) : ℤ → Bool := zsh (st x) x

/-- The derivative, pointed at the run containing the origin. -/
def DD (x : ℤ → Bool) : ℤ → Bool := Dz (hd x)

/-- Digit of the origin in its run. -/
def dig (x : ℤ → Bool) : Fin 3 := if x (-1) = x 0 then 2 else if x 0 = x 1 then 1 else 0

/-- The unlabelled `m`-address. -/
def addr (m : ℕ) (x : ℤ → Bool) : Fin m → Fin 3 := fun i => dig (DD^[i] x)

/-- Left end of the `m`-tile. -/
def tl : ℕ → (ℤ → Bool) → ℤ
  | 0, _ => 0
  | m + 1, x => st x + rs (hd x) (tl m (DD x))

/-- Right end of the `m`-tile. -/
def th : ℕ → (ℤ → Bool) → ℤ
  | 0, _ => 1
  | m + 1, x => st x + rs (hd x) (th m (DD x))

lemma st_cases (x : ℤ → Bool) : st x = -1 ∧ x (-1) = x 0 ∨ st x = 0 ∧ x (-1) ≠ x 0 := by
  by_cases h : x (-1) = x 0 <;> simp [st, h]

lemma addr_succ (m : ℕ) (x : ℤ → Bool) :
    addr (m + 1) x = Fin.cons (dig x) (addr m (DD x)) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [addr, Function.iterate_succ_apply]

variable {x y : ℤ → Bool}

lemma noTri_hd (hx : NoTri x) : NoTri (hd x) := hx.zsh _

lemma isRS_hd (hx : NoTri x) : IsRS (hd x) 0 := by
  rw [hd, isRS_zsh, zero_add, IsRS]
  rcases st_cases x with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h]
  · intro h2; exact hx (-1 - 1) ⟨by rw [h2]; congr 1, by
      rw [show (-1 - 1 + 1 : ℤ) = -1 by ring, show (-1 - 1 + 2 : ℤ) = 0 by ring]; exact e⟩
  · exact e

lemma DD_mem_Xs (hx : x ∈ Xs) : DD x ∈ Xs :=
  Dz_mem_Xs (zsh_mem_Xs hx _) (isRS_hd (noTri_of_mem_Xs hx))

lemma strictMono_rs (hx : NoTri x) (h0 : IsRS x 0) : StrictMono (rs x) :=
  strictMono_int_of_lt_succ (rs_lt_succ hx h0)

lemma exists_idx {P : ℤ → ℤ} (hP : ∀ k, P k < P (k + 1)) (z : ℤ) :
    ∃ k, P k ≤ z ∧ z < P (k + 1) := by
  induction z using Int.inductionOn' (b := P 0) with
  | zero => exact ⟨0, le_rfl, by simpa using hP 0⟩
  | succ z _ ih =>
    obtain ⟨k, h1, h2⟩ := ih
    rcases lt_or_ge (z + 1) (P (k + 1)) with h | h
    · exact ⟨k, by omega, h⟩
    · exact ⟨k + 1, h, by have := hP (k + 1); omega⟩
  | pred z _ ih =>
    obtain ⟨k, h1, h2⟩ := ih
    rcases le_or_gt (P k) (z - 1) with h | h
    · exact ⟨k, h, by omega⟩
    · exact ⟨k - 1, by have := hP (k - 1); rw [sub_add_cancel] at this; omega,
        by rw [sub_add_cancel]; omega⟩

/-- The run of `x` containing the site `z` has index `k`. -/
def InRun (x : ℤ → Bool) (z k : ℤ) : Prop :=
  st x + rs (hd x) k ≤ z ∧ z < st x + rs (hd x) (k + 1)

lemma exists_inRun (hx : NoTri x) (z : ℤ) : ∃ k, InRun x z k := by
  obtain ⟨k, h1, h2⟩ := exists_idx (rs_lt_succ (noTri_hd hx) (isRS_hd hx)) (z - st x)
  exact ⟨k, by omega, by omega⟩

lemma InRun.cases (hx : NoTri x) {z k : ℤ} (h : InRun x z k) :
    z = st x + rs (hd x) k ∨
      (z = st x + rs (hd x) k + 1 ∧ hd x (rs (hd x) k) = hd x (rs (hd x) k + 1)) := by
  obtain ⟨h1, h2⟩ := h
  rw [rs_succ (noTri_hd hx) (isRS_hd hx), nxt] at h2
  split_ifs at h2 with h3
  · rcases (show z = st x + rs (hd x) k ∨ z = st x + rs (hd x) k + 1 by omega) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h3⟩
  · exact Or.inl (by omega)

lemma InRun.st_eq (hx : NoTri x) {z k : ℤ} (h : InRun x z k) :
    st (zsh z x) = st x + rs (hd x) k - z := by
  have hr := isRS_rs (noTri_hd hx) (isRS_hd hx) k
  rcases h.cases hx with h1 | ⟨h1, h2⟩
  · have : zsh z x (-1) ≠ zsh z x 0 := by
      rw [IsRS] at hr
      have a1 : zsh z x (-1) = hd x (rs (hd x) k - 1) := by
        change x _ = x _; congr 1; omega
      have a2 : zsh z x 0 = hd x (rs (hd x) k) := by
        change x _ = x _; congr 1; omega
      rwa [a1, a2]
    rw [st, ite_eq_right this]; omega
  · have : zsh z x (-1) = zsh z x 0 := by
      have a1 : zsh z x (-1) = hd x (rs (hd x) k) := by
        change x _ = x _; congr 1; omega
      have a2 : zsh z x 0 = hd x (rs (hd x) k + 1) := by
        change x _ = x _; congr 1; omega
      rwa [a1, a2]
    rw [st, ite_eq_left this]; omega

lemma InRun.hd_eq (hx : NoTri x) {z k : ℤ} (h : InRun x z k) :
    hd (zsh z x) = zsh (rs (hd x) k) (hd x) := by
  rw [hd, h.st_eq hx, zsh_zsh]; conv_rhs => rw [hd, zsh_zsh]
  congr 1; simp only [hd]; ring

lemma InRun.DD_eq (hx : NoTri x) {z k : ℤ} (h : InRun x z k) : DD (zsh z x) = zsh k (DD x) := by
  rw [DD, h.hd_eq hx, Dz_shift (noTri_hd hx) (isRS_hd hx)]; rfl

lemma inRun_zero (hx : NoTri x) : InRun x 0 0 := by
  refine ⟨by rw [rs_zero]; rcases st_cases x with h | h <;> omega, ?_⟩
  rw [rs_succ (noTri_hd hx) (isRS_hd hx), rs_zero, nxt]
  rcases st_cases x with ⟨h, e⟩ | ⟨h, e⟩
  · have : hd x 0 = hd x (0 + 1) := by simpa [hd, h] using e
    rw [ite_eq_left this]; omega
  · split_ifs <;> omega

/-! ### The tile contains the origin, grows, and moves with the origin -/

lemma tl_nonpos_th_pos (m : ℕ) (hx : x ∈ Xs) : tl m x ≤ 0 ∧ 0 < th m x := by
  induction m generalizing x with
  | zero => simp [tl, th]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (DD_mem_Xs hx)
    have hN := noTri_of_mem_Xs hx
    have hm := (strictMono_rs (noTri_hd hN) (isRS_hd hN)).monotone
    obtain ⟨h3, h4⟩ := inRun_zero hN
    constructor
    · exact (add_le_add_right (hm h1) _).trans h3
    · exact h4.trans_le (add_le_add_right (hm (by omega)) _)

lemma tl_nonpos (m : ℕ) (hx : x ∈ Xs) : tl m x ≤ 0 := (tl_nonpos_th_pos m hx).1

lemma th_pos (m : ℕ) (hx : x ∈ Xs) : 0 < th m x := (tl_nonpos_th_pos m hx).2

/-- A site of the `m + 1`-tile lies in a run whose index is in the `m`-tile of the derivative. -/
lemma idx_mem {m : ℕ} (hx : x ∈ Xs) {z k : ℤ} (hk : InRun x z k)
    (hz : tl (m + 1) x ≤ z ∧ z < th (m + 1) x) : tl m (DD x) ≤ k ∧ k < th m (DD x) := by
  have hN := noTri_of_mem_Xs hx
  have hm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
  obtain ⟨h1, h2⟩ := hk
  simp only [tl, th] at hz
  constructor
  · have := hm.lt_iff_lt.mp (show rs (hd x) (tl m (DD x)) < rs (hd x) (k + 1) by omega); omega
  · exact hm.lt_iff_lt.mp (by omega)

/-! ### Boundaries -/

lemma ends_mem_Aset (m : ℕ) (hx : x ∈ Xs) :
    zsh (tl m x) x ∈ Aset m ∧ zsh (th m x) x ∈ Aset m := by
  induction m generalizing x with
  | zero => exact ⟨trivial, trivial⟩
  | succ m ih =>
    have hN := noTri_of_mem_Xs hx
    have hN' := noTri_hd hN
    have h0' := isRS_hd hN
    obtain ⟨h1, h2⟩ := ih (DD_mem_Xs hx)
    have key : ∀ k, zsh k (DD x) ∈ Aset m → zsh (st x + rs (hd x) k) x ∈ Aset (m + 1) := by
      intro k hk
      rw [show zsh (st x + rs (hd x) k) x = zsh (rs (hd x) k) (hd x) by
        conv_rhs => rw [hd, zsh_zsh]
        rw [add_comm]; rfl]
      refine ⟨mem_Bs_iff.mpr (isRS_zsh.mpr (by simpa using isRS_rs hN' h0' k)), ?_⟩
      rw [mem_preimage, Dz_shift hN' h0']; exact hk
    exact ⟨key _ h1, key _ h2⟩

/-! ### The address determines the tile -/

lemma dig_eq_two_iff : dig x = 2 ↔ st x = -1 := by
  unfold dig st; split_ifs <;> simp

lemma DD_zero (_hx : NoTri x) : DD x 0 = decide (dig x ≠ 0) := by
  have : DD x 0 = decide (hd x 0 = hd x 1) := by simp [DD, Dz]
  rw [this]
  rcases st_cases x with ⟨h, e⟩ | ⟨h, e⟩
  · simp [hd, h, dig, e]
  · rw [show hd x 0 = x 0 by simp [hd, h], show hd x 1 = x 1 by simp [hd, h], dig,
      ite_eq_right e]
    by_cases h2 : x 0 = x 1
    · rw [ite_eq_left h2]; simp [h2]
    · rw [ite_eq_right h2]; simp [h2]

lemma rs_congr (hx : NoTri x) (h0 : IsRS x 0) (hy : NoTri y) (h0' : IsRS y 0) {a b : ℤ}
    (h : ∀ k, a ≤ k → k < b → Dz x k = Dz y k) {k : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) (h1 : a ≤ k)
    (h2 : k ≤ b) : rs x k = rs y k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [rs_succ_eq hx h0, rs_succ_eq hy h0', ih (by omega) (by omega),
      h k (by omega) (by omega)]
  | pred k ih =>
    have e1 := rs_succ_eq hx h0 (-(k : ℤ) - 1)
    have e2 := rs_succ_eq hy h0' (-(k : ℤ) - 1)
    rw [sub_add_cancel] at e1 e2
    have := ih (by omega) (by omega)
    rw [h _ h1 (by omega)] at e1
    omega

lemma letter_rsZ (hx : NoTri x) (h0 : IsRS x 0) (k : ℤ) : x (rs x k) = (x 0 ^^ k.bodd) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [letter_rs_succ hx h0, ih]; cases x 0 <;> cases h : (k : ℤ).bodd <;>
      simp [Int.bodd_add, h]
  | pred k ih =>
    have := letter_rs_succ hx h0 (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    have e : (-(k : ℤ) - 1).bodd = !(-(k : ℤ)).bodd := by
      rw [sub_eq_add_neg, Int.bodd_add]; cases (-(k : ℤ)).bodd <;> rfl
    rw [e]; revert this
    cases x 0 <;> cases (-(k : ℤ)).bodd <;> cases x (rs x (-(k : ℤ) - 1)) <;> simp

lemma InRun.letter (hx : NoTri x) {z k : ℤ} (h : InRun x z k) : x z = (x 0 ^^ k.bodd) := by
  have hN := noTri_hd hx
  have h0 := isRS_hd hx
  have key : ∀ {z k}, InRun x z k → x z = (hd x 0 ^^ k.bodd) := fun {z k} h => by
    rw [← letter_rsZ hN h0]
    rcases h.cases hx with h1 | ⟨h1, h2⟩
    · rw [h1]; simp only [hd, zsh_apply]; congr 1; ring
    · rw [h2, h1]; simp only [hd, zsh_apply]; congr 1; ring
  have := key (inRun_zero hx)
  rw [key h, this]; simp

/-- **The address determines the tile**, and the word on the tile up to complement. -/
theorem addr_eq (m : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) (h : addr m x = addr m y) :
    tl m x = tl m y ∧ th m x = th m y ∧
      ∀ z, tl m x ≤ z → z < th m x → (x z ^^ x 0) = (y z ^^ y 0) := by
  induction m generalizing x y with
  | zero =>
    refine ⟨rfl, rfl, fun z h1 h2 => ?_⟩
    obtain rfl : z = 0 := by simp only [tl, th] at h1 h2; omega
    simp
  | succ m ih =>
    rw [addr_succ, addr_succ, Fin.cons_inj] at h
    obtain ⟨hd', ha⟩ := h
    have hNx := noTri_of_mem_Xs hx
    have hNy := noTri_of_mem_Xs hy
    obtain ⟨h1, h2, h3⟩ := ih (DD_mem_Xs hx) (DD_mem_Xs hy) ha
    have hD0 : DD x 0 = DD y 0 := by rw [DD_zero hNx, DD_zero hNy, hd']
    have hst : st x = st y := by
      have a := dig_eq_two_iff (x := x)
      have b := dig_eq_two_iff (x := y)
      rw [hd', b] at a
      rcases st_cases x with ⟨u, -⟩ | ⟨u, -⟩ <;> rcases st_cases y with ⟨v, -⟩ | ⟨v, -⟩ <;> omega
    have hag : ∀ k, tl m (DD x) ≤ k → k < th m (DD x) → Dz (hd x) k = Dz (hd y) k :=
      fun k a b => by
        have := h3 k a b
        rw [hD0] at this
        exact (Bool.xor_left_inj).mp this
    have a0 := tl_nonpos m (DD_mem_Xs hx)
    have b0 := th_pos m (DD_mem_Xs hx)
    have hrs : ∀ k, tl m (DD x) ≤ k → k ≤ th m (DD x) → rs (hd x) k = rs (hd y) k :=
      fun k a b => rs_congr (noTri_hd hNx) (isRS_hd hNx) (noTri_hd hNy) (isRS_hd hNy) hag
        a0 b0.le a b
    refine ⟨?_, ?_, fun z hz1 hz2 => ?_⟩
    · simp only [tl]; rw [← h1, hst, hrs _ le_rfl (by omega)]
    · simp only [th]; rw [← h2, hst, hrs _ (by omega) le_rfl]
    · obtain ⟨k, hk⟩ := exists_inRun hNx z
      obtain ⟨k1, k2⟩ := idx_mem hx hk ⟨hz1, hz2⟩
      have hk' : InRun y z k := by
        rw [InRun, ← hst, ← hrs _ k1 k2.le, ← hrs _ (by omega) (by omega)]; exact hk
      rw [hk.letter hNx, hk'.letter hNy]
      cases x 0 <;> cases y 0 <;> cases k.bodd <;> rfl

/-! ### Complement -/

lemma st_cpl (x : ℤ → Bool) : st (cpl x) = st x := by simp [st, cpl]

lemma hd_cpl (x : ℤ → Bool) : hd (cpl x) = cpl (hd x) := by rw [hd, st_cpl]; rfl

lemma DD_cpl (x : ℤ → Bool) : DD (cpl x) = DD x := by rw [DD, hd_cpl, OM.Dz_cpl]; rfl

lemma dig_cpl (x : ℤ → Bool) : dig (cpl x) = dig x := by simp [dig, cpl]

/-- Complementing a word leaves its addresses unchanged. -/
theorem addr_cpl (m : ℕ) (x : ℤ → Bool) : addr m (cpl x) = addr m x := by
  cases m with
  | zero => funext i; exact i.elim0
  | succ m => rw [addr_succ, addr_succ, dig_cpl, DD_cpl]

end TZ

end OdometerDichotomy

end

section

namespace OdometerDichotomy

namespace TZ

open TT Set MeasureTheory Filter Topology

open scoped ENNReal

/-! ### Measurability -/

lemma measurable_st : Measurable st :=
  measurable_two (fun q => if q.1 = q.2 then (-1 : ℤ) else 0) (-1) 0

lemma measurable_hd : Measurable hd :=
  measurable_pi_iff.mpr fun k => measurable_at (F := fun p x => x (k + p))
    (fun _ => measurable_pi_apply _) measurable_st

lemma measurable_DD : Measurable DD := measurable_Dz.comp measurable_hd

lemma measurable_dig : Measurable dig := by
  have : Measurable fun x : ℤ → Bool => (x (-1), x 0, x 1) :=
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  exact (measurable_of_countable fun q : Bool × Bool × Bool =>
    if q.1 = q.2.1 then (2 : Fin 3) else if q.2.1 = q.2.2 then 1 else 0).comp this

lemma measurable_addr (m : ℕ) : Measurable (addr m) :=
  measurable_pi_iff.mpr fun i => measurable_dig.comp (measurable_DD.iterate i)

lemma measurable_cpl : Measurable cpl :=
  measurable_pi_iff.mpr fun k => (measurable_of_countable Bool.not).comp (measurable_pi_apply k)

/-! ### Invariant laws -/

variable {μ : Measure (ℤ → Bool)}

lemma mp_zsh (hμ : μ ∈ MX) (z : ℤ) : MeasurePreserving (zsh z) μ μ := by
  have hn : ∀ n : ℕ, MeasurePreserving (zsh n) μ μ := fun n => by
    rw [← zsh_one_iterate]; exact hμ.2.1.iterate n
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact hn n
  · refine ⟨measurable_zsh _, ?_⟩
    conv_lhs => rw [← (hn n).map_eq]
    rw [Measure.map_map (measurable_zsh _) (measurable_zsh _)]
    have : zsh (-(n : ℤ)) ∘ zsh n = id := by funext x; simp [zsh_zsh]
    rw [this, Measure.map_id]

lemma ae_Xs (hμ : μ ∈ MX) : ∀ᵐ x ∂μ, x ∈ Xs := hμ.2.2

/-- The mean letter `b = E[A]`. -/
noncomputable def mb (μ : Measure (ℤ → Bool)) : ℝ := 1 + freq μ

lemma letter_union (hμ : μ ∈ MX) (c : Bool) : 1 ≤ 3 * μ.real {x | x 0 = c} := by
  have := MX.prob hμ
  have hS : MeasurableSet {x : ℤ → Bool | x 0 = c} := measurableSet_two (fun a _ => a = c) 0 0
  have h1 : ∀ n : ℕ, μ.real (zsh n ⁻¹' {x | x 0 = c}) = μ.real {x | x 0 = c} := fun n => by
    rw [measureReal_def, MX.preimage hμ hS]; rfl
  have h2 : (1 : ℝ) = μ.real (zsh ((0 : ℕ) : ℤ) ⁻¹' {x | x 0 = c} ∪
      zsh ((1 : ℕ) : ℤ) ⁻¹' {x | x 0 = c} ∪ zsh ((2 : ℕ) : ℤ) ⁻¹' {x | x 0 = c}) := by
    rw [← probReal_univ (μ := μ)]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs hμ] with x hx
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    have := noTri_of_mem_Xs hx 0
    change (x (0 + ((0 : ℕ) : ℤ)) = c ∨ x (0 + ((1 : ℕ) : ℤ)) = c) ∨ x (0 + ((2 : ℕ) : ℤ)) = c
    push_cast
    revert this
    rw [show (0 : ℤ) + 1 = 1 by ring, show (0 : ℤ) + 2 = 2 by ring]
    generalize x 0 = a; generalize x 1 = a'; generalize x 2 = a''
    cases a <;> cases a' <;> cases a'' <;> cases c <;> simp
  have h3 := measureReal_union_le (μ := μ) (zsh ((0 : ℕ) : ℤ) ⁻¹' {x | x 0 = c} ∪
      zsh ((1 : ℕ) : ℤ) ⁻¹' {x | x 0 = c}) (zsh ((2 : ℕ) : ℤ) ⁻¹' {x | x 0 = c})
  have h4 := measureReal_union_le (μ := μ) (zsh ((0 : ℕ) : ℤ) ⁻¹' {x | x 0 = c})
    (zsh ((1 : ℕ) : ℤ) ⁻¹' {x | x 0 = c})
  rw [h1, h1] at h4; rw [h1] at h3
  linarith

lemma freq_add (hμ : μ ∈ MX) : freq μ + μ.real {x | x 0 = false} = 1 := by
  have := MX.prob hμ
  have hS : MeasurableSet {x : ℤ → Bool | x 0 = true} := measurableSet_two (fun a _ => a = true) 0 0
  rw [← probReal_univ (μ := μ), ← measureReal_add_measureReal_compl hS, freq]
  congr 2; ext x; simp

/-- `4/3 ≤ b ≤ 5/3`. -/
lemma mb_bounds (hμ : μ ∈ MX) : 4 / 3 ≤ mb μ ∧ mb μ ≤ 5 / 3 := by
  have h1 := letter_union hμ true
  have h2 := letter_union hμ false
  have h3 := freq_add hμ
  change 1 ≤ 3 * freq μ at h1
  unfold mb; constructor <;> linarith

lemma Bs_real (hμ : μ ∈ MX) : μ.real Bs = (mb (Palm μ))⁻¹ :=
  eq_inv_of_mul_eq_one_left (MX.kac_real hμ)

lemma Aset_le (hμ : μ ∈ MX) (m : ℕ) : μ.real (Aset m) ≤ (3 / 4) ^ m := by
  rw [MX.Aset_real hμ]
  refine (Finset.prod_le_prod₀ (g := fun _ => (3 / 4 : ℝ)) (fun i _ => measureReal_nonneg)
    fun i _ => ?_).trans (by rw [Finset.prod_const, Finset.card_range])
  rw [Bs_real (MX.iterate_palm hμ i)]
  have := (mb_bounds (MX.palm_mem (MX.iterate_palm hμ i))).1
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

/-- Of `address-spectrum`, quantitative part.** -/
theorem boundary_le (hμ : μ ∈ MX) (m R : ℕ) :
    μ.real {x | ∃ z : ℤ, |z| ≤ R ∧ zsh z x ∈ Aset m} ≤ (2 * R + 1) * (3 / 4) ^ m := by
  have := MX.prob hμ
  have h : {x : ℤ → Bool | ∃ z : ℤ, |z| ≤ R ∧ zsh z x ∈ Aset m} =
      ⋃ z ∈ Finset.Icc (-(R : ℤ)) R, zsh z ⁻¹' Aset m := by
    ext x; simp [abs_le]
  rw [h]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ z : ℤ, μ.real (zsh z ⁻¹' Aset m) = μ.real (Aset m) := fun z => by
    rw [measureReal_def, (mp_zsh hμ z).measure_preimage (measurableSet_Aset m).nullMeasurableSet]
    rfl
  simp only [h1, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  rw [show (((R : ℤ) + 1 - -(R : ℤ)).toNat : ℝ) = 2 * R + 1 by
    rw [show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]; push_cast; ring]
  exact mul_le_mul_of_nonneg_left (Aset_le hμ m) (by positivity)

/-- The tile of depth `m` does not reach `R` on both sides. -/
def Short (m R : ℕ) : Set (ℤ → Bool) := {x | -(R : ℤ) < tl m x ∨ th m x < R}

lemma short_le (hμ : μ ∈ MX) (m R : ℕ) : μ.real (Short m R) ≤ (2 * R + 1) * (3 / 4) ^ m := by
  have := MX.prob hμ
  refine le_trans ?_ (boundary_le hμ m R)
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_Xs hμ] with x hx h
  have h1 := tl_nonpos m hx
  have h2 := th_pos m hx
  rcases h with h | h
  · exact ⟨tl m x, by rw [abs_le]; omega, (ends_mem_Aset m hx).1⟩
  · exact ⟨th m x, by rw [abs_le]; omega, (ends_mem_Aset m hx).2⟩

lemma tendsto_short (hμ : μ ∈ MX) (R : ℕ) :
    Tendsto (fun m => μ.real (Short m R)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => short_le hμ m R) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num)).const_mul (2 * (R : ℝ) + 1)

/-! ### Address probabilities -/

/-- Probability `p_u` of the unlabelled address `u`. -/
noncomputable def pm (μ : Measure (ℤ → Bool)) (m : ℕ) (u : Fin m → Fin 3) : ℝ :=
  μ.real {x | addr m x = u}

/-- Probability `p_{u,a}` of the address `u` together with the letter `a` of the site. -/
noncomputable def pl (μ : Measure (ℤ → Bool)) (m : ℕ) (u : Fin m → Fin 3) (c : Bool) : ℝ :=
  μ.real {x | addr m x = u ∧ x 0 = c}

lemma measurableSet_addr (m : ℕ) (u : Fin m → Fin 3) :
    MeasurableSet {x : ℤ → Bool | addr m x = u} := measurable_addr m (measurableSet_singleton u)

lemma measurableSet_letter (c : Bool) : MeasurableSet {x : ℤ → Bool | x 0 = c} :=
  measurableSet_two (fun a _ => a = c) 0 0

lemma pm_eq [IsFiniteMeasure μ] (m : ℕ) (u : Fin m → Fin 3) :
    pm μ m u = pl μ m u false + pl μ m u true := by
  rw [pm, ← measureReal_inter_add_sdiff (measurableSet_letter false)]
  unfold pl; congr 2; ext x
  simp

/-! ### Orientation is eventually determined -/

lemma cpl_ergodic (he : Ergodic (zsh 1) μ) : Ergodic (zsh 1) (μ.map cpl) :=
  MeasurePreserving.ergodic_of_ergodic_semiconj (g := cpl) ⟨measurable_cpl, rfl⟩ he
    (measurable_zsh 1) fun _ => rfl

end TZ

end OdometerDichotomy

end

section

namespace OdometerDichotomy

namespace TZ

open TT Set MeasureTheory Filter Topology

open scoped ENNReal

variable {μ ν : Measure (ℤ → Bool)}

/-! ### The expansion -/

/-- Law of a site of the expanded word: the parent `y` is chosen with weight `y₀ / b`, then the
offset uniformly in its run. -/
noncomputable def siteLaw (ν : Measure (ℤ → Bool)) : Measure ((ℤ → Bool) × Fin 2) :=
  ENNReal.ofReal (mb ν)⁻¹ • (ν.map (fun y => (y, (0 : Fin 2))) +
    (ν.restrict {y | y 0 = true}).map (fun y => (y, (1 : Fin 2))))

/-- Digit of a site of the expansion. -/
def sDig (s : (ℤ → Bool) × Fin 2) : Fin 3 := if s.2 = 1 then 2 else if s.1 0 = true then 1 else 0

/-- Address of a site of the expansion. -/
def sAddr (m : ℕ) (s : (ℤ → Bool) × Fin 2) : Fin (m + 1) → Fin 3 :=
  Fin.cons (sDig s) (addr m s.1)

/-- `q_{m+1}`: the address probabilities of the expansion. -/
noncomputable def qm (ν : Measure (ℤ → Bool)) (m : ℕ) (w : Fin (m + 1) → Fin 3) : ℝ :=
  (siteLaw ν).real {s | sAddr m s = w}

lemma st_of_isRS {x : ℤ → Bool} (h0 : IsRS x 0) : st x = 0 := by
  rcases st_cases x with ⟨_, h⟩ | ⟨h, _⟩
  · exact absurd h (by simpa [IsRS] using h0)
  · exact h

lemma hd_of_isRS {x : ℤ → Bool} (h0 : IsRS x 0) : hd x = x := by
  rw [hd, st_of_isRS h0]; funext z; simp

lemma mb_pos (hν : ν ∈ MX) : 0 < mb ν := by have := (mb_bounds hν).1; linarith

lemma siteLaw_apply {T : Set ((ℤ → Bool) × Fin 2)}
    (h0 : MeasurableSet {y : ℤ → Bool | (y, (0 : Fin 2)) ∈ T})
    (h1 : MeasurableSet {y : ℤ → Bool | (y, (1 : Fin 2)) ∈ T}) (hν : ν ∈ MX) :
    (siteLaw ν).real T = (ν.real {y | (y, (0 : Fin 2)) ∈ T} +
      ν.real {y | (y, (1 : Fin 2)) ∈ T ∧ y 0 = true}) / mb ν := by
  have := MX.prob hν
  have hT : MeasurableSet T := by
    have : T = {s | s.1 ∈ {y : ℤ → Bool | (y, (0 : Fin 2)) ∈ T} ∧ s.2 = 0} ∪
        {s | s.1 ∈ {y : ℤ → Bool | (y, (1 : Fin 2)) ∈ T} ∧ s.2 = 1} := by
      ext ⟨y, i⟩; fin_cases i <;> simp
    rw [this]
    exact ((measurable_fst h0).inter (measurable_snd (measurableSet_singleton 0))).union
      ((measurable_fst h1).inter (measurable_snd (measurableSet_singleton 1)))
  have m0 : Measurable fun y : ℤ → Bool => (y, (0 : Fin 2)) := measurable_id.prodMk measurable_const
  have m1 : Measurable fun y : ℤ → Bool => (y, (1 : Fin 2)) := measurable_id.prodMk measurable_const
  rw [measureReal_def, siteLaw, smul_apply, add_apply, Measure.map_apply m0 hT,
    Measure.map_apply m1 hT, Measure.restrict_apply (m1 hT), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (mb_pos hν).le),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), div_eq_inv_mul]
  rfl

lemma qm_cons (hν : ν ∈ MX) (m : ℕ) (d : Fin 3) (u : Fin m → Fin 3) :
    qm ν m (Fin.cons d u) = pl ν m u (decide (d ≠ 0)) / mb ν := by
  have hs0 : {y : ℤ → Bool | (y, (0 : Fin 2)) ∈ {s | sAddr m s = Fin.cons d u}} =
      {y | (if y 0 = true then (1 : Fin 3) else 0) = d} ∩ {y | addr m y = u} := by
    ext y; simp only [sAddr, sDig, mem_ofPred_eq, Fin.cons_inj, mem_inter_iff]; rfl
  have hs1 : {y : ℤ → Bool | (y, (1 : Fin 2)) ∈ {s | sAddr m s = Fin.cons d u}} =
      {y | (2 : Fin 3) = d} ∩ {y | addr m y = u} := by
    ext y; simp only [sAddr, sDig, mem_ofPred_eq, Fin.cons_inj, mem_inter_iff]; rfl
  rw [qm, siteLaw_apply (by
      rw [hs0]
      exact (measurableSet_two (fun a _ => (if a = true then (1 : Fin 3) else 0) = d) 0 0).inter
        (measurableSet_addr m u)) (by
      rw [hs1]; exact (MeasurableSet.const _).inter (measurableSet_addr m u)) hν]
  congr 1
  have e1 : {y : ℤ → Bool | (y, (1 : Fin 2)) ∈ {s | sAddr m s = Fin.cons d u} ∧ y 0 = true} =
      ({y | (2 : Fin 3) = d} ∩ {y | addr m y = u}) ∩ {y | y 0 = true} := by rw [← hs1]; rfl
  rw [hs0, e1, pl]
  fin_cases d
  · rw [show ({y : ℤ → Bool | (2 : Fin 3) = ((fun i => i) (⟨0, by omega⟩ : Fin 3))} ∩
      {y | addr m y = u}) ∩ {y | y 0 = true} = ∅ by ext; simp, measureReal_empty, add_zero]
    congr 1; ext y; cases h : y 0 <;> simp [h]
  · rw [show ({y : ℤ → Bool | (2 : Fin 3) = ((fun i => i) (⟨1, by omega⟩ : Fin 3))} ∩
      {y | addr m y = u}) ∩ {y | y 0 = true} = ∅ by ext; simp, measureReal_empty, add_zero]
    congr 1; ext y; cases h : y 0 <;> simp [h]
  · rw [show {y : ℤ → Bool | (if y 0 = true then (1 : Fin 3) else 0) =
      ((fun i => i) (⟨2, by omega⟩ : Fin 3))} ∩ {y | addr m y = u} = ∅ by
        ext y; cases h : y 0 <;> simp [h], measureReal_empty, zero_add]
    congr 1; ext y; simp

/-- The address law of `μ` is that of the expansion of its Palm derivative. -/
theorem pm_succ (hμ : μ ∈ MX) (m : ℕ) (w : Fin (m + 1) → Fin 3) :
    pm μ (m + 1) w = qm (Palm μ) m w := by
  have := MX.prob hμ
  obtain ⟨d, u, rfl⟩ : ∃ d u, w = Fin.cons d u := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  rw [qm_cons (MX.palm_mem hμ)]
  set c := decide (d ≠ 0) with hc
  have hS : MeasurableSet {y : ℤ → Bool | addr m y = u ∧ y 0 = c} :=
    (measurableSet_addr m u).inter (measurableSet_letter c)
  have hB : MeasurableSet (Bs ∩ Dz ⁻¹' {y | addr m y = u ∧ y 0 = c}) :=
    measurableSet_Bs.inter (measurable_Dz hS)
  have e1 : pl (Palm μ) m u c / mb (Palm μ) =
      μ.real (Bs ∩ Dz ⁻¹' {y | addr m y = u ∧ y 0 = c}) := by
    rw [div_eq_mul_inv, ← Bs_real hμ, pl, measureReal_def, Palm_apply μ hS, ENNReal.toReal_mul,
      ENNReal.toReal_inv, measureReal_def, measureReal_def, mul_comm, mul_inv_cancel_left₀]
    exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hμ, measure_ne_top _ _⟩
  rw [e1, pm]
  by_cases hd2 : d = 2
  · rw [measureReal_def, measureReal_def, ← (mp_zsh hμ (-1)).measure_preimage hB.nullMeasurableSet]
    congr 1; refine measure_congr ?_
    filter_upwards [ae_Xs hμ] with x hx
    have hN := noTri_of_mem_Xs hx
    have hc' : c = true := by rw [hc, hd2]; rfl
    change addr (m + 1) x = Fin.cons d u ↔
      (zsh (-1) x ∈ Bs ∧ addr m (Dz (zsh (-1) x)) = u ∧ Dz (zsh (-1) x) 0 = c)
    rw [addr_succ, Fin.cons_inj, hd2, dig_eq_two_iff, hc']
    constructor
    · rintro ⟨h1, h2⟩
      have hh : hd x = zsh (-1) x := by rw [hd, h1]
      have h3 : DD x = Dz (zsh (-1) x) := by rw [DD, hh]
      refine ⟨mem_Bs_iff.mpr (hh ▸ isRS_hd hN), h3 ▸ h2, ?_⟩
      rw [← h3, DD_zero hN, dig_eq_two_iff.mpr h1]; rfl
    · rintro ⟨h1, h2, h3⟩
      have h4 : x (-1) = x 0 := by simpa [Dz] using h3
      have h5 : st x = -1 := by rw [st, ite_eq_left h4]
      exact ⟨h5, by rw [DD, hd, h5]; exact h2⟩
  · refine measureReal_congr ?_
    filter_upwards [ae_Xs hμ] with x hx
    have hN := noTri_of_mem_Xs hx
    change addr (m + 1) x = Fin.cons d u ↔ (x ∈ Bs ∧ addr m (Dz x) = u ∧ Dz x 0 = c)
    rw [addr_succ, Fin.cons_inj]
    have h6 := dig_eq_two_iff (x := x)
    have h7 := DD_zero hN
    constructor
    · rintro ⟨h1, h2⟩
      have h5 : st x = 0 := by
        rcases st_cases x with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd (h6.mpr h) (h1 ▸ hd2)
        · exact h
      have hh : hd x = x := by rw [hd, h5]; funext z; simp
      have h3 : DD x = Dz x := by rw [DD, hh]
      refine ⟨mem_Bs_iff.mpr (hh ▸ isRS_hd hN), h3 ▸ h2, ?_⟩
      rw [← h3, h7, h1]
    · rintro ⟨h1, h2, h3⟩
      have h0 := mem_Bs_iff.mp h1
      have h4 : DD x = Dz x := by rw [DD, hd_of_isRS h0]
      rw [h4, h3, hc] at h7
      rw [st_of_isRS h0] at h6
      refine ⟨?_, h4 ▸ h2⟩
      have h8 : dig x ≠ 2 := fun h => by have := h6.mp h; omega
      revert h7 h8 hd2; generalize dig x = e; clear * -; revert d e; decide

/-! ### Theorem A(i) -/

lemma pl_symm (hs : ν.map cpl = ν) (m : ℕ) (u : Fin m → Fin 3) (c : Bool) :
    pl ν m u (!c) = pl ν m u c := by
  have hS : MeasurableSet {x : ℤ → Bool | addr m x = u ∧ x 0 = c} :=
    (measurableSet_addr m u).inter (measurableSet_letter c)
  rw [pl, pl]; conv_rhs => rw [← hs]
  rw [measureReal_def, measureReal_def, Measure.map_apply measurable_cpl hS]
  congr 2; ext x
  simp only [mem_ofPred_eq, mem_preimage, addr_cpl]
  change _ ∧ _ ↔ _ ∧ (!(x 0)) = c
  cases x 0 <;> cases c <;> simp

lemma mb_symm (hν : ν ∈ MX) (hs : ν.map cpl = ν) : mb ν = 3 / 2 := by
  have h1 := freq_add hν
  have h2 : ν.real {x | x 0 = false} = freq ν := by
    rw [freq]; conv_rhs => rw [← hs]
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_cpl (measurableSet_letter true)]
    congr 2; ext x; change x 0 = false ↔ (!(x 0)) = true; cases x 0 <;> simp
  unfold mb; linarith

/-! ### Corollaries -/

/-- If a law and all its Palm derivatives are complement-invariant, the
`m`-address is exactly uniform. -/
theorem cor_2_6 (hμ : μ ∈ MX) (hs : ∀ j, (Palm^[j] μ).map cpl = Palm^[j] μ) (m : ℕ)
    (w : Fin m → Fin 3) : pm μ m w = (1 / 3) ^ m := by
  induction m generalizing μ with
  | zero =>
    have := MX.prob hμ
    rw [pm, show {x : ℤ → Bool | addr 0 x = w} = univ from
      eq_univ_of_forall fun x => Subsingleton.elim _ _]
    simp
  | succ m ih =>
    have hP := MX.palm_mem hμ
    have := MX.prob hP
    have h1 := ih hP (fun j => by simpa only [Function.iterate_succ_apply] using hs (j + 1))
    have hs1 : (Palm μ).map cpl = Palm μ := hs 1
    obtain ⟨d, u, rfl⟩ : ∃ d u, w = Fin.cons d u := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have h2 := pl_symm hs1 m u false
    have h3 := pm_eq (μ := Palm μ) m u
    rw [h1 u] at h3
    rw [pm_succ hμ, qm_cons hP, mb_symm hP hs1]
    have h4 : pl (Palm μ) m u (decide (d ≠ 0)) = (1 / 3) ^ m / 2 := by
      cases decide (d ≠ 0) <;> simp only [Bool.not_false] at h2 <;> linarith
    rw [h4]; ring

end TZ

end OdometerDichotomy

end
