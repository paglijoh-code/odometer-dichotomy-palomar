module

public import OdometerDichotomy

@[expose] public section

/-!
# Proofs of the theorems stated in `Challenge.lean`

The definitions, and the theorems that the definitions use, are in the library `OdometerDichotomy`.
-/

namespace OdometerDichotomy

open List MeasureTheory Filter Topology

/-- **Theorem 1 over `{1, 2}`.** Exactly one of (i) and (ii) holds, with (b) as an eigenvalue. -/
theorem dichotomy_eigenvalues :
    Xor StI StE :=
  Od.theorem_one

/-- **Theorem 1 over `{1, 2}`, with clocks.** Exactly one of (i) and (ii) holds, with (b) as a function to `ℤ /
2^k` that grows by 1 along the shift. -/
theorem dichotomy_clocks :
    Xor StI StII :=
  Od.dichotomy

/-- **Theorem 1, case (i).** If an ergodic measure on `X` is invariant under the exchange of the letters, then in
almost every sequence the letter 2 has frequency exactly 1/2, to the right and to the left. -/
theorem frequency_half (h : Gd ξ) (e : ξ.map cpl = ξ) : ∀ᵐ x ∂ξ, ∀ s : ℤ, s = 1 ∨ s = -1 →
    Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) :=
  Od.half_frequency h e

/-- **Theorem 1, case (ii).** If (i) fails, every ergodic measure on `X` has the 2-adic odometer as a measurable
factor: there are functions `f k` to `ℤ / 2^k` that grow by 1 along the shift, fit together under reduction,
and take each value with mass `2^-k`. -/
theorem odometer_factor (h : H) (hξ : Gd ξ) : ∃ f : ∀ k : ℕ, (ℤ → Bool) → ZMod (2^k),
    (∀ k, Measurable (f k)) ∧
    (∀ᵐ x ∂ξ, ∀ k, f k (zsh 1 x) = f k x+1) ∧
    (∀ᵐ x ∂ξ, ∀ k, ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k)) (f (k+1) x) = f k x) ∧
    ∀ k c, ξ.real {x | f k x = c} = 1/2^k :=
  Od.odometer h hξ

/-- **Corollary 2 (a).** If some ergodic measure on `X` lacks one of the eigenvalues `exp(2πi / 2^k)`, then (i)
holds. -/
theorem missing_eigenvalue (g : Gd ξ) {k : ℕ} (h : ¬Eig ξ (root k)) : StI :=
  Od.missing g h

/-- **Corollary 2 (a), weak mixing.** If 1 is the only eigenvalue of some ergodic measure on `X`, then (i) holds. -/
theorem weakly_mixing (g : Gd ξ) (h : ∀ c, Eig ξ c → c = 1) : StI :=
  Od.weak_mixing g h

/-- **Corollary 2 (a), total ergodicity.** If the square of the shift is ergodic for some ergodic measure on `X`,
then (i) holds. -/
theorem totally_ergodic (g : Gd ξ) (h : Ergodic (zsh 2) ξ) : StI :=
  Od.totally_ergodic g h

/-- **Corollary 2 (b).** If `X` has only countably many ergodic measures, then (i) holds. -/
theorem countably_many (h : {η : Law | Gd η}.Countable) : StI :=
  Od.corollary_two_b h

end OdometerDichotomy
