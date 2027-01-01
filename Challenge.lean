module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Vector.Basic
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Frequency one half or a 2-adic odometer: a dichotomy for smooth sequences

**This file covers only the alphabet `{1, 2}`.** The paper treats all alphabets of two letters with odd sum.

Letters are Booleans: `false` is 1 and `true` is 2. `X` is the space of two-sided smooth sequences, `S` is the
shift, and `C` exchanges the two letters. Exactly one of two things happens: some ergodic measure on `X` is
invariant under `C`, and then both letters have frequency exactly 1/2 almost surely; or every ergodic measure
on `X` has the 2-adic odometer as a factor. Which of the two holds is open.

Two short theorems come before the main ones. They are needed to define the permutations `g_k`.

The proofs are in `Solution.lean`.
-/

namespace OdometerDichotomy

open List MeasureTheory Filter Topology

/-! ## Smooth words -/

/-- `bump r` adds one to the first entry (`[1]` for the empty list). -/
def bump : List ℕ → List ℕ
  | [] => [1]
  | n :: r => (n + 1) :: r

/-- Run lengths of a word, in order. -/
def rl : List Bool → List ℕ
  | [] => []
  | a :: w => match w with
    | [] => [1]
    | b :: _ => if a = b then bump (rl w) else 1 :: rl w

/-- Drop a leading `1`. -/
def d1 (r : List ℕ) : List ℕ := if r.head? = some 1 then r.tail else r

/-- Drop a trailing `1`. -/
def dl (r : List ℕ) : List ℕ := if r.getLast? = some 1 then r.dropLast else r

/-- The derivative of a finite word: its run lengths, with a run of length 1 deleted at each end where one occurs,
as a word over `{1, 2}` (`true` is the letter 2). It is meant for words whose runs have length 1 or 2; a longer
run gives the letter 1. The paper uses only the derivative `Δ` of two-sided sequences. -/
def Dw (w : List Bool) : List Bool := (dl (d1 (rl w))).map (· == 2)

/-- `w` is smooth: none of `w, D(w), D²(w), …` has a run of length `≥ 3`. -/
def Smooth (w : List Bool) : Prop := ∀ k, ∀ n ∈ rl (Dw^[k] w), n ≤ 2

/-! ## Two-sided smooth sequences and ergodic measures -/

/-- The shift by `k`: `zsh k x z = x (z + k)`. -/
def zsh (k : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun z => x (z + k)

/-- The word of length `n` read from position `a`. -/
def wd (x : ℤ → Bool) (a : ℤ) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x (a + i)

/-- The space `X` of two-sided smooth sequences over `{1, 2}`: every finite factor is smooth. The paper says instead
that all the sequences `x, Δx, Δ²x, …` exist and have letters 1 and 2 only, which is the same condition. -/
def Xs : Set (ℤ → Bool) := {x | ∀ (a : ℤ) (n : ℕ), Smooth (wd x a n)}

/-- The exchange `C` of the letters 1 and 2. -/
def cpl (x : ℤ → Bool) : ℤ → Bool := fun z => !x z

/-- Measures on two-sided sequences. -/
abbrev Law := Measure (ℤ → Bool)

/-- The shift-invariant probability measures carried by `X`. -/
def MX : Set (Measure (ℤ → Bool)) :=
  {μ | IsProbabilityMeasure μ ∧ MeasurePreserving (zsh 1) μ μ ∧ μ Xsᶜ = 0}

/-- `η` is an ergodic measure on `X`. -/
def Gd (η : Law) : Prop := η ∈ MX ∧ Ergodic (zsh 1) η

/-! ## States, and crossing a word -/

/-- Numerical value of a letter: `false ↦ 1`, `true ↦ 2`. -/
def val (x : Bool) : ℕ := if x then 2 else 1

section

variable (v : Bool → ℕ)

/-- The word with run lengths `w` and first letter `c`. (This is not the space `X` of the paper, which is `Xs`.) -/
def X (c : Bool) : List Bool → List Bool
  | [] => []
  | x :: w => replicate (v x) c ++ X (!c) w

/-- The state `s` after crossing the word `w`. -/
def g : List Bool → List Bool → List Bool
  | _, [] => []
  | w, c :: s => (c ^^ w.length.bodd) :: g (X v c w) s

variable {v}

/-- Crossing a word keeps the length of a state. -/
@[simp] lemma length_g (w s : List Bool) : (g v w s).length = s.length := by
  sorry

/-- Crossing a word is injective on states. -/
theorem g_inj (w : List Bool) {s t : List Bool} (h : g v w s = g v w t) : s = t := by
  sorry

/-- The states of depth `k`: words of `k` letters. -/
abbrev St (k : ℕ) := List.Vector Bool k

variable (v) in

/-- `g_k(w)`: crossing the word `w`, as a permutation of the states of depth `k`. -/
noncomputable def gp (k : ℕ) (w : List Bool) : Equiv.Perm (St k) :=
  Equiv.ofBijective (fun s => ⟨g v w s.1,by rw [length_g]; exact s.2⟩)
    (Finite.injective_iff_bijective.1 fun s t h =>
      Subtype.ext (g_inj w (congrArg Subtype.val h)))

/-- Every set of states is measurable. -/
instance instMeasurableSpaceSt (k : ℕ) : MeasurableSpace (St k) := ⊤

/-- Every set of residues mod `2^k` is measurable. -/
instance instMeasurableSpaceZMod (k : ℕ) : MeasurableSpace (ZMod (2^k)) := ⊤

end

/-! ## The two cases -/

/-- Statement (i): some ergodic measure on `X` is invariant under the exchange of the letters. -/
def StI : Prop := ∃ μ, Gd μ ∧ μ.map cpl = μ

/-- The negation of (i): no ergodic measure on `X` is invariant under the exchange of the letters. -/
def H : Prop := ∀ η, Gd η → η.map cpl ≠ η

/-- Statement (ii) with (b) in the form of a clock. For every ergodic measure `μ` on `X` and every `k`: (a) there
are `2^k` measurable maps `F s` to the states with `F s (S y) = g_k(y_0) (F s y)`, and at almost every `y` their
values are all the states, each once; (b) some measurable function to `ℤ / 2^k` grows by 1 along the shift; (c)
the indicator of the letter 2 is a coboundary mod `2^k`. -/
def StII : Prop := ∀ μ, Gd μ → ∀ k,
  (∃ F : St k → (ℤ → Bool) → St k, (∀ s, Measurable (F s)) ∧
    ∀ᵐ y ∂μ, (∀ s, F s (zsh 1 y) = gp val k [y 0] (F s y)) ∧
      Function.Bijective fun s => F s y) ∧
  (∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧ ∀ᵐ x ∂μ, f (zsh 1 x) = f x+1) ∧
  (∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧
    ∀ᵐ x ∂μ, (if x 0 = true then 1 else 0) = f (zsh 1 x)-f x)

/-- `c` is an eigenvalue of `ξ`: some measurable `g`, not almost everywhere 0, has `g (S x) = c * g x` almost
everywhere. -/
def Eig (ξ : Law) (c : ℂ) : Prop := ∃ g : (ℤ → Bool) → ℂ, Measurable g ∧
  ¬(∀ᵐ x ∂ξ, g x = 0) ∧ ∀ᵐ x ∂ξ, g (zsh 1 x) = c*g x

/-- The number `exp(2πi / 2^k)`. -/
noncomputable def root (k : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/(2^k : ℕ))

/-- Statement (ii) as in the paper: as `StII`, but (b) says that `exp(2πi / 2^k)` is an eigenvalue. -/
def StE : Prop := ∀ μ, Gd μ → ∀ k,
  (∃ F : St k → (ℤ → Bool) → St k, (∀ s, Measurable (F s)) ∧
    ∀ᵐ y ∂μ, (∀ s, F s (zsh 1 y) = gp val k [y 0] (F s y)) ∧
      Function.Bijective fun s => F s y) ∧
  Eig μ (root k) ∧
  (∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧
    ∀ᵐ x ∂μ, (if x 0 = true then 1 else 0) = f (zsh 1 x)-f x)

variable {ξ : Law}

/-! ## The main theorems -/

/-- **Theorem 1 over `{1, 2}`.** Exactly one of (i) and (ii) holds, with (b) as an eigenvalue. -/
theorem dichotomy_eigenvalues :
    Xor StI StE := by
  sorry

/-- **Theorem 1 over `{1, 2}`, with clocks.** Exactly one of (i) and (ii) holds, with (b) as a function to `ℤ /
2^k` that grows by 1 along the shift. -/
theorem dichotomy_clocks :
    Xor StI StII := by
  sorry

/-- **Theorem 1, case (i).** If an ergodic measure on `X` is invariant under the exchange of the letters, then in
almost every sequence the letter 2 has frequency exactly 1/2, to the right and to the left. -/
theorem frequency_half (h : Gd ξ) (e : ξ.map cpl = ξ) : ∀ᵐ x ∂ξ, ∀ s : ℤ, s = 1 ∨ s = -1 →
    Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) := by
  sorry

/-- **Theorem 1, case (ii).** If (i) fails, every ergodic measure on `X` has the 2-adic odometer as a measurable
factor: there are functions `f k` to `ℤ / 2^k` that grow by 1 along the shift, fit together under reduction,
and take each value with mass `2^-k`. -/
theorem odometer_factor (h : H) (hξ : Gd ξ) : ∃ f : ∀ k : ℕ, (ℤ → Bool) → ZMod (2^k),
    (∀ k, Measurable (f k)) ∧
    (∀ᵐ x ∂ξ, ∀ k, f k (zsh 1 x) = f k x+1) ∧
    (∀ᵐ x ∂ξ, ∀ k, ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k)) (f (k+1) x) = f k x) ∧
    ∀ k c, ξ.real {x | f k x = c} = 1/2^k := by
  sorry

/-- **Corollary 2 (a).** If some ergodic measure on `X` lacks one of the eigenvalues `exp(2πi / 2^k)`, then (i)
holds. -/
theorem missing_eigenvalue (g : Gd ξ) {k : ℕ} (h : ¬Eig ξ (root k)) : StI := by
  sorry

/-- **Corollary 2 (a), weak mixing.** If 1 is the only eigenvalue of some ergodic measure on `X`, then (i) holds. -/
theorem weakly_mixing (g : Gd ξ) (h : ∀ c, Eig ξ c → c = 1) : StI := by
  sorry

/-- **Corollary 2 (a), total ergodicity.** If the square of the shift is ergodic for some ergodic measure on `X`,
then (i) holds. -/
theorem totally_ergodic (g : Gd ξ) (h : Ergodic (zsh 2) ξ) : StI := by
  sorry

/-- **Corollary 2 (b).** If `X` has only countably many ergodic measures, then (i) holds. -/
theorem countably_many (h : {η : Law | Gd η}.Countable) : StI := by
  sorry

end OdometerDichotomy
