# Frequency one half or a 2-adic odometer: a dichotomy for smooth sequences

This is a Lean 4 proof of the main theorem of a paper on smooth sequences, **for the alphabet `{1, 2}` only**. The paper proves the
theorem for every alphabet of two letters with odd sum. The other alphabets are not formalized.

The Kolakoski sequence `K = 1221121221221121122…` is its own sequence of run lengths. It is not known whether the letter 2 has
frequency 1/2 in `K`. One can ask the same for all two-sided *smooth* sequences. In such a sequence,
one can pass to run lengths again and again and always gets a sequence over `{1, 2}`. Let `X` be the space of these sequences, with the
shift. Exactly one of the following is true.

- **Frequency one half.** Some ergodic measure on `X` is invariant under the exchange of the letters 1 and 2. For such a measure, both
  letters have frequency exactly 1/2 in almost every sequence.
- **Odometer.** Every ergodic measure on `X` has all the eigenvalues `exp(2πi / 2^k)`, and the 2-adic odometer as a factor. The
  parity of a position, and its residue modulo each `2^k`, can then be read off from the sequence up to a constant.

Which of the two is true is open. The first is true if some ergodic measure on `X` is weakly mixing or totally ergodic, or if `X` has
only countably many ergodic measures. **The theorems do not say
that the letter 2 has a frequency in `K`, or what it is.**

## What is proved

`Challenge.lean` states 10 theorems. `Solution.lean` proves them. All names are in the namespace `OdometerDichotomy`.

| Declaration | Statement | In the paper |
| --- | --- | --- |
| `length_g` | Crossing a word keeps the length of a state. | Section 3, definition of g_k |
| `g_inj` | Crossing a word is injective on states. | Section 3, definition of g_k |
| `dichotomy_eigenvalues` | Exactly one of (i) and (ii) holds, with (b) as an eigenvalue. | Theorem 1, for {1, 2} |
| `dichotomy_clocks` | Exactly one of (i) and (ii) holds, with (b) as a function that grows by 1 mod 2^k. | Theorem 1, for {1, 2} |
| `frequency_half` | Under an ergodic measure that is invariant under the exchange, 2 has frequency 1/2 to the right and to the left. | Theorem 1, case (i), for {1, 2} |
| `odometer_factor` | If (i) fails, every ergodic measure has the 2-adic odometer as a factor. | Theorem 1, case (ii), for {1, 2} |
| `missing_eigenvalue` | A missing eigenvalue exp(2 pi i/2^k) gives (i). | Corollary 2 (a), for {1, 2} |
| `weakly_mixing` | A weakly mixing measure gives (i). | Corollary 2 (a), for {1, 2} |
| `totally_ergodic` | A measure for which the square of the shift is ergodic gives (i). | Corollary 2 (a), for {1, 2} |
| `countably_many` | Countably many ergodic measures give (i). | Corollary 2 (b), for {1, 2} |

**What is not proved.**

- Theorem 1 and Corollary 2 over any other alphabet of two letters with odd sum.
- Theorem 3, the explicit example over {1, b}, and the other results of its section: Lemma 9, Proposition 10 and
  Remark 11.
- Which of the two cases of Theorem 1 holds over {1, 2}, which is open, and the frequency of 2 in the Kolakoski
  sequence itself.
- Lemmas 4, 5 and 8, Corollary 6 and Proposition 7, which are not listed as theorems of this project: the library
  proves what it needs from them over {1, 2}.

## The source

Johnny Paglino, *Frequency one half or a 2-adic odometer: a dichotomy for smooth sequences*, [hexagon:2701.00713](https://hexagonmath.org/abs/2701.00713), version 1. The numbers
here are those of the paper. No result is assumed.

The proofs come from the repository [kolakoski-results](https://github.com/paglijoh-code/kolakoski-results),
which the paper names. Names and file layout have changed.

## Differences from the paper

- The alphabet is `{1, 2}` throughout. The paper has any two positive integers `a`, `b` with `a + b` odd as letters.
- Letters are Booleans: `false` is 1 and `true` is 2. Two-sided sequences are functions from `ℤ` to `Bool`. Measures
  on `X` are measures on all sequences that give mass 0 to the complement of `X`, and functions on `X` are functions
  on all sequences.
- `X` is defined by finite words: every factor of `x` is smooth, where a word is smooth if its iterated derivatives
  have no run of three equal letters. The derivative of a finite word is its word of run lengths, where a 1 at either
  end is dropped. The paper asks instead that `x, Δx, Δ²x, …` are all sequences over `{1, 2}`. The two conditions are
  equivalent, because the derivative of a factor of `x` is a factor of `Δx`, and every factor of `Δx` lies in the
  derivative of a longer factor of `x`. This equivalence is not a listed theorem.
- The derivative of a finite word has a value for every word. Smoothness excludes the words with a run of three equal
  letters, where the value has no meaning.
- Statement (ii) is for all natural numbers `k`. The paper has `k ≥ 1`; the case `k = 0` is trivial.
- In (ii)(a) the `2^k` maps are indexed by the states, and at almost every `y` the map from the index to the value is
  a bijection of the states.
- In (ii)(c) only the coboundary equation for one step is stated. The formula for the number of letters 2 in `n` steps
  is its sum and is not stated separately.
- Theorem 1 is stated twice: `dichotomy_eigenvalues` has (b) as in the paper, and `dichotomy_clocks` has (b) as a
  measurable function to `ℤ / 2^k` that grows by 1 along the shift.
- The frequency is stated for the letter 2. For the letter 1 it follows, since the two frequencies add up to 1. The
  average to the left starts at the origin.
- The odometer factor is given by functions `f k` to `ℤ / 2^k` that fit together, and not as one map to the 2-adic
  integers. Each value of `f k` has mass `2^-k`, so the image measure is the Haar measure.
- Weak mixing is stated as the property that 1 is the only eigenvalue. Total ergodicity is used only for the square of
  the shift, which is a weaker hypothesis than in the paper.
- The last sentence of Corollary 2, that there are uncountably many ergodic measures in case (ii), follows from
  `countably_many` and the dichotomy and is not stated separately.
- The first two theorems of the list, `length_g` and `g_inj`, are needed inside the definition of the permutations
  `g_k`.
- The proofs follow the author's working notes. They do not always follow the order of the paper.

## Files

| File in `OdometerDichotomy/` | Content | In the paper |
| --- | --- | --- |
| `Statement.lean` | Definitions on words used by the statements, as in `Challenge.lean` | Section 2 |
| `Kolakoski.lean` | Run expansion and the Kolakoski sequence | background |
| `Smooth.lean` | Smooth words and their derivatives | Section 2 |
| `Ergodic.lean` | Birkhoff's theorem, mean convergence and the ergodic decomposition | general ergodic theory |
| `Hull.lean` | The space of two-sided smooth sequences | Section 2 |
| `Derivative.lean` | The derivative on two-sided sequences | Section 2 |
| `Averages.lean` | Laws and letter averages along rows | Section 2 |
| `Lifts.lean` | Lifts of laws to the next row | Section 2 |
| `Cocycles.lean` | Coboundaries over the shift | Sections 4, 5 |
| `Laws.lean` | Ergodic laws, the exchange of letters and mass | Section 2 |
| `Atoms.lean` | The ergodic decomposition has no atoms | Section 5, Corollary 2 (b) |
| `States.lean` | Crossing a word, and divisibility | Section 3 |
| `Sections.lean` | States as functions of the sequence | Section 4 |
| `Dichotomy.lean` | The dichotomy, the odometer and eigenvalues | Section 5, Theorem 1, Corollary 2 |

## How it was made

The author is Johnny Paglino (ORCID [0009-0004-6768-9612](https://orcid.org/0009-0004-6768-9612)).
The results were discovered with AI research tools, directed by the author. The text of the paper and the Lean
files were written mainly by AI tools. **No person has checked the proof line by line, and there has been no peer
review.**

The proof contains no `sorry` and no `native_decide`. It uses only Lean's three standard axioms:
`propext`, `Classical.choice` and `Quot.sound`. The `sorry`s in `Challenge.lean` are deliberate:
that file only states the theorems.

## Checking it

The project uses Lean and Mathlib v4.36.0.

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The last command needs Linux and `bubblewrap`. GitHub Actions runs all of these checks. The layout and
the scripts come from the [Palomar](https://palomar-registry.org/) template; submissions to Palomar go
through <https://submit.palomar-registry.org/>.

## Licence

Apache License 2.0, see `LICENSE`. The paper has its own licence.
