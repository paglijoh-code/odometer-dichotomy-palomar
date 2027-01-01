module

public import Mathlib

@[expose] public section

/-!
# The definitions on words used by the statements

These definitions have the text and the order of `Challenge.lean`. They are in one file because Lean shares the
auxiliary constants of pattern matching inside a file, and the comparison with `Challenge.lean` covers those
constants too.
-/

namespace OdometerDichotomy

open List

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

/-- Numerical value of a letter: `false ↦ 1`, `true ↦ 2`. -/
def val (x : Bool) : ℕ := if x then 2 else 1

variable (v : Bool → ℕ)

/-- The word with run lengths `w` and first letter `c`. (This is not the space `X` of the paper, which is `Xs`.) -/
def X (c : Bool) : List Bool → List Bool
  | [] => []
  | x :: w => replicate (v x) c ++ X (!c) w

/-- The state `s` after crossing the word `w`. -/
def g : List Bool → List Bool → List Bool
  | _, [] => []
  | w, c :: s => (c ^^ w.length.bodd) :: g (X v c w) s

end OdometerDichotomy
