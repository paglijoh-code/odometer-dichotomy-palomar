module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import OdometerDichotomy.Atoms
public import OdometerDichotomy.Cocycles
public import OdometerDichotomy.Derivative
public import OdometerDichotomy.Ergodic
public import OdometerDichotomy.Hull
public import OdometerDichotomy.Kolakoski
public import OdometerDichotomy.Laws
public import OdometerDichotomy.Lifts
public import OdometerDichotomy.Sections
public import OdometerDichotomy.States

@[expose] public section

/-! # The dichotomy, the odometer and eigenvalues -/

section

namespace OdometerDichotomy.Od

open OdometerDichotomy.TT OdometerDichotomy.TZ OdometerDichotomy.FG OdometerDichotomy.FL Set MeasureTheory Filter Topology

variable {ξ θ : Law}

/-- Statement (i): some ergodic measure on `X` is invariant under the exchange of the letters. -/
def _root_.OdometerDichotomy.StI : Prop := ∃ μ, Gd μ ∧ μ.map cpl = μ

/-- Statement (ii) with (b) in the form of a clock. For every ergodic measure `μ` on `X` and every `k`: (a) there
are `2^k` measurable maps `F s` to the states with `F s (S y) = g_k(y_0) (F s y)`, and at almost every `y` their
values are all the states, each once; (b) some measurable function to `ℤ / 2^k` grows by 1 along the shift; (c)
the indicator of the letter 2 is a coboundary mod `2^k`. -/
def _root_.OdometerDichotomy.StII : Prop := ∀ μ, Gd μ → ∀ k,
  (∃ F : St k → (ℤ → Bool) → St k, (∀ s, Measurable (F s)) ∧
    ∀ᵐ y ∂μ, (∀ s, F s (zsh 1 y) = gp val k [y 0] (F s y)) ∧
      Function.Bijective fun s => F s y) ∧
  (∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧ ∀ᵐ x ∂μ, f (zsh 1 x) = f x+1) ∧
  (∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧
    ∀ᵐ x ∂μ, (if x 0 = true then 1 else 0) = f (zsh 1 x)-f x)

theorem two_of_H (h : H) : StII := by
  intro μ hμ k
  obtain ⟨P,mP,hP⟩ := proposition_six h k μ hμ
  obtain ⟨f,mf,hf⟩ := clock h k hμ
  obtain ⟨u,mu,hu⟩ := lemma_seven h k hμ
  refine ⟨⟨fun s y => P y s,fun s => (measurable_of_countable fun p : Equiv.Perm (St k) => p s).comp mP,
    ?_⟩,⟨f,mf,hf⟩,fun x => u x-f x,(measurable_of_countable fun p : ZMod (2^k) × ZMod (2^k) =>
      p.1-p.2).comp (mu.prodMk mf),?_⟩
  · filter_upwards [hP] with y e
    exact ⟨fun s => by rw [e]; rfl,(P y).bijective⟩
  · filter_upwards [hf,hu] with x a b
    rw [a,b]
    cases x 0 <;> simp [val]; ring

/-- A function that grows by 1 mod 2 is a lock. -/
lemma lock_of_clock {f : (ℤ → Bool) → ZMod (2^1)} (hf : Measurable f)
    (h : ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1) : Locked ξ := by
  refine locked_iff.2 ⟨fun x => decide (f x = 1),
    (measurable_of_countable fun c : ZMod (2^1) => decide (c = 1)).comp hf,?_⟩
  filter_upwards [h] with x e
  rw [e]
  have : ∀ c : ZMod (2^1), decide (c+1 = 1) = (true ^^ decide (c = 1)) := by decide
  exact this _

/-- Exactly one of the two statements is true. -/
theorem dichotomy : Xor StI StII := by
  by_cases h : H
  · refine .inr ⟨two_of_H h,?_⟩
    rintro ⟨μ,g,e⟩; exact h μ g e
  · refine .inl ⟨?_,?_⟩
    · unfold H at h; push Not at h; exact h
    · intro t
      apply h
      intro μ g e
      obtain ⟨f,mf,hf⟩ := (t _ g.palm 1).2.1
      exact (lemma1_3 g.1 g.2).1 e (lock_of_clock mf hf)

lemma ergodic_back (h : Gd ξ) : Ergodic (zsh (-1)) ξ := by
  refine ⟨mp_zsh h.1 (-1),⟨fun s hs e => h.2.aeconst_set hs ?_⟩⟩
  have : zsh 1 ⁻¹' (zsh (-1) ⁻¹' s) = s := by
    ext x; change zsh (-1) (zsh 1 x) ∈ s ↔ x ∈ s; rw [back_one]
  have a := (mp_zsh h.1 1).quasiMeasurePreserving.preimage_ae_eq e
  rw [this] at a; exact a.symm

/-- In case (i) both letters have frequency 1/2 at almost every point, to the right and to the
left. -/
theorem half_frequency (h : Gd ξ) (e : ξ.map cpl = ξ) : ∀ᵐ x ∂ξ, ∀ s : ℤ, s = 1 ∨ s = -1 →
    Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) := by
  have := MX.prob h.1
  have m := measurableSet_letter true
  have f : ∫ x, ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) x ∂ξ = 1/2 := by
    rw [integral_indicator_const _ m,smul_eq_mul,mul_one]
    have a := mb_cpl h.1
    rw [e] at a; unfold mb freq at a; linarith
  have i : Integrable ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) ξ :=
    (integrable_const _).indicator m
  filter_upwards [h.2.ae_tendsto_birkhoffAverage i,(ergodic_back h).ae_tendsto_birkhoffAverage i]
    with x a b s hs
  rw [f] at a b
  rcases hs with rfl | rfl
  · exact a
  · exact b

/-- **The odometer.** In case (ii) there are functions f k that grow by 1 mod 2^k and fit together,
so they form one map to the 2-adic integers; each f k takes its values with equal mass 2^-k. -/
theorem odometer (h : H) (hξ : Gd ξ) : ∃ f : ∀ k : ℕ, (ℤ → Bool) → ZMod (2^k),
    (∀ k, Measurable (f k)) ∧
    (∀ᵐ x ∂ξ, ∀ k, f k (zsh 1 x) = f k x+1) ∧
    (∀ᵐ x ∂ξ, ∀ k, ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k)) (f (k+1) x) = f k x) ∧
    ∀ k c, ξ.real {x | f k x = c} = 1/2^k := by
  have := MX.prob hξ.1
  let T := fun k => {f : (ℤ → Bool) → ZMod (2^k) // Measurable f ∧
    ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1}
  let ca := fun k => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k))
  have step : ∀ k (f : T k), ∃ g : T (k+1), ∀ᵐ x ∂ξ, ca k (g.1 x) = f.1 x := by
    intro k ⟨f,mf,hf⟩
    obtain ⟨g,mg,hg⟩ := clock h (k+1) hξ
    have md : Measurable fun x => f x-ca k (g x) := (measurable_of_countable
      fun p : ZMod (2^k) × ZMod (2^(k+1)) => p.1-ca k p.2).comp (mf.prodMk mg)
    obtain ⟨c,hc⟩ := hξ.2.ae_eq_const_of_ae_eq_comp₀ md.nullMeasurable (by
      filter_upwards [hf,hg] with x a b
      change f (zsh 1 x)-ca k (g (zsh 1 x)) = f x-ca k (g x)
      rw [a,b,map_add,map_one]; ring)
    obtain ⟨d,hd⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (Nat.le_succ k)) c
    refine ⟨⟨fun x => g x+d,(measurable_of_countable (·+d)).comp mg,?_⟩,?_⟩
    · filter_upwards [hg] with x a
      rw [a]; ring
    · filter_upwards [hc] with x a
      have a : f x-ca k (g x) = c := a
      change ca k (g x+d) = f x
      rw [map_add]
      have hd : ca k d = c := hd
      rw [hd,← a]; ring
  choose nx hnx using step
  let f0 : T 0 := ⟨fun _ => 0,measurable_const,.of_forall fun _ => Subsingleton.elim (α := ZMod 1) _ _⟩
  let F : ∀ k, T k := fun k => Nat.rec f0 nx k
  refine ⟨fun k => (F k).1,fun k => (F k).2.1,ae_all_iff.2 fun k => (F k).2.2,
    ae_all_iff.2 fun k => hnx k (F k),fun k c => ?_⟩
  suffices key : ∀ f : (ℤ → Bool) → ZMod (2^k), Measurable f → (∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1) →
      ∀ c, ξ.real {x | f x = c} = 1/2^k from key _ (F k).2.1 (F k).2.2 c
  intro f mf hf c
  have ms : ∀ c, MeasurableSet {x | f x = c} := fun c => mf (measurableSet_singleton c)
  have s : ∀ c, ξ.real {x | f x = c+1} = ξ.real {x | f x = c} := by
    intro c
    have a : ξ (zsh 1 ⁻¹' {x | f x = c+1}) = ξ {x | f x = c+1} :=
      (mp_zsh hξ.1 1).measure_preimage (ms _).nullMeasurableSet
    unfold Measure.real
    rw [← a]
    congr 1
    refine measure_congr ?_
    filter_upwards [hf] with x b
    change f (zsh 1 x) = c+1 ↔ f x = c
    rw [b]; exact add_left_inj 1
  have s' : ∀ n : ℕ, ξ.real {x | f x = (n : ZMod (2^k))} = ξ.real {x | f x = 0} := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ,s,ih]
  have s2 : ∀ c, ξ.real {x | f x = c} = ξ.real {x | f x = 0} := fun c => by
    have := s' c.val
    rwa [ZMod.natCast_zmod_val] at this
  have t : ∑ c : ZMod (2^k), ξ.real {x | f x = c} = 1 := by
    have := sum_measureReal_preimage_singleton (μ := ξ) (f := f) Finset.univ
      fun c _ => ms c
    rw [Finset.coe_univ,preimage_univ,probReal_univ] at this
    exact this
  rw [Finset.sum_congr rfl fun c _ => s2 c,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul] at t
  rw [s2 c]
  push_cast at t
  field_simp
  linarith

/-- An ergodic law without one of the eigenvalues gives (i). -/
theorem corollary_two_a (hξ : Gd ξ) (k : ℕ) (h : ¬∃ f : (ℤ → Bool) → ZMod (2^k),
    Measurable f ∧ ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1) : StI := by
  by_contra n
  exact h (clock (fun μ g e => n ⟨μ,g,e⟩) k hξ)

/-- In case (ii) there are uncountably many ergodic laws. -/
theorem corollary_two_b (h : {η : Law | Gd η}.Countable) : StI := by
  by_contra n
  refine uncountable_laws (fun e => n ⟨nu,⟨nu_mem,e⟩,nu_cpl⟩) h

end OdometerDichotomy.Od

end

section

namespace OdometerDichotomy.Od

open OdometerDichotomy.TT OdometerDichotomy.TZ OdometerDichotomy.FG OdometerDichotomy.FL Set MeasureTheory Filter Topology

variable {ξ : Law}

/-- `c` is an eigenvalue of `ξ`: some measurable `g`, not almost everywhere 0, has `g (S x) = c * g x` almost
everywhere. -/
def _root_.OdometerDichotomy.Eig (ξ : Law) (c : ℂ) : Prop := ∃ g : (ℤ → Bool) → ℂ, Measurable g ∧
  ¬(∀ᵐ x ∂ξ, g x = 0) ∧ ∀ᵐ x ∂ξ, g (zsh 1 x) = c*g x

/-- The number `exp(2πi / 2^k)`. -/
noncomputable def _root_.OdometerDichotomy.root (k : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/(2^k : ℕ))

lemma root_one : root 1 = -1 := by
  unfold root
  rw [show 2*(Real.pi:ℂ)*Complex.I/((2^1 : ℕ):ℂ) = Real.pi*Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

lemma eig_of_clock [IsProbabilityMeasure ξ] {k : ℕ} {f : (ℤ → Bool) → ZMod (2^k)}
    (hf : Measurable f) (h : ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+1) : Eig ξ (root k) := by
  refine ⟨fun x => ZMod.stdAddChar (f x),
    (measurable_of_countable fun c : ZMod (2^k) => (ZMod.stdAddChar c : ℂ)).comp hf,?_,?_⟩
  · intro z
    obtain ⟨x,e⟩ := z.exists
    have e : (ZMod.stdAddChar (f x) : ℂ) = 0 := e
    rw [ZMod.stdAddChar_apply] at e
    exact Circle.coe_ne_zero _ e
  · filter_upwards [h] with x e
    have a := ZMod.stdAddChar_coe (N := 2^k) 1
    rw [Int.cast_one,Int.cast_one,mul_one] at a
    rw [e,AddChar.map_add_eq_mul,a,mul_comm]; rfl

/-- The eigenvalue -1 is a lock. -/
lemma lock_of_eig (h : Gd ξ) (e : Eig ξ (-1)) : Locked ξ := by
  obtain ⟨g,mg,nz,hg⟩ := e
  have m0 : Measurable fun x => decide (g x = 0) :=
    measurable_to_bool (by
      have : (fun x => decide (g x = 0)) ⁻¹' {true} = g ⁻¹' {0} := by ext x; simp
      rw [this]; exact mg (measurableSet_singleton 0))
  obtain ⟨c,hc⟩ := inv_const h.2 m0 (by filter_upwards [hg] with x e; rw [e]; simp)
  have nz' : ∀ᵐ x ∂ξ, g x ≠ 0 := by
    cases c
    · filter_upwards [hc] with x e; exact of_decide_eq_false e
    · exact absurd (by filter_upwards [hc] with x e; exact of_decide_eq_true e) nz
  refine locked_iff.2 ⟨fun x => decide (0 < (g x).re ∨ (g x).re = 0 ∧ 0 < (g x).im),
    measurable_to_bool ?_,?_⟩
  · have : (fun x => decide (0 < (g x).re ∨ (g x).re = 0 ∧ 0 < (g x).im)) ⁻¹' {true} =
        {x | 0 < (g x).re} ∪ ({x | (g x).re = 0} ∩ {x | 0 < (g x).im}) := by ext x; simp
    rw [this]
    have r : Measurable fun x => (g x).re := Complex.measurable_re.comp mg
    have i : Measurable fun x => (g x).im := Complex.measurable_im.comp mg
    exact (measurableSet_lt measurable_const r).union
      ((measurableSet_eq_fun r measurable_const).inter (measurableSet_lt measurable_const i))
  · filter_upwards [hg,nz'] with x e n
    change _ = (true ^^ _)
    rw [e,neg_one_mul,Complex.neg_re,Complex.neg_im,Bool.true_xor,← decide_not]
    refine decide_eq_decide.2 ?_
    have n' : ¬((g x).re = 0 ∧ (g x).im = 0) := fun q => n (Complex.ext q.1 q.2)
    rcases lt_trichotomy (g x).re 0 with a | a | a
    · exact ⟨fun _ q => q.elim (fun b => lt_asymm a b) fun b => a.ne b.1,
        fun _ => .inl (neg_pos.2 a)⟩
    · have b : (g x).im ≠ 0 := fun b => n' ⟨a,b⟩
      simp only [a,neg_zero,lt_irrefl,false_or,true_and,neg_pos,not_lt]
      exact ⟨le_of_lt,fun q => lt_of_le_of_ne q b⟩
    · refine ⟨fun q => ?_,fun q => absurd (.inl a) q⟩
      rcases q with q | q
      · linarith
      · linarith [q.1]

/-- Statement (ii) as in the paper: as `StII`, but (b) says that `exp(2πi / 2^k)` is an eigenvalue. -/
def _root_.OdometerDichotomy.StE : Prop := ∀ μ, Gd μ → ∀ k,
  (∃ F : St k → (ℤ → Bool) → St k, (∀ s, Measurable (F s)) ∧
    ∀ᵐ y ∂μ, (∀ s, F s (zsh 1 y) = gp val k [y 0] (F s y)) ∧
      Function.Bijective fun s => F s y) ∧
  Eig μ (root k) ∧
  (∃ f : (ℤ → Bool) → ZMod (2^k), Measurable f ∧
    ∀ᵐ x ∂μ, (if x 0 = true then 1 else 0) = f (zsh 1 x)-f x)

/-- With eigenvalues. -/
theorem theorem_one : Xor StI StE := by
  rcases dichotomy with ⟨i,_⟩ | ⟨t,n⟩
  · refine .inl ⟨i,fun t => ?_⟩
    obtain ⟨μ,g,e⟩ := i
    have a := (t _ g.palm 1).2.1
    rw [root_one] at a
    exact (lemma1_3 g.1 g.2).1 e (lock_of_eig g.palm a)
  · refine .inr ⟨fun μ g k => ?_,n⟩
    have := MX.prob g.1
    obtain ⟨a,⟨f,mf,hf⟩,c⟩ := t μ g k
    exact ⟨a,eig_of_clock mf hf,c⟩

/-- A missing eigenvalue gives (i). -/
theorem missing (g : Gd ξ) {k : ℕ} (h : ¬Eig ξ (root k)) : StI := by
  have := MX.prob g.1
  exact corollary_two_a g k fun ⟨_,mf,hf⟩ => h (eig_of_clock mf hf)

/-- A law whose only eigenvalue is 1 (weak mixing) gives (i). -/
theorem weak_mixing (g : Gd ξ) (h : ∀ c, Eig ξ c → c = 1) : StI := by
  refine missing g (k := 1) fun e => ?_
  have := h _ e
  rw [root_one] at this
  norm_num at this

/-- A law for which the square of the shift is ergodic gives (i). -/
theorem totally_ergodic (g : Gd ξ) (h : Ergodic (zsh 2) ξ) : StI := by
  have := MX.prob g.1
  refine missing g (k := 1) fun e => ?_
  rw [root_one] at e
  obtain ⟨q,mq,hq⟩ := locked_iff.1 (lock_of_eig g e)
  have a : ∀ᵐ x ∂ξ, q (zsh 1 (zsh 1 x)) = (true ^^ q (zsh 1 x)) :=
    (mp_zsh g.1 1).quasiMeasurePreserving.ae hq
  obtain ⟨c,hc⟩ := inv_const h mq (by
    filter_upwards [hq,a] with x b d
    have b : q (zsh 1 x) = (true ^^ q x) := b
    rw [← one_one,d,b,Bool.true_xor,Bool.true_xor,Bool.not_not])
  have b := (mp_zsh g.1 1).quasiMeasurePreserving.ae hc
  obtain ⟨x,x1,x2,x3⟩ := (hc.and (b.and hq)).exists
  have x3 : q (zsh 1 x) = (true ^^ q x) := x3
  rw [x2,x1] at x3
  cases c <;> simp at x3

end OdometerDichotomy.Od

end
