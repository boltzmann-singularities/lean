module

public import Boltzmann.Radial.Examples
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Sharp order of the time singularity

The conclusions after `theo:main` concern genuine limits at time one.
The signed estimate of §2 implies uniform divergence to minus infinity
on the phase ball and on the class of averaging tests. In addition, the
last continuous time derivative has infinite left slope at the focus.

Theorem 1 (`theo:main`). See `Blowup.phaseMean_slope_atBot` and
`no_left_derivative_of_slope_atBot`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter
open scoped Topology

variable {f : Gas} {a ε δ c C : ℝ} {n j i : ℕ} {x v : Vel} {ψ : Vel × Vel → ℝ}

/-- Every interior time derivative guaranteed by `PhaseRegular` is continuous
at the focus when expressed using the ordinary time derivative. -/
theorem PhaseRegular.continuousAt_timeD (hr : PhaseRegular j f) (hi : i ≤ j) (x v : Vel) :
    ContinuousAt (fun t => timeD i f t x v) 1 := by
  have h : ContinuousOn (fun t => slabD i f t x v) (Icc 0 2) :=
    (hr.continuousOn_slabD hi).comp' (f := fun t => (t,x,v)) (by fun_prop)
      (fun _ ht => ⟨ht, mem_univ _⟩)
  apply (h.continuousAt (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2))).congr
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    with t ht
  exact hr.slabD_eq hi ht x v

private theorem before_focus :
    Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : ContinuousAt (fun t : ℝ => 1 - t) 1 := by fun_prop
    simpa using (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht

private theorem rate_before (a : ℝ) (n : ℕ) (hε : 0 < ε) (hc : 0 < c) :
    Tendsto (fun t => c * ε ^ 2 * rate a n (1 - t)) (𝓝[<] 1) atTop :=
  ((rate_tendsto_atTop a n).comp before_focus).const_mul_atTop (by positivity)

/-- The time derivative of order j+1 diverges to minus infinity uniformly
over the closed phase ball. -/
theorem Blowup.uniform_atBot (h : Blowup a n j ε δ c C f) (hε : 0 < ε) (hc : 0 < c)
    (B : ℝ) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ → timeD (j+1) f t x v ≤ B := by
  filter_upwards [before_focus.eventually h,
    (rate_before a n hε hc).eventually (eventually_ge_atTop (-B))] with t ht h'
  intro x v hxv
  have he := h'.trans (ht x v hxv).1
  rwa [sub_sub_cancel, neg_le_neg_iff] at he

/-- Signed pointwise limit in `eq:blow`. -/
theorem Blowup.tendsto_atBot (h : Blowup a n j ε δ c C f) (hε : 0 < ε) (hc : 0 < c)
    (hxv : ‖x‖ + ‖v‖ ≤ δ) :
    Tendsto (fun t => timeD (j+1) f t x v) (𝓝[<] 1) atBot :=
  Filter.tendsto_atBot.mpr fun B => (h.uniform_atBot hε hc B).mono fun _ ht => ht x v hxv

/-- The divergence is also uniform over the class of nonnegative,
unit-mass averaging tests from §2. -/
theorem Blowup.uniform_phaseMean_atBot (h : Blowup a n j ε δ c C f)
    (hf : SmoothOffFocus f) (hε : 0 < ε) (hc : 0 < c) (B : ℝ) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ ψ : Vel × Vel → ℝ, PhaseTest δ ψ →
      iteratedDeriv (j+1) (phaseMean ψ f) t ≤ B := by
  filter_upwards [before_focus.eventually (h.phaseMean_estimate hf),
    (rate_before a n hε hc).eventually (eventually_ge_atTop (-B))] with t ht h'
  intro ψ hψ
  have he := h'.trans (ht ψ hψ).1
  rwa [sub_sub_cancel, neg_le_neg_iff] at he

/-- Divergence of the ordinary derivative of the phase mean. -/
theorem Blowup.phaseMean_tendsto_atBot (h : Blowup a n j ε δ c C f)
    (hf : SmoothOffFocus f) (hε : 0 < ε) (hc : 0 < c) (hψ : PhaseTest δ ψ) :
    Tendsto (iteratedDeriv (j+1) (phaseMean ψ f)) (𝓝[<] 1) atBot :=
  Filter.tendsto_atBot.mpr fun B =>
    (h.uniform_phaseMean_atBot hf hε hc B).mono fun _ ht => ht ψ hψ

/-- Exact criterion for blow-up of the first time derivative after
`theo:main`, stated as a limit at each point of the phase ball. -/
theorem Blowup.first_derivative_iff {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (h : Blowup a n (k p γ s) ε δ c C f) (hr : PhaseRegular (k p γ s) f)
    (hε : 0 < ε) (hc : 0 < c) (hxv : ‖x‖ + ‖v‖ ≤ δ) :
    Tendsto (fun t => timeD 1 f t x v) (𝓝[<] 1) atBot ↔ 5 < p ∧ p ≤ 3 + d γ s := by
  rw [← hp.k_eq_zero_iff]
  constructor
  · intro ht
    by_contra hk
    have h₁ := hr.continuousAt_timeD (Nat.one_le_iff_ne_zero.mpr hk) x v
    exact not_tendsto_atBot_of_tendsto_nhds (h₁.tendsto.mono_left nhdsWithin_le_nhds) ht
  · intro hk
    rw [hk] at h
    exact h.tendsto_atBot hε hc hxv

private theorem slope_before {g : ℝ → ℝ} (hε : 0 < ε) (hc : 0 < c)
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), c * ε ^ 2 * (u * rate a n u) ≤ g (1-u) - g 1) :
    Tendsto (slope g 1) (𝓝[<] 1) atBot := by
  refine tendsto_atBot.mpr fun B => ?_
  filter_upwards [before_focus.eventually h, self_mem_nhdsWithin,
    (rate_before a n hε hc).eventually (eventually_ge_atTop (-B))] with t ht ht' h'
  rw [sub_sub_cancel] at ht
  rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr (show t < 1 from ht'))]
  refine le_trans ?_ ht
  have hs := mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr (show t ≤ 1 from le_of_lt ht'))
  linarith only [hs]

/-- Infinite negative slope of the last continuous derivative at each
point of the phase ball, even at the logarithmic endpoint. -/
theorem Blowup.slope_atBot (h : Blowup a n j ε δ c C f)
    (hf : SmoothOffFocus f) (hr : PhaseRegular j f) (ha : 0 ≤ a) (ha1 : a < 1)
    (hε : 0 < ε) (hc : 0 < c) (hC : 0 ≤ C) (hxv : ‖x‖ + ‖v‖ ≤ δ) :
    Tendsto (slope (fun t => timeD j f t x v) 1) (𝓝[<] 1) atBot := by
  obtain ⟨_, _, hmod⟩ := h.pointwise_modulus hf hr ha ha1 hc.le hC
  exact slope_before hε hc (hmod.mono fun _ hu => (hu x v hxv).1)

/-- Infinite negative slope of the last continuous derivative of the mean. -/
theorem Blowup.phaseMean_slope_atBot (h : Blowup a n j ε δ c C f)
    (hf : SmoothOffFocus f) (hr : PhaseRegular j f) (ha : 0 ≤ a) (ha1 : a < 1)
    (hε : 0 < ε) (hc : 0 < c) (hC : 0 ≤ C) (hψ : PhaseTest δ ψ) :
    Tendsto (slope (iteratedDeriv j (phaseMean ψ f)) 1) (𝓝[<] 1) atBot := by
  obtain ⟨_, _, hmod⟩ := h.phaseMean_modulus hf hr ha ha1 hc.le hC
  exact slope_before hε hc (hmod.mono fun _ hu => (hu ψ hψ).1)

/-- No finite left derivative can agree with an infinite negative slope. -/
theorem no_left_derivative_of_slope_atBot {g : ℝ → ℝ}
    (ht : Tendsto (slope g 1) (𝓝[<] 1) atBot) :
    ¬ DifferentiableWithinAt ℝ g (Iic 1) 1 := by
  intro h
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp h.hasDerivWithinAt
  rw [Iic_sdiff_right] at hs
  exact not_tendsto_atBot_of_tendsto_nhds hs ht

end Boltzmann
