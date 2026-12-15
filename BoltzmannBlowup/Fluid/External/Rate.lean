module

public import BoltzmannBlowup.Fluid.External.Orbit

/-!
# The profile error and the lower blow-up rate

Equation (1.6) of [AB] gives a positive lower bound and an error of
order τ^κ after normalization. We make the comparison constants in
`eq:profile` independent of the observation parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {u W : Field} {κ C c t r s : ℝ}

/-- Multiplication by a constant scales the homogeneous seminorm by its absolute value. -/
theorem gradNorm_smul (c : ℝ) {v : Vel → Vel} (hv : MemX v) :
    gradNorm (c • v) = |c| * gradNorm v := by
  simp only [gradNorm, spatialDerivative_smul _ c hv.differentiable, eLpNorm_const_smul,
    ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, Finset.mul_sum]

/-- The fourth-root factor expressed in terms of real powers. -/
theorem sqrt_ell_eq {T t : ℝ} (ht : t ≤ T) :
    Real.sqrt (ell T t) = (T-t) ^ ((1:ℝ)/4) := by
  unfold ell
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (sub_nonneg.mpr ht)]
  norm_num

private theorem sqrt_sqrt_le_two {a b : ℝ} (h : a ≤ 16*b) :
    Real.sqrt (Real.sqrt a) ≤ 2*Real.sqrt (Real.sqrt b) := by
  refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16), Real.sqrt_mul (Real.sqrt_nonneg 16)]
  rw [show (16:ℝ) = (2^2)^2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Nondegeneracy of the viscosity-two rate. -/
theorem AlpogeBuckmaster.lower (h : AlpogeBuckmaster u) :
    ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] ((1:ℝ)/2), c ≤ Real.sqrt (ell (1/2) t) * gradNorm (twice u t) := by
  obtain ⟨_,_,_,_,c,hc,_,_,H⟩ := h.asymptotics
  refine ⟨c,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
  change t < 1/2 at ht
  change 0 < t at ht'
  have ht₁ : 2*t ∈ Ico (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hp := sub_pos.mpr ht₁.2
  calc
    c = Real.sqrt (ell 1 (2*t)) * (c * (1-2*t) ^ (-(1:ℝ)/4)) := by
      rw [sqrt_ell_eq ht₁.2.le, neg_div, Real.rpow_neg hp.le]
      field_simp
    _ ≤ Real.sqrt (ell 1 (2*t)) * gradNorm (u (2*t)) :=
      mul_le_mul_of_nonneg_left (H _ ht₁).1 (Real.sqrt_nonneg _)
    _ ≤ (2*Real.sqrt (ell (1/2) t)) * gradNorm (u (2*t)) :=
      mul_le_mul_of_nonneg_right (sqrt_sqrt_le_two (by linarith)) (gradNorm_nonneg _)
    _ = _ := by
      change _ = _ * gradNorm ((2:ℝ) • u (2*t))
      rw [gradNorm_smul 2 (h.flow.memX ht₁), abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring

/-- The power error of (1.6) gives convergence in the full X norm after normalization. -/
theorem similar_error (h : StrongFlow 1 1 u) (hw : RotatingProfile W)
    (hk : 0 < κ)
    (he : ∀ t ∈ Ico (0:ℝ) 1, gradNorm (u t - similarFlow W t) ≤ C * (1-t) ^ (κ-1/4)) :
    Tendsto (fun t => Real.sqrt (ell 1 t) * xNorm (u t - similarFlow W t))
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := sobolev_X
  have ht : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)) (a := 1)))
  have hil := (ht.rpow_const (Or.inr hk.le)).const_mul (K*C)
  rw [Real.zero_rpow hk.ne', mul_zero] at hil
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hil
    (.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (xNorm_nonneg _)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
  have ht₁ : t ∈ Ico (0:ℝ) 1 := ⟨le_of_lt ht',ht⟩
  have H := (hb _ ((h.memX ht₁).sub (hw.similar_mem ht₁.2))).trans
    (mul_le_mul_of_nonneg_left (he _ ht₁) hK.le)
  refine (mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_ell_eq ht₁.2.le]
  have hpow : (1-t) ^ ((1:ℝ)/4) * (1-t) ^ (κ-1/4) = (1-t) ^ κ := by
    rw [← Real.rpow_add (sub_pos.mpr ht₁.2)]
    congr 1
    ring
  rw [← hpow]
  ring

private theorem path_error (h : StrongFlow 1 1 u) (hw : RotatingProfile W)
    (hr : r ∈ scaleRange (1/2)) (hs : s ∈ profileWindow) :
    let t := 2*(1/2-r^2*s)
    xNorm (profilePath (1/2) (twice u) r s -
      profilePath (1/2) (twice (similarFlow W)) r s) ≤
      4 * (Real.sqrt (ell 1 t) * xNorm (u t - similarFlow W t)) := by
  intro t
  have hr₀ := hr.1
  obtain ⟨ht,ht'⟩ := profile_time hr hs
  have ht₁ : t ∈ Ico (0:ℝ) 1 := ⟨by unfold t; linarith, by unfold t; linarith⟩
  have hm := (h.memX ht₁).sub (hw.similar_mem ht₁.2)
  change xNorm (rescale r ((2:ℝ) • u t) - rescale r ((2:ℝ) • similarFlow W t)) ≤ _
  rw [← rescale_sub, ← smul_sub, xNorm_rescale (hm.smul _) hr₀, xNorm_smul _ hm,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hr' : Real.sqrt r ≤ 2 * Real.sqrt (ell 1 t) := by
    have hle : r^2 ≤ 16 * (1-t) := by
      unfold t
      nlinarith only [mul_le_mul_of_nonneg_left hs.1 (sq_nonneg r), sq_nonneg r]
    simpa only [ell, Real.sqrt_sq hr₀.le] using sqrt_sqrt_le_two hle
  nlinarith only [mul_le_mul_of_nonneg_right hr' (xNorm_nonneg (u t - similarFlow W t))]

/-- Rotated discrete self-similarity plus the error estimate yield uniform path compactness. -/
theorem AlpogeBuckmaster.compact (h : AlpogeBuckmaster u) :
    CompactAtZero (1/2) (twice u) := by
  obtain ⟨W, hw, κ, hk, _, _, C, _, he⟩ := h.asymptotics
  have her := similar_error h.flow hw hk.1 (C := C) fun t ht => (he t ht).2.2
  intro r hr hr'
  obtain ⟨φ,hφ,hc⟩ := hw.compact r hr hr'
  refine ⟨φ,hφ,fun s hs => ?_⟩
  obtain ⟨v,hv⟩ := hc s hs
  refine ⟨v, fun ψ σ hψ hσ hσ' => ?_⟩
  apply (hv ψ σ hψ hσ hσ').trans
  · exact .of_forall fun n => (h.ns.memX (profile_time (hr _) (hσ n))).rescale (hr _).1
  let t := fun n => 2 * (1/2 - (r (φ (ψ n)))^2 * σ n)
  have ht : Tendsto t atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have H := (((hr'.comp (hφ.tendsto_atTop.comp hψ)).pow 2).mul hσ').const_sub (1/2)
      simpa [t, Function.comp_def] using H.const_mul 2
    · refine .of_forall fun n => ?_
      change 2*(1/2 - r (φ (ψ n))^2 * σ n) < 1
      linarith [(profile_time (hr (φ (ψ n))) (hσ n)).2]
  have H := (her.comp ht).const_mul 4
  rw [mul_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (.of_forall fun _ => xNorm_nonneg _)
    (.of_forall fun n => path_error h.flow hw (hr _) (hσ n))

/-- Verification of (H) for the viscosity-two solution of the conditional application. -/
theorem AlpogeBuckmaster.profile (h : AlpogeBuckmaster u) : Profile (1/2) (twice u) :=
  h.ns.profile h.compact h.lower

end BoltzmannBlowup.Fluid
