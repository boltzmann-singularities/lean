module

public import BoltzmannBlowup.Collision.Geometry
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FieldSimp

/-!
# Changing the incoming velocity at fixed scattering direction

The gain in (1.1), `eq:boltzmann`, has a useful representation for the
velocity weights in the last paragraph of Remark 3 (`rem:schwartz`).
Translate the incoming velocity to zero. At fixed direction σ the outgoing
partner y determines the incoming partner outside the line spanned by σ.
The inverse map takes y to 2y + ρσ, where ρ = −‖y‖²/⟪σ,y⟫ is the incoming
relative speed. Its derivative is twice the identity plus a rank-one map.
The matrix determinant identity reduces the Jacobian to one dimension.

`lintegral_postW_fixed` gives the change of variables and
`lintegral_postW_ratio` evaluates the resulting one-dimensional
substitution in the angular average. Both use extended integrals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup

/-- Incoming relative speed recovered from the outgoing velocity and direction. -/
private def radiusInv (σ y : Vel) : ℝ := -(‖y‖ ^ 2) / inner ℝ σ y

/-- Incoming partner reconstructed on the negative half-space. -/
private def incomingInv (σ y : Vel) : Vel := (2 : ℝ) • y + radiusInv σ y • σ

/-- Outgoing partner in the frame where the other incoming velocity is zero. -/
private def outgoingFixed (σ x : Vel) : Vel := (1 / 2 : ℝ) • (x - ‖x‖ • σ)

private theorem incomingInv_norm {σ y : Vel} (hσ : ‖σ‖ = 1) (hy : inner ℝ σ y < 0) :
    ‖incomingInv σ y‖ = radiusInv σ y := by
  have hr : 0 ≤ radiusInv σ y :=
    div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) hy.le
  have hprod : radiusInv σ y * inner ℝ σ y = -(‖y‖ ^ 2) :=
    div_mul_cancel₀ _ hy.ne
  apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
  rw [incomingInv, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm σ y, norm_smul, norm_smul, Real.norm_of_nonneg hr, hσ,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [hprod]

private theorem outgoingFixed_incomingInv {σ y : Vel} (hσ : ‖σ‖ = 1) (hy : inner ℝ σ y < 0) :
    outgoingFixed σ (incomingInv σ y) = y := by
  rw [outgoingFixed, incomingInv_norm hσ hy, incomingInv, add_sub_cancel_right]
  module

private theorem incomingInv_image {σ x : Vel} (hσ : ‖σ‖ = 1) (hx : x ∉ ℝ ∙ σ) :
    x ∈ incomingInv σ '' {y | inner ℝ σ y < 0} := by
  let y := outgoingFixed σ x
  have hy : y ≠ 0 := by
    intro h
    apply hx
    have h' : x - ‖x‖ • σ = 0 :=
      (smul_eq_zero.mp h).resolve_left (by norm_num)
    exact Submodule.mem_span_singleton.mpr ⟨‖x‖, (sub_eq_zero.mp h').symm⟩
  have hdist : ‖y‖ ^ 2 = -‖x‖ * inner ℝ σ y := by
    unfold y outgoingFixed
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul, hσ,
      Real.norm_of_nonneg (norm_nonneg x), real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hσ, real_inner_comm σ x]
    ring
  have hc : inner ℝ σ y < 0 := by
    by_contra! h
    exact (sq_pos_of_pos (norm_pos_iff.mpr hy)).not_ge
      (hdist.trans_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) h))
  have hr : radiusInv σ y = ‖x‖ := by
    rw [radiusInv, div_eq_iff hc.ne, hdist]
    ring
  refine ⟨y, hc, ?_⟩
  rw [incomingInv, hr]
  unfold y outgoingFixed
  module

private theorem incomingInv_full {σ : Vel} (hσ : ‖σ‖ = 1) :
    ∀ᵐ x, x ∈ incomingInv σ '' {y | inner ℝ σ y < 0} := by
  have hs : ℝ ∙ σ ≠ ⊤ := by
    intro h
    have hσ' : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [hσ]; norm_num)
    have hdim := finrank_span_singleton (K := ℝ) hσ'
    rw [h] at hdim
    simp [Vel] at hdim
  have hx : ∀ᵐ x, x ∉ ℝ ∙ σ := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule volume (ℝ ∙ σ) hs
  exact hx.mono fun x => incomingInv_image hσ

private theorem det_one_add_pair (A : ℝ →ₗ[ℝ] Vel) (B : Vel →ₗ[ℝ] ℝ) :
    LinearMap.det (1 + A.comp B) = 1 + B (A 1) := by
  let e := Module.finBasis ℝ Vel
  let b := Module.Basis.singleton Unit ℝ
  have h : LinearMap.det (1 + A.comp B) = LinearMap.det (1 + B.comp A) := by
    rw [← LinearMap.det_toMatrix e, ← LinearMap.det_toMatrix b,
      map_add, map_add, LinearMap.toMatrix_one, LinearMap.toMatrix_one,
      LinearMap.toMatrix_comp e b e, LinearMap.toMatrix_comp b e b,
      Matrix.det_one_add_mul_comm]
  rw [h, LinearMap.det_ring]
  rfl

private theorem det_incoming_rank_one (σ : Vel) (D : Vel →L[ℝ] ℝ) :
    ((2 : ℝ) • ContinuousLinearMap.id ℝ Vel + D.smulRight σ).det =
      8 * (1 + D σ / 2) := by
  let A := LinearMap.toSpanSingleton ℝ Vel σ
  let B := (1 / 2 : ℝ) • D.toLinearMap
  have he : ((2 : ℝ) • ContinuousLinearMap.id ℝ Vel + D.smulRight σ).toLinearMap =
      (2 : ℝ) • (1 + A.comp B) := by
    ext1 x
    simp only [ContinuousLinearMap.coe_coe, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.add_apply,
      one_apply_eq_self, LinearMap.comp_apply, A, B, LinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    module
  rw [ContinuousLinearMap.det, he, LinearMap.det_smul, det_one_add_pair]
  simp only [A, B, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, one_smul,
    ContinuousLinearMap.coe_coe, smul_eq_mul, show Module.finrank ℝ Vel = 3 by simp [Vel]]
  ring

private theorem radiusInv_deriv {σ y : Vel} (hσ : ‖σ‖ = 1) (hy : inner ℝ σ y < 0) :
    HasFDerivAt (radiusInv σ) (fderiv ℝ (radiusInv σ) y) y ∧
      fderiv ℝ (radiusInv σ) y σ = -2 + ‖y‖ ^ 2 / (inner ℝ σ y) ^ 2 := by
  have hd : HasFDerivAt (fun z => inner ℝ σ z) (innerSL ℝ σ) y :=
    (innerSL ℝ σ).hasFDerivAt
  have hi := (hasDerivAt_inv hy.ne).comp_hasFDerivAt y hd
  have hr := ((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.fun_neg).fun_mul hi
  simp only [Function.comp_def, id_eq, ← div_eq_mul_inv] at hr
  unfold radiusInv
  rw [hr.fderiv]
  refine ⟨hr, ?_⟩
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hσ,
    real_inner_comm σ y]
  field_simp [hy.ne]
  ring

/-- The derivative of the inverse map, written as a rank-one perturbation. -/
private def incomingInvDeriv (σ y : Vel) : Vel →L[ℝ] Vel :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ Vel + (fderiv ℝ (radiusInv σ) y).smulRight σ

private theorem incomingInv_deriv {σ y : Vel} (hσ : ‖σ‖ = 1) (hy : inner ℝ σ y < 0) :
    HasFDerivAt (incomingInv σ) (incomingInvDeriv σ y) y := by
  exact ((hasFDerivAt_id (𝕜 := ℝ) y).fun_const_smul (2 : ℝ)).fun_add
    ((radiusInv_deriv hσ hy).1.smul_const σ)

private theorem incomingInv_det {σ y : Vel} (hσ : ‖σ‖ = 1) (hy : inner ℝ σ y < 0) :
    |(incomingInvDeriv σ y).det| = 4 * ‖y‖ ^ 2 / (inner ℝ σ y) ^ 2 := by
  rw [incomingInvDeriv, det_incoming_rank_one, (radiusInv_deriv hσ hy).2]
  have he : 8 * (1 + (-2 + ‖y‖ ^ 2 / (inner ℝ σ y) ^ 2) / 2) =
      4 * ‖y‖ ^ 2 / (inner ℝ σ y) ^ 2 := by ring
  rw [he, abs_of_nonneg (by positivity)]

/-- At fixed scattering direction the outgoing partner ranges over an
open half-space. The incoming speed and Jacobian there are explicit. -/
theorem lintegral_postW_fixed (σ : Vel) (hσ : ‖σ‖ = 1) (F : Vel → ℝ → ℝ≥0∞) :
    (∫⁻ w : Vel, F ((1 / 2 : ℝ) • (w - ‖w‖ • σ)) ‖w‖) =
      ∫⁻ y in {y : Vel | inner ℝ σ y < 0},
        ENNReal.ofReal (4 * ‖y‖ ^ 2 / (inner ℝ σ y) ^ 2) *
          F y (-(‖y‖ ^ 2) / inner ℝ σ y) := by
  have hmeas : MeasurableSet {y : Vel | inner ℝ σ y < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hinj : InjOn (incomingInv σ) {y | inner ℝ σ y < 0} := by
    intro x hx y hy he
    rw [← outgoingFixed_incomingInv hσ hx, ← outgoingFixed_incomingInv hσ hy, he]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas
    (f' := incomingInvDeriv σ) (fun _ hy => (incomingInv_deriv hσ hy).hasFDerivWithinAt)
    hinj (fun x => F (outgoingFixed σ x) ‖x‖)
  rw [Measure.restrict_eq_self_of_ae_mem (incomingInv_full hσ)] at h
  refine h.trans (setLIntegral_congr_fun hmeas ?_)
  intro y hy
  dsimp only
  rw [incomingInv_det hσ hy, outgoingFixed_incomingInv hσ hy, incomingInv_norm hσ hy]
  rfl

/-- The remaining substitution from the negative cosine to the incoming
relative speed. The Jacobian of the inverse collision map cancels the
inverse square from this substitution. -/
theorem lintegral_postW_ratio {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) :
    ENNReal.ofReal (1 / 2) * (∫⁻ t in Ioo (-1 : ℝ) 0,
      ENNReal.ofReal (4 * a ^ 2 / (a * t) ^ 2) * F (-(a ^ 2) / (a * t))) =
        ENNReal.ofReal (2 / a) * ∫⁻ r in Ici a, F r := by
  let M (t : ℝ) := -a / t
  have hM {t : ℝ} (ht : t ≠ 0) : M (M t) = t := by
    unfold M
    field_simp
  have hI : M '' Ioo (-1 : ℝ) 0 = Ioi a := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      unfold M
      rw [mem_Ioi, lt_div_iff_of_neg ht.2]
      nlinarith only [ht.1, ha]
    · intro hr
      have hr' := ha.trans (mem_Ioi.mp hr)
      refine ⟨M r, ⟨?_, div_neg_of_neg_of_pos (neg_neg_of_pos ha) hr'⟩, hM hr'.ne'⟩
      unfold M
      rw [lt_div_iff₀ hr']
      linarith only [mem_Ioi.mp hr]
  have hi : InjOn M (Ioo (-1 : ℝ) 0) := by
    intro t ht u hu h
    rw [← hM ht.2.ne, ← hM hu.2.ne, h]
  have hd (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 0) :
      HasDerivWithinAt M (a / t ^ 2) (Ioo (-1 : ℝ) 0) t := by
    simpa only [M, div_eq_mul_inv, neg_mul_neg] using
      ((hasDerivAt_inv ht.2.ne).const_mul (-a)).hasDerivWithinAt (s := Ioo (-1 : ℝ) 0)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (f' := fun t => a / t ^ 2) measurableSet_Ioo hd hi F
  rw [hI, Measure.restrict_congr_set Ioi_ae_eq_Ici] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (2 / a)) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hn := ht.2.ne
  have hq : -(a ^ 2) / (a * t) = M t := by unfold M; field_simp
  rw [hq, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), abs_of_nonneg (by positivity)]
  have hprod : 1 / 2 * (4 * a ^ 2 / (a * t) ^ 2) = 2 / a * (a / t ^ 2) := by
    field_simp
    ring
  rw [hprod]

end BoltzmannBlowup
