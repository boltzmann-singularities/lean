module

public import Landau.Construction.Profile
public import Landau.Diffusion.Change
public import Landau.Singularity.RadialMeasure

/-!
# Diffusion trace at the origin

The profile estimate (1.3) (`eq:profile`) is used in §4.3 to replace
the actual solution by the incoming profile. We first prove an explicit
uniform error bound, then the limit for the matrix in (1.1) and finally
the limit for the moving equation (2.1). No radial symmetry of the error
is assumed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Real

namespace Landau.Singularity

/-- An error bounded by a numerical constant disappears upon division
by a quantity tending to positive infinity. -/
theorem tendsto_div_of_abs_le {α : Type*} {l : Filter α} {F G : α → ℝ} {C : ℝ}
    (hb : ∀ᶠ x in l, |F x| ≤ C) (hg : Tendsto G l atTop) :
    Tendsto (fun x => F x / G x) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg.const_div_atTop C)
    (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hb, hg.eventually_gt_atTop 0] with x hx hp
  rw [Function.comp_apply, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right hx hp.le

/-- The normalising factor in the first part of (1.5). -/
def traceScale (t : ℝ) : ℝ := log (M (1 - t)) ^ (1 / 4 : ℝ)

/-- Divergence of the logarithmic scale as physical time tends to one. -/
theorem tendsto_traceScale : Tendsto traceScale (𝓝[<] 1) atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_log_atTop.comp tendsto_M_one)

/-- Eventually physical time lies in the pre-focusing interval. -/
theorem eventually_preFocus : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 :=
  mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ico_self

variable {ε C : ℝ} {f : Gas}

/-- Remainder estimate in the physical integrand. -/
theorem trace_integrand_error (hε : 0 < ε) (hC : 0 ≤ C) (hf : ProfileBound ε C f)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (v : Vel) :
    |‖v‖⁻¹ * f t 0 v - ε * (‖v‖⁻¹ * incoming (1 - t) ‖v‖)| ≤
      C * ε ^ 2 * traceErrorWeight v := by
  have h := hf t ht 0 v
  have hp := free_pos hε t 0 v
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  have he : free ε t 0 v = ε * incoming (1 - t) ‖v‖ := by
    rw [free, zero_add, incoming_eq_P (sub_nonneg.mpr ht.2.le)]
  rw [mul_left_comm ε, ← mul_sub, ← he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖v‖⁻¹)).trans ?_
  rw [he]
  exact (show _ = C * ε ^ 2 *
      (‖v‖⁻¹ * incoming (1 - t) ‖v‖ * bracket v ^ (-(1 / 2 : ℝ))) by ring).trans_le
    (mul_le_mul_of_nonneg_left (weighted_incoming_le_error _ _) (by positivity))

/-- The factor 16π in the remainder comes from the scalar error mass and
the trace of the transverse projector. -/
theorem trace_error (hε : 0 < ε) (hC : 0 ≤ C) (hf : ProfileBound ε C f)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hi : FiniteCollision (f t 0) 0) :
    |(collisionMatrix (f t 0) 0).trace - ε * (8 * π * radialTrace (1 - t))| ≤
      16 * π * C * ε ^ 2 := by
  have h₁ : Integrable (fun v : Vel => ‖v‖⁻¹ * f t 0 v) := by
    simpa only [zero_sub, norm_neg] using hi.potential
  have h₂ := (integrable_incoming (sub_pos.mpr ht.2)).const_mul ε
  have h₃ := integrable_traceErrorWeight.const_mul (C * ε ^ 2)
  have hb := abs_integral_le_integral_abs.trans
    (integral_mono (h₁.sub h₂).abs h₃ (fun v => trace_integrand_error hε hC hf ht v))
  simp only [Pi.sub_apply, integral_sub h₁ h₂, integral_const_mul, integral_traceErrorWeight,
    integral_radial_coulomb (incoming (1 - t))] at hb
  rw [trace_collisionMatrix hi]
  simp only [zero_sub, norm_neg]
  rw [show ε * (8 * π * radialTrace (1 - t)) =
    2 * (ε * (4 * π * radialTrace (1 - t))) by ring, ← mul_sub, abs_mul, abs_of_pos
      (by norm_num : (0 : ℝ) < 2)]
  unfold radialTrace
  linarith

/-- Sharp trace of the physical diffusion matrix, including the amplitude. -/
theorem tendsto_collision_trace (hε : 0 < ε) (hC : 0 ≤ C) (hf : ProfileBound ε C f)
    (hi : ∀ t ∈ Ico (0 : ℝ) 1, FiniteCollision (f t 0) 0) :
    Tendsto (fun t => (collisionMatrix (f t 0) 0).trace / traceScale t) (𝓝[<] 1)
      (𝓝 (32 * π * ε)) := by
  have he := tendsto_div_of_abs_le (C := 16 * π * C * ε ^ 2)
    (F := fun t => (collisionMatrix (f t 0) 0).trace - ε * (8 * π * radialTrace (1 - t)))
    (eventually_preFocus.mono fun _ ht => trace_error hε hC hf ht (hi _ ht)) tendsto_traceScale
  have hm := (tendsto_trace_leading.comp tendsto_remaining_time).const_mul ε
  rw [mul_comm (32 * π) ε, ← zero_add (ε * (32 * π))]
  exact (he.add hm).congr (fun t => by
    simp only [traceScale, Function.comp_apply, sub_div, mul_div_assoc, sub_add_cancel])

/-- The physical solution associated to a controlled field has a finite
collision integral at the centre. -/
theorem finiteCollision_origin {g : ℝ → Phase → ℝ} {c : ℕ → ℝ} (hg : Controlled ε c g)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : FiniteCollision (physical ε g t 0) 0 :=
  physical_finiteCollision (hg.potential t ht _) (hg.smooth t ht).continuous.measurable

/-- Trace limit in §4.3 in the moving variables of (2.1). -/
theorem tendsto_diffusion_trace {g : ℝ → Phase → ℝ} {c : ℕ → ℝ} (hg : Controlled ε c g) :
    Tendsto (fun t => (diffusion (1 - t) (g t) 0).trace / traceScale t)
      (𝓝[<] 1) (𝓝 (32 * π)) := by
  have he := tendsto_collision_trace hg.pos (mul_nonneg (by norm_num) (hg.const_pos 0).le)
    hg.profile (fun _ ht => finiteCollision_origin hg ht)
  have ht := he.div_const ε
  rw [mul_div_cancel_right₀ _ hg.pos.ne'] at ht
  refine ht.congr fun t => ?_
  rw [physical_collisionMatrix, smul_zero, add_zero, Matrix.trace_smul, smul_eq_mul,
    div_right_comm, mul_div_cancel_left₀ _ hg.pos.ne']
  rfl

end Landau.Singularity
