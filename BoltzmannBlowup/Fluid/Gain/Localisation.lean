module

public import BoltzmannBlowup.Fluid.Gain.Carleman
public import BoltzmannBlowup.Fluid.Gain.Profiles

/-!
# The localised plane bound

Section 4, second estimate in the minimum in `eq:plane` (4.3).
We integrate the spatial localisation at a single scale on every
plane and then use an inverse-square convolution. The main
declarations are `affine_gain` and `ordered_localised`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace BoltzmannBlowup.Fluid.Gain

/-- The weight of the plane is bounded by the inverse normal displacement. -/
theorem planeKernel_le {a : ℝ} (ha : 0 < a) (b : Plane) :
    planeKernel a b ≤ a⁻¹ :=
  inv_anti₀ ha (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))

private theorem plane_dominated {v z : Vel} (hz : z ≠ v) (P : PlaneFrame (planeNormal v z))
    {f : Vel → ℝ} {B : ℝ} (hf : IntegralBound volume (fun b => f (v + P.embed b)) B)
    (g : Vel → ℝ) :
    (∫⁻ b : Plane, ENNReal.ofReal (planeKernel ‖z - v‖ b) *
      ENNReal.ofReal |f (v + P.embed b) * g z|) ≤
      ENNReal.ofReal (‖z - v‖⁻¹ * |g z| * B) := by
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  refine le_trans ?_ (hf.const_mul (show 0 ≤ ‖z - v‖⁻¹ * |g z| by positivity)).le
  refine lintegral_mono fun b => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z - v‖⁻¹ * |g z|),
    ← ENNReal.ofReal_mul (by unfold planeKernel; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_right_comm ‖z - v‖⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_right (planeKernel_le ha _) (by positivity)

/-- The affine spatial profile gives a gain of two inverse powers of its
slope against an arbitrary slower input of finite inverse-square convolution. -/
theorem affine_gain :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : Vel → ℝ), Measurable g → ∀ v x : Vel, ∀ r C : ℝ, r ≠ 0 →
      IntegralBound volume (fun z => ‖z - v‖ ^ (-(2 : ℝ)) * g z) C →
      Bound (fun u => bracket (x + r • u) ^ (-(7 : ℝ))) g v (D * |r|⁻¹ ^ 2 * C) := by
  obtain ⟨D, hD, hd⟩ := plane_localisation
  refine ⟨D / π, by positivity, fun g hg v x r C hr hc => ?_⟩
  let f := fun u => bracket (x + r • u) ^ (-(7 : ℝ))
  let F := fun u z => ENNReal.ofReal |f u * g z|
  have hm : Measurable (Function.uncurry F) := by unfold Function.uncurry F f bracket; fun_prop
  have h' := hc.const_mul (show 0 ≤ D / π * |r|⁻¹ ^ 2 by positivity)
  refine ⟨h'.nonneg, ?_⟩
  change (∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure) ≤ _
  rw [carleman_disintegration v hm]
  refine le_trans (lintegral_mono_ae ?_) h'.le
  filter_upwards [volume.ae_ne v] with z hz
  obtain ⟨P⟩ := frame_nonempty (planeNormal_unit hz)
  have hf : IntegralBound volume (fun b => f (v + P.embed b)) (|r|⁻¹ ^ 2 * D) := by
    simp only [f, smul_add, ← add_assoc]
    exact hd P (x + r • v) r hr
  rw [carleman_fiber hz P hm]
  refine le_trans (mul_le_mul_right (plane_dominated hz P hf g) _) ?_
  rw [← ENNReal.ofReal_mul (by positivity), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ D / π * |r|⁻¹ ^ 2), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖z - v‖ ^ (-(2 : ℝ))),
    Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private theorem loose_at_fixed_scale {m : ℝ} (hm : 0 ≤ m)
    (ε T t : ℝ) (x v u : Vel) (hu : bracket v ≤ 2 * bracket u) :
    loose ε T m t x u ≤ 2 ^ m * bracket v ^ (-m) *
      bracket (((bracket v / 2) ^ transportB) • x +
        ((bracket v / 2) ^ transportB * ((T - t) / ε)) • u) ^ (-(7 : ℝ)) := by
  have hv := bracket_pos v
  have hs := Real.rpow_le_rpow (by positivity : 0 ≤ bracket v / 2)
    (show bracket v / 2 ≤ bracket u by linarith) transportB_pos.le
  rw [mul_smul, ← smul_add]
  exact mul_le_mul (decay_compare hv (bracket_pos u) zero_lt_two hm hu)
    (Real.rpow_le_rpow_of_nonpos (bracket_pos _) (bracket_smul_mono (by positivity) hs _) (by norm_num))
    (Real.rpow_nonneg (bracket_pos _).le _) (by positivity)

/-- The affine estimate at the largest localisation width compatible with
the ordering. This is the second plane estimate, before evaluating the
outer convolution. -/
theorem ordered_localised :
    ∃ D : ℝ, 0 < D ∧ ∀ (ε T t m : ℝ), 0 < ε → t ≠ T → 0 ≤ m →
      ∀ g : Vel → ℝ, Measurable g → ∀ x v : Vel, ∀ C : ℝ,
      IntegralBound volume (fun z => ‖z - v‖ ^ (-(2 : ℝ)) * g z) C →
      OrderedBound (loose ε T m t x) g v (2 ^ m * bracket v ^ (-m) *
        (D * |(bracket v / 2) ^ transportB * ((T - t) / ε)|⁻¹ ^ 2 * C)) := by
  obtain ⟨D, hD, hd⟩ := affine_gain
  refine ⟨D, hD, fun ε T t m hε hne hm g hg x v C hc => ?_⟩
  have hv := bracket_pos v
  let s := (bracket v / 2) ^ transportB
  have hs : 0 < s := by unfold s; positivity
  have hr : s * ((T - t) / ε) ≠ 0 :=
    mul_ne_zero hs.ne' (div_ne_zero (sub_ne_zero.mpr hne.symm) hε.ne')
  have h := hd g hg v (s • x) (s * ((T - t) / ε)) C hr hc
  have hi := IntegralBound.const_mul h (show 0 ≤ 2 ^ m * bracket v ^ (-m) by positivity)
  refine hi.mono_ae (ae_of_all _ fun p => ?_)
  unfold orderedTerm
  split
  · rename_i ho
    have ht := loose_at_fixed_scale hm ε T t x v _ (ordered_geometry v p ho).1
    rw [QplusTerm, QplusTerm, ← mul_assoc, abs_mul, abs_mul,
      abs_of_pos (loose_pos _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_right (ht.trans (le_abs_self _)) (abs_nonneg _)
  · rw [abs_zero]
    exact abs_nonneg _

end BoltzmannBlowup.Fluid.Gain
