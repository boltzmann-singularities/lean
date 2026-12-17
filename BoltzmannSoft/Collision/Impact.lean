module

public import BoltzmannSoft.Collision.ImpactKernel

/-!
# The collision operator in impact directions

For §1.3, the change of variable in `eq:be` (1.1) replaces the two
outgoing velocities by the ones obtained by transferring the relative
velocity component along ω. Theorems `impactGainTerm_integrable_iff` and
`impactGain_eq_gain` use the spherical change of measure with the exact
Jacobian 2|e · ω|, including for signed inputs. Together with
`impactGain_eq_rawGain` this also treats the original angular kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft

/-- First outgoing velocity in impact variables. -/
def impactV (v w : Vel) (ω : Dir) : Vel := v - ⟪v-w,ω.val⟫ • ω.val

/-- Second outgoing velocity in impact variables. -/
def impactW (v w : Vel) (ω : Dir) : Vel := w + ⟪v-w,ω.val⟫ • ω.val

/-- The gain integrand in impact variables, with normalised surface measure. -/
def impactGainTerm (k : Kernel) (g h : Vel → ℝ) (v : Vel) (z : CollisionSpace) : ℝ :=
  ‖v-z.1‖ ^ k.γ * impactAngularWeight k (v-z.1) z.2 *
    (g (impactV v z.1 z.2) * h (impactW v z.1 z.2))

/-- The gain operator in the variables of the comparison in §1.3. -/
def impactGain (k : Kernel) (f g : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ z, impactGainTerm k (f t x) (g t x) v z ∂collisionMeasure

/-- The two expressions for the outgoing pair agree. -/
theorem impact_velocities (v w : Vel) (ω : Dir) :
    postV v w (impactDirection (‖v-w‖⁻¹ • (v-w)) ω) = impactV v w ω ∧
    postW v w (impactDirection (‖v-w‖⁻¹ • (v-w)) ω) = impactW v w ω := by
  have hu : ‖v-w‖ • (‖v-w‖⁻¹ • (v-w)) = v-w := by
    by_cases h : v-w = 0
    · rw [h,smul_zero,smul_zero]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  have he : ‖v-w‖ • impactDirection (‖v-w‖⁻¹ • (v-w)) ω =
      (v-w) - (2 * ⟪v-w,ω.val⟫) • ω.val := by
    rw [impactDirection,smul_sub,hu,smul_smul,mul_left_comm,
      ← real_inner_smul_left,hu]
  unfold postV postW impactV impactW
  rw [he]
  constructor <;> module

/-- Extend the scattering gain integrand to arbitrary direction vectors
for the spherical change of variables. -/
private def directionGain (k : Kernel) (g h : Vel → ℝ) (v w σ : Vel) : ℝ :=
  ‖v-w‖ ^ k.γ * k.b ⟪‖v-w‖⁻¹ • (v-w),σ⟫ * (g (postV v w σ) * h (postW v w σ))

private theorem directionGain_measurable (k : Kernel) {g h : Vel → ℝ}
    (hg : Measurable g) (hh : Measurable h) (v w : Vel) :
    Measurable (directionGain k g h v w) := by
  have hb := k.b_measurable
  unfold directionGain postV postW
  fun_prop

private theorem impact_factor (k : Kernel) (g h : Vel → ℝ) (v w : Vel)
    (hu : v-w ≠ 0) (ω : Dir) :
    impactGainTerm k g h v (w,ω) = 2 * |⟪‖v-w‖⁻¹ • (v-w),ω.val⟫| *
      directionGain k g h v w (impactDirection (‖v-w‖⁻¹ • (v-w)) ω) := by
  obtain ⟨hv,hw⟩ := impact_velocities v w ω
  simp only [impactGainTerm,impactAngularWeight,directionGain,
    impactDirection_cosine (relative_direction_norm hu),hv,hw]
  ring

/-- Equality of the angular integrals of the two gain terms at a fixed
incoming pair. The vanishing relative speed factor handles the diagonal. -/
theorem impactGainTerm_integral (k : Kernel) {g h : Vel → ℝ}
    (hg : Measurable g) (hh : Measurable h) (v w : Vel) :
    (∫ ω, impactGainTerm k g h v (w,ω) ∂scattering) =
      ∫ σ, gainTerm k g h v (w,σ) ∂scattering := by
  by_cases hu : v-w = 0
  · simp only [impactGainTerm,gainTerm,collisionWeight,hu,norm_zero,
      Real.zero_rpow k.neg.ne,zero_mul]
  simp_rw [impact_factor k g h v w hu]
  exact integral_impact_direction (relative_direction_norm hu)
    (directionGain_measurable k hg hh v w)

private theorem impact_norm_integral (k : Kernel) {g h : Vel → ℝ}
    (hg : Measurable g) (hh : Measurable h) (v w : Vel) :
    (∫⁻ ω, ENNReal.ofReal ‖impactGainTerm k g h v (w,ω)‖ ∂scattering) =
      ∫⁻ σ, ENNReal.ofReal ‖gainTerm k g h v (w,σ)‖ ∂scattering := by
  by_cases hu : v-w = 0
  · simp only [impactGainTerm,gainTerm,collisionWeight,hu,norm_zero,
      Real.zero_rpow k.neg.ne,zero_mul]
  refine Eq.trans ?_ (lintegral_impact_direction (relative_direction_norm hu)
    (directionGain_measurable k hg hh v w).norm.ennreal_ofReal)
  refine lintegral_congr fun ω => ?_
  have hp : 0 ≤ 2 * |⟪‖v-w‖⁻¹ • (v-w),ω.val⟫| := by positivity
  rw [impact_factor k g h v w hu,norm_mul,Real.norm_of_nonneg hp,ENNReal.ofReal_mul hp]

/-- The impact and scattering gains are absolutely integrable for
exactly the same measurable input pairs. -/
theorem impactGainTerm_integrable_iff (k : Kernel) {g h : Vel → ℝ}
    (hg : Measurable g) (hh : Measurable h) (v : Vel) :
    Integrable (impactGainTerm k g h v) collisionMeasure ↔
      Integrable (gainTerm k g h v) collisionMeasure := by
  have hb := k.b_measurable
  have hm : Measurable (impactGainTerm k g h v) := by
    unfold impactGainTerm impactV impactW impactAngularWeight impactCosine
    fun_prop
  have hn : Measurable (gainTerm k g h v) := by
    unfold gainTerm collisionWeight angularWeight postV postW
    fun_prop
  have he : (∫⁻ z, ENNReal.ofReal ‖impactGainTerm k g h v z‖ ∂collisionMeasure) =
      (∫⁻ z, ENNReal.ofReal ‖gainTerm k g h v z‖ ∂collisionMeasure) := by
    rw [collisionMeasure,lintegral_prod _ hm.norm.ennreal_ofReal.aemeasurable,
      lintegral_prod _ hn.norm.ennreal_ofReal.aemeasurable]
    exact lintegral_congr (impact_norm_integral k hg hh v)
  simp only [Integrable,hm.aestronglyMeasurable,hn.aestronglyMeasurable,
    true_and,hasFiniteIntegral_iff_norm,he]

/-- The exact impact-direction formula for the bilinear gain in (1.1). -/
theorem impactGain_eq_gain (k : Kernel) (f g : Gas) (t : ℝ) (x v : Vel)
    (hf : Measurable (f t x)) (hg : Measurable (g t x)) :
    impactGain k f g t x v = gain k f g t x v := by
  unfold impactGain gain
  by_cases hi : Integrable (impactGainTerm k (f t x) (g t x) v) collisionMeasure
  · have hj := (impactGainTerm_integrable_iff k hf hg v).mp hi
    rw [collisionMeasure] at hi hj ⊢
    rw [integral_prod _ hi,integral_prod _ hj]
    exact integral_congr_ae (Eventually.of_forall (impactGainTerm_integral k hf hg v))
  · rw [integral_undef hi,integral_undef (mt (impactGainTerm_integrable_iff k hf hg v).mpr hi)]

/-- The original, possibly asymmetric, nonlinear gain has the same
impact-direction representation. -/
theorem impactGain_eq_rawGain (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel)
    (hf : Measurable (f t x)) :
    impactGain k f f t x v = rawGain k f f t x v :=
  (impactGain_eq_gain k f f t x v hf hf).trans (rawGain_eq_gain k f t x v).symm

end BoltzmannSoft
