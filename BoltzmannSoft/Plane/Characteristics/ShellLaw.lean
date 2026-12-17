module

public import BoltzmannSoft.Plane.Characteristics.ShellShift
public import BoltzmannSoft.Plane.Characteristics.Displacement

/-!
# The joint law on a planar annulus

For §2.1, `eq:shell` (2.2), `shellAverage` uses the joint law of the
uniform relative velocity in the shell and the collision direction
with its angular density. Theorems `shellAverage_one` and
`shellAverage_single` verify the normalisation and the marginal law.
This is the two-dimensional case in Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace BoltzmannSoft.Plane.LineEstimate

/-- Indicator of the radial interval of a shell. -/
def shellIndicator (R : ℝ) : ℝ → ℝ := (Ico R (2 * R)).indicator (fun _ => 1)

/-- The shell indicator is measurable, including on the two boundary spheres. -/
theorem shellIndicator_measurable (R : ℝ) : Measurable (shellIndicator R) :=
  measurable_const.indicator measurableSet_Ico

/-- The radial indicator is nonnegative. -/
theorem shellIndicator_nonneg (R r : ℝ) : 0 ≤ shellIndicator R r :=
  indicator_nonneg (fun _ _ => zero_le_one) _

/-- Multiplication by the radial indicator restricts the integral to the shell. -/
theorem shellIndicator_mul (R : ℝ) (F : Vel → ℝ) :
    (fun u : Vel => shellIndicator R ‖u‖ * F u) = (shell R).indicator F := by
  funext u
  by_cases h : u ∈ shell R
  · rw [shellIndicator, indicator_of_mem h, indicator_of_mem (show ‖u‖ ∈ Ico R (2 * R) from h),
      one_mul]
  · rw [shellIndicator, indicator_of_notMem h,
      indicator_of_notMem (show ‖u‖ ∉ Ico R (2 * R) from h), zero_mul]

/-- Unnormalised integrand for the joint law of z = (w, σ). -/
def shellTerm (k : Kernel) (v : Vel) (R : ℝ) (F : CollisionSpace → ℝ)
    (z : CollisionSpace) : ℝ :=
  angularWeight k (v - z.1) z.2 * (shellIndicator R ‖v - z.1‖ * F z)

/-- Measurability of the angular and radial weighting operation. -/
theorem shellTerm_measurable (k : Kernel) (v : Vel) (R : ℝ) {F : CollisionSpace → ℝ}
    (hF : Measurable F) : Measurable (shellTerm k v R F) := by
  have h := (measurable_angularWeight k).comp
    (show Measurable (fun z : CollisionSpace => (v - z.1, z.2)) by fun_prop)
  have h' := (shellIndicator_measurable R).comp
    (show Measurable (fun z : CollisionSpace => ‖v - z.1‖) by fun_prop)
  exact h.mul (h'.mul hF)

/-- The probability average E_R of the manuscript. -/
def shellAverage (k : Kernel) (v : Vel) (R : ℝ) (F : CollisionSpace → ℝ) : ℝ :=
  (∫ z, shellTerm k v R F z ∂collisionMeasure) / volume.real (shell R)

/-- When the observable is independent of σ, only the uniform average
of the relative velocity u = v − w remains. -/
theorem shellAverage_single (k : Kernel) (v : Vel) (R : ℝ) {f : Vel → ℝ}
    (hf : Measurable f) (hi : IntegrableOn f (shell R)) :
    Integrable (shellTerm k v R (fun z => f (v - z.1))) collisionMeasure ∧
    shellAverage k v R (fun z => f (v - z.1)) = shellMean R f := by
  let g := fun u : Vel => shellIndicator R ‖u‖ * f u
  let G := shellTerm k v R (fun z => f (v - z.1))
  have hg : Integrable g := by
    unfold g
    rw [shellIndicator_mul]
    exact hi.integrable_indicator (shell_measurable R)
  have hGm : Measurable G := shellTerm_measurable k v R (hf.comp (measurable_const.sub measurable_fst))
  have hσ (w : Vel) : Integrable (fun σ => G (w,σ)) scattering :=
    (angularWeight_integrable k (v - w)).mul_const (g (v - w))
  have hn : (fun w : Vel => ∫ σ, ‖G (w,σ)‖ ∂scattering) =ᵐ[volume]
      (fun w : Vel => ‖g (v - w)‖) := by
    filter_upwards [volume.ae_ne v] with w hw
    simp only [G, shellTerm, norm_mul, Real.norm_of_nonneg (angularWeight_nonneg k _ _)]
    rw [integral_mul_const, integral_angularWeight k (sub_ne_zero.mpr hw.symm), one_mul]
    exact (norm_mul _ _).symm
  have hG : Integrable G ((volume : Measure Vel).prod scattering) :=
    (integrable_prod_iff hGm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hσ, (hg.comp_sub_left v).norm.congr hn.symm⟩
  refine ⟨hG, ?_⟩
  unfold shellAverage shellMean
  congr 1
  change (∫ z, G z ∂(volume : Measure Vel).prod scattering) = _
  rw [integral_prod G hG]
  calc
    _ = ∫ w, g (v - w) := by
      refine integral_congr_ae ?_
      filter_upwards [volume.ae_ne v] with w hw
      simp only [G, shellTerm, integral_mul_const, integral_angularWeight k (sub_ne_zero.mpr hw.symm),
        one_mul]
      rfl
    _ = ∫ u, g u := integral_sub_left_eq_self g volume v
    _ = _ := by
      unfold g
      rw [shellIndicator_mul, integral_indicator (shell_measurable R)]

/-- The joint shell law has total mass one. -/
theorem shellAverage_one (k : Kernel) (v : Vel) {R : ℝ} (hR : 0 < R) :
    Integrable (shellTerm k v R (fun _ => 1)) collisionMeasure ∧
    shellAverage k v R (fun _ => 1) = 1 := by
  obtain ⟨hi, h⟩ := shellAverage_single k v R (f := fun _ => 1)
    measurable_const (integrableOn_const (shell_finite R))
  refine ⟨hi, h.trans ?_⟩
  rw [shellMean, setIntegral_const, smul_eq_mul, mul_one, div_self (shell_volume_pos hR).ne']

/-- Under the joint shell law, each displacement contributes at most
a constant times the incoming profile. -/
theorem shell_displacement (k : Kernel) (v : Vel) {R a : ℝ} (hR : 0 < R) (ha : |a| ≤ 1) :
    Integrable (shellTerm k v R (fun z => profile k (v - displacement a (v - z.1) z.2)))
      collisionMeasure ∧
    (∫ z, shellTerm k v R (fun y => profile k (v - displacement a (v - y.1) y.2)) z
      ∂collisionMeasure) ≤ shellShiftCost (degree k) * profile k v * volume.real (shell R) := by
  have hV := shell_volume_pos hR
  have hs := shellShiftCost_pos k
  have hp := profile_pos k v
  refine weighted_displacement_integral k v ha (shellIndicator_measurable R)
    (fun r _ => shellIndicator_nonneg R r) (by positivity) ?_
  intro c hc _
  obtain ⟨hi,h⟩ := shell_shift_integral k v hR hc
  rw [shellIndicator_mul R (fun u => profile k (v - c • u)), integrable_indicator_iff
    (shell_measurable R), integral_indicator (shell_measurable R)]
  have hB : scalarProfile k (bracket v + c * R) ≤ profile k v :=
    scalarProfile_antitone k (bracket_pos v) (le_add_of_nonneg_right (mul_nonneg hc hR.le))
  exact ⟨hi, h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hs.le) hV.le)⟩

end BoltzmannSoft.Plane.LineEstimate
