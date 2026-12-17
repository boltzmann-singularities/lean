module

public import Landau.Threshold.Optimize
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Energy and homogeneous Sobolev control on spatial sections

The hypotheses in `rem:threshold` are joint integrability conditions on
phase space and on the space of spatial frequencies and velocities. Fubini
supplies the hypotheses for the Fourier estimate on almost every section.
We also verify measurability of the essential supremum and do not select
a spatial representative in the conclusion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal
namespace Landau.Threshold

/-- The real section at fixed velocity, viewed as a complex-valued function. -/
def spatial (F : Phase → ℝ) (v x : Vel) : ℂ := F (x, v)

/-- Unnormalised kinetic energy density. -/
def energyDensity (F : Phase → ℝ) (q : Phase) : ℝ := ‖q.2‖ ^ 2 * F q

/-- Density of the squared mixed homogeneous Sobolev seminorm. The first
coordinate is the Fourier frequency and the second is the physical velocity. -/
def sobolevDensity (σ : ℝ) (F : Phase → ℝ) (p : Phase) : ℝ :=
  homSquare σ (spatial F p.2) p.1

/-- The spatial essential supremum, retaining a possible infinite value. -/
def sectionSup (F : Phase → ℝ) (v : Vel) : ℝ≥0∞ :=
  essSup (fun x => ‖F (x, v)‖ₑ) volume

/-- Velocity density of the absolute kinetic energy. -/
def energySection (F : Phase → ℝ) (v : Vel) : ℝ := ‖v‖ ^ 2 * mass (spatial F v)

/-- Velocity density of the square root of the spatial Sobolev integral. -/
def seminormSection (σ : ℝ) (F : Phase → ℝ) (v : Vel) : ℝ := homogeneous σ (spatial F v)

/-- The absolute kinetic energy. For nonnegative data the absolute value
can be omitted. -/
def energy (F : Phase → ℝ) : ℝ := ∫ q, ‖energyDensity F q‖

/-- The mixed homogeneous Sobolev seminorm. -/
def seminorm (σ : ℝ) (F : Phase → ℝ) : ℝ := √(∫ p, sobolevDensity σ F p)

variable {σ : ℝ} {F : Phase → ℝ}

/-- Complexification leaves the essential supremum unchanged. -/
theorem sectionSup_eq (F : Phase → ℝ) (v : Vel) :
    sectionSup F v = essSup (fun x => ‖spatial F v x‖ₑ) volume := by
  simp only [sectionSup, spatial, ← ofReal_norm, Complex.norm_real]

/-- Measurability of a parametrised essential supremum, by measuring the
sections of its strict superlevel sets. -/
theorem measurable_sectionSup (hf : Measurable F) : Measurable (sectionSup F) := by
  apply measurable_of_Iic
  intro c
  let s := {q : Phase | c < ‖F q‖ₑ}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf.eNorm
  have he : sectionSup F ⁻¹' Iic c = {v | volume ((fun x => (x, v)) ⁻¹' s) = 0} := by
    ext v
    change sectionSup F v ≤ c ↔ volume {x | c < ‖F (x, v)‖ₑ} = 0
    have hiff : (∀ᵐ x, ‖F (x, v)‖ₑ ≤ c) ↔ volume {x | c < ‖F (x, v)‖ₑ} = 0 := by
      simp only [ae_iff, not_le]
    rw [← hiff]
    exact ⟨fun h => (ENNReal.ae_le_essSup _).mono fun _ hx => hx.trans h,
      fun h => essSup_le_of_ae_le _ h⟩
  rw [he]
  exact measurableSet_eq_fun (measurable_measure_prodMk_right hs) measurable_const

/-- The same measurability result for an arbitrary representative. -/
theorem aemeasurable_sectionSup (hf : AEMeasurable F) : AEMeasurable (sectionSup F) := by
  refine (measurable_sectionSup hf.measurable_mk).aemeasurable.congr ?_
  have he : ∀ᵐ q : Phase, F q.swap = hf.mk F q.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf.ae_eq_mk
  filter_upwards [Measure.ae_ae_of_ae_prod he] with v hv
  refine essSup_congr_ae ?_
  filter_upwards [hv] with x hx
  exact congrArg (fun z : ℝ => ‖z‖ₑ) hx.symm

/-- Dividing by the velocity square recovers joint measurability almost everywhere. -/
theorem aemeasurable_of_energy (he : Integrable (energyDensity F)) : AEMeasurable F := by
  have hv : ∀ᵐ v : Vel, v ≠ 0 := by simp [ae_iff]
  have hq : ∀ᵐ q : Phase, q.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae hv
  have hm : Measurable (fun q : Phase => ‖q.2‖ ^ 2) := by fun_prop
  refine (he.aemeasurable.div hm.aemeasurable).congr ?_
  filter_upwards [hq] with q hq
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq))

/-- Almost all spatial sections are L¹ from the finite energy assumption alone. -/
theorem integrable_spatial_ae (he : Integrable (energyDensity F)) :
    ∀ᵐ v, Integrable (spatial F v) := by
  have hv : ∀ᵐ v : Vel, v ≠ 0 := by simp [ae_iff]
  filter_upwards [hv, he.prod_left_ae] with v hv hi
  have hx : Integrable (fun x => F (x, v)) := by
    refine (hi.div_const (‖v‖ ^ 2)).congr (ae_of_all _ fun x => ?_)
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  exact hx.ofReal

/-- The energy of the full function is the integral of the section energies. -/
theorem energy_sections (he : Integrable (energyDensity F)) :
    Integrable (energySection F) ∧ (∫ v, energySection F v) = energy F := by
  have h : energySection F = fun v => ∫ x, ‖energyDensity F (x, v)‖ := by
    funext v
    simp only [energySection, mass, spatial, energyDensity, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), integral_const_mul]
  rw [h]
  exact ⟨he.integral_norm_prod_right, (integral_prod_symm _ he.norm).symm⟩

/-- Section norms have the required L² control by Fubini. -/
theorem seminorm_sections (hs : Integrable (sobolevDensity σ F)) :
    MemLp (seminormSection σ F) 2 volume ∧
      √(∫ v, seminormSection σ F v ^ 2) = seminorm σ F := by
  have hi := hs.integral_prod_right
  have hm : AEStronglyMeasurable (seminormSection σ F) volume :=
    hi.aemeasurable.sqrt.aestronglyMeasurable
  have h : (fun v => seminormSection σ F v ^ 2) = fun v => ∫ ξ, sobolevDensity σ F (ξ, v) :=
    funext (fun v => homogeneous_sq σ (spatial F v))
  rw [memLp_two_iff_integrable_sq hm, h, ← integral_prod_symm _ hs]
  exact ⟨hi, rfl⟩

/-- No absolute value is needed in the energy for nonnegative data. -/
theorem energy_eq (hf : 0 ≤ᵐ[volume] F) :
    energy F = ∫ q : Phase, ‖q.2‖ ^ 2 * F q := by
  refine integral_congr_ae ?_
  filter_upwards [hf] with q hq
  exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hq)

end Landau.Threshold
