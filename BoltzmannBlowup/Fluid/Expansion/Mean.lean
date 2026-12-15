module

public import BoltzmannBlowup.Fluid.Expansion.Angular

/-!
# Linear combinations of moments

Both velocity and angular averages in §2 (`sec:regular`) are used on
explicit finite combinations of polynomials. The predicate `Mean` records
the integral and absolute integrability at the same time. Its two
specialisations are `Angular` and `Gaussian`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

/-- An absolutely convergent weighted average with specified value. -/
structure Mean {α : Type*} [MeasurableSpace α] (μ : Measure α) (weight f : α → ℝ)
    (value : ℝ) : Prop where
  /-- The integral converges absolutely. -/
  integrable : Integrable (fun x => f x * weight x) μ
  /-- Its exact value. -/
  integral : (∫ x, f x * weight x ∂μ) = value

namespace Mean

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {W f g : α → ℝ} {r s : ℝ}

/-- Replace the integrand and the mean by equal expressions. -/
theorem congr (hf : Mean μ W f r) (h : ∀ x, f x = g x) (e : r = s) : Mean μ W g s :=
  (funext h : f = g) ▸ (e ▸ hf)

/-- Linearity of weighted averages. -/
theorem add (hf : Mean μ W f r) (hg : Mean μ W g s) :
    Mean μ W (fun x => f x + g x) (r + s) where
  integrable := by
    simp_rw [add_mul]
    exact hf.integrable.add hg.integrable
  integral := by
    simp_rw [add_mul]
    rw [integral_add hf.integrable hg.integrable, hf.integral, hg.integral]

/-- Linearity under subtraction. -/
theorem sub (hf : Mean μ W f r) (hg : Mean μ W g s) :
    Mean μ W (fun x => f x - g x) (r - s) where
  integrable := by
    simp_rw [sub_mul]
    exact hf.integrable.sub hg.integrable
  integral := by
    simp_rw [sub_mul]
    rw [integral_sub hf.integrable hg.integrable, hf.integral, hg.integral]

/-- Move a fixed factor through the integral. -/
theorem scale (hf : Mean μ W f r) (a : ℝ) : Mean μ W (fun x => a * f x) (a * r) where
  integrable := by
    simp_rw [mul_assoc]
    exact hf.integrable.const_mul a
  integral := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, hf.integral]

/-- Weighted average of a finite sum. -/
theorem sum {ι : Type*} (I : Finset ι) {F : ι → α → ℝ} {R : ι → ℝ}
    (h : ∀ i ∈ I, Mean μ W (F i) (R i)) :
    Mean μ W (fun x => ∑ i ∈ I, F i x) (∑ i ∈ I, R i) where
  integrable := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun i hi => (h i hi).integrable
  integral := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i hi => (h i hi).integrable)]
    exact Finset.sum_congr rfl fun i hi => (h i hi).integral

end Mean

/-- Normalised average on the scattering sphere. -/
abbrev Angular (f : Direction → ℝ) (r : ℝ) := Mean scattering (fun _ => 1) f r

/-- Centred Gaussian average on velocity space. -/
abbrev Gaussian (f : Vel → ℝ) (r : ℝ) := Mean volume M f r

/-- Mean of an angularly constant quantity. -/
theorem angular_const (a : ℝ) : Angular (fun _ => a) a where
  integrable := integrable_const _
  integral := by simp

/-- Covariance of two directional components. -/
theorem angular_pair (a b : Vel) :
    Angular (fun σ => ⟪σ.val, a⟫ * ⟪σ.val, b⟫) (⟪a, b⟫ / 3) where
  integrable := by
    simp only [mul_one]
    exact integrable_angle ((continuous_subtype_val.inner continuous_const).mul
      (continuous_subtype_val.inner continuous_const))
  integral := by simp only [mul_one, angular_covariance]

/-- Ordinary integral under the uniform angular measure. -/
theorem angular_integral {f : Direction → ℝ} {r : ℝ} (h : Angular f r) :
    (∫ σ, f σ ∂scattering) = r := by simpa only [mul_one] using h.integral

/-- Mean of a velocity-independent quantity. -/
theorem gaussian_const (a : ℝ) : Gaussian (fun _ => a) a where
  integrable := integrable_M.const_mul _
  integral := by rw [integral_const_mul, integral_M, mul_one]

/-- Gaussian average of an odd function of temperate growth. -/
theorem gaussian_odd {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f)
    (ho : ∀ v, f (-v) = -f v) : Gaussian f 0 :=
  ⟨integrable_mul_M hf, integral_odd_mul_M ho⟩

/-- First Gaussian moment. -/
theorem gaussian_linear (a : Vel) : Gaussian (fun w => ⟪w, a⟫) 0 :=
  gaussian_odd (temperate_inner_right a) fun _ => inner_neg_left _ _

/-- Second Gaussian moment. -/
theorem gaussian_pair (a b : Vel) :
    Gaussian (fun w => ⟪w, a⟫ * ⟪w, b⟫) ⟪a, b⟫ :=
  ⟨integrable_mul_M ((temperate_inner_right a).mul (temperate_inner_right b)),
    integral_inner_mul_inner_mul_M a b⟩

/-- Third Gaussian moment. -/
theorem gaussian_triple (a b c : Vel) :
    Gaussian (fun w => ⟪w, a⟫ * ⟪w, b⟫ * ⟪w, c⟫) 0 := by
  refine gaussian_odd (((temperate_inner_right a).mul (temperate_inner_right b)).mul
    (temperate_inner_right c)) ?_
  intro v
  simp only [inner_neg_left]
  ring

/-- Mean squared speed. -/
theorem gaussian_energy : Gaussian (fun w => ‖w‖ ^ 2) 3 :=
  ⟨integrable_norm_pow_mul_M 2, integral_norm_sq_mul_M⟩

/-- Momentum weighted by the energy has zero average. -/
theorem gaussian_energy_linear (a : Vel) :
    Gaussian (fun w => ‖w‖ ^ 2 * ⟪w, a⟫) 0 := by
  refine gaussian_odd ((Function.hasTemperateGrowth_norm_sq Vel).mul
    (temperate_inner_right a)) ?_
  intro v
  simp only [norm_neg, inner_neg_left, mul_neg]

end BoltzmannBlowup.Fluid.Expansion
