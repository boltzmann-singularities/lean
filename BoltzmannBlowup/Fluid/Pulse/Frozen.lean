module

public import BoltzmannBlowup.Fluid.Pulse.TransverseMass

/-!
# The frozen axial factor in the spatial difference

Freezing the longitudinal factor at the spatial origin makes each
one-sided density difference in `eq:diff` nonnegative. It makes one
of the differences strictly positive on a fixed set of velocities
during the detection window.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {T t : ℝ} {n : ℕ} {x : Vel}

/-- The positive kernel after freezing the longitudinal factor at zero. -/
def frozen (n : ℕ) (L : ℝ) (y w : Vel) : ℝ :=
  longitudinal n (L • w) * lateral n w y

/-- The frozen kernel agrees with the true cutoff at the origin. -/
theorem frozen_zero (n : ℕ) (L : ℝ) (w : Vel) : frozen n L 0 w = mask n L 0 w := by
  rw [frozen,mask_eq,zero_add]

/-- Smoothness and uniform velocity support after freezing. -/
theorem frozen_sample (n : ℕ) (L : ℝ) : Sample (frozen n L) := by
  have hs := (longitudinal_smooth n).comp
    (show ContDiff ℝ ∞ (fun p : Phase => L • p.2) by fun_prop)
  have hl := (lateral_smooth n).comp
    (show ContDiff ℝ ∞ (fun p : Phase => (p.2,p.1)) by fun_prop)
  refine ⟨hs.mul hl,fun y w h => ?_⟩
  exact (lateral_support (n := n) (w := w) (y := y) (right_ne_zero_of_mul h)).2.1

/-- A one-sided difference of the frozen kernel at zero has the right sign. -/
theorem frozen_le (n : ℕ) (L : ℝ) (y w : Vel) : frozen n L y w ≤ frozen n L 0 w := by
  rw [frozen,frozen,lateral_zero]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (annulus_mem w).1 radial.le_one) axial.nonneg

/-- The main term in the one-sided density difference. -/
def mainDrop (T d : ℝ) (x : Vel) (t : ℝ) (n : ℕ) :=
  sc n (-d) * (average (frozen n (displacement T t n)) 0 -
    average (frozen n (displacement T t n)) (sc n 1 • x))

/-- Every frozen contribution is nonnegative for every position and time. -/
theorem mainDrop_nonneg (T d : ℝ) (x : Vel) (t : ℝ) (n : ℕ) :
    0 ≤ mainDrop T d x t n := by
  let L := displacement T t n
  have hf := frozen_sample n L
  exact mul_nonneg (sc_nonneg _ _) (sub_nonneg.mpr
    (integral_mono (hf.integrable _) (hf.integrable _) (frozen_le n L _)))

/-- A fixed amount of mass is lost for a separated displacement. -/
theorem mainDrop_lower : ∃ c : ℝ, 0 < c ∧ ∀ {T t : ℝ} {n : ℕ} {x : Vel}, Separated n x →
    t < T → T-t ≤ focusWindow n → ∀ d, c * sc n (-d) ≤ mainDrop T d x t n := by
  obtain ⟨c,hc,h⟩ := transverse_mass
  refine ⟨c,hc,fun {T t n x} hx ht ht' d => ?_⟩
  let L := displacement T t n
  have hL : 0 ≤ L ∧ L ≤ sc n β := short_displacement ht.le ht'
  let y := sc n 1 • x
  have hf := frozen_sample n L
  have hi : Integrable (fun w => frozen n L 0 w - frozen n L y w) :=
    (hf.integrable 0).sub (hf.integrable y)
  have h₁ (w : Vel) (hw : w ∈ transverseSet) : 1 ≤ frozen n L 0 w - frozen n L y w := by
    rw [frozen_zero,mask_zero hL.1 hL.2 hw,frozen,show lateral n w y = 0 from hx.lateral_zero hw,
      mul_zero,sub_zero]
  have hb := h hi (fun w => sub_nonneg.mpr (frozen_le n L y w)) h₁
  rw [integral_sub (hf.integrable 0) (hf.integrable y),mul_one] at hb
  rw [mainDrop,mul_comm c]
  exact mul_le_mul_of_nonneg_left hb (sc_nonneg _ _)

end BoltzmannBlowup.Fluid.Pulse
