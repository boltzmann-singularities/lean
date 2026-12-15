module

public import BoltzmannBlowup.Fluid.LerayFlight.Characteristic
public import BoltzmannBlowup.Fluid.LerayEntropy.Production
public import BoltzmannBlowup.Fluid.Renormalized.Source

/-!
# The square root regularised at vacuum

For the flight estimate of Remark 4 (`sec:conclude`), work with
$\sqrt{F + κ M}$ at a fixed κ > 0. This corresponds to a GSR
normalisation. The derivative along free trajectories involves
the collision source divided by this regularised square root.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Renormalized (normalized source)
local notation "flow" => Renormalized.flight

variable {κ ε t b W : ℝ} {F : Gas}

/-- The regularised square root in the normalised density variable. -/
def root (κ z : ℝ) := Real.sqrt (κ+z)

/-- Derivative on the closed positive ray. -/
def multiplier (κ z : ℝ) := 1 / (2 * Real.sqrt (κ+z))

/-- The regularised square root is continuous on the entire real line
with the convention of the real square root at negative arguments. -/
theorem root_continuous (κ : ℝ) : Continuous (root κ) := by unfold root; fun_prop

/-- Regularisation by a positive number at most one is allowed in the
renormalised kinetic equation. -/
theorem normalizer (hκ : 0 < κ) (hk : κ ≤ 1) :
    Renormalized.Normalizer (root κ) (multiplier κ) := by
  have ht (z : ℝ) (hz : z ∈ Ici 0) : 0 < κ + z := add_pos_of_pos_of_nonneg hκ hz
  refine ⟨fun z hz => ?_,?_,1 / (2 * Real.sqrt κ),by positivity,fun z hz => ?_⟩
  · exact (((hasDerivAt_id' z).const_add κ).sqrt (ht z hz).ne').hasDerivWithinAt
  · unfold multiplier
    exact continuousOn_const.div (by fun_prop)
      (fun z hz => (mul_pos zero_lt_two (Real.sqrt_pos.mpr (ht z hz))).ne')
  · have hz' : 0 ≤ z := hz
    rw [multiplier,abs_of_pos (by positivity),div_div]
    have hl : κ * (1+z) ≤ κ + z := by nlinarith only [mul_le_mul_of_nonneg_right hk hz']
    have hs := Real.sqrt_le_sqrt hl
    rw [Real.sqrt_mul hκ.le] at hs
    rw [mul_assoc]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hs zero_le_two)

/-- The regularised square root directly in the physical density variable. -/
def smoothed (κ : ℝ) (v : Vel) (a : ℝ) := Real.sqrt (κ*M v+a)

/-- Conversion to physical variables introduces one extra Maxwellian factor. -/
theorem normalized_root (κ : ℝ) (F : Gas) (t : ℝ) (z : Phase) :
    normalized (root κ) F t z = sqrtM z.2 * smoothed κ z.2 (F t z.1 z.2) := by
  have hv := M_pos z.2
  have he : κ*M z.2+F t z.1 z.2 = M z.2 * (κ + F t z.1 z.2 / M z.2) := by
    rw [mul_add,mul_div_cancel₀ _ hv.ne',mul_comm κ]
  rw [normalized,root,smoothed,he,Real.sqrt_mul hv.le,sqrtM,← mul_assoc,Real.mul_self_sqrt hv.le]

/-- Normalised source with the Maxwellian factor removed and the kinetic
time factor included. -/
def force (ε κ : ℝ) (F : Gas) (r : ℝ) (z : Phase) :=
  ((ε^2)⁻¹ * source (multiplier κ) F r z) / sqrtM z.2

/-- Explicit form of the regularised source. -/
theorem force_eq (ε κ : ℝ) (F : Gas) (r : ℝ) (z : Phase) :
    force ε κ F r z = Q (F r z.1) (F r z.1) z.2 /
      (ε^2 * (2 * smoothed κ z.2 (F r z.1 z.2))) := by
  have hv := M_pos z.2
  have he : κ*M z.2+F r z.1 z.2 = M z.2 * (κ + F r z.1 z.2 / M z.2) := by
    rw [mul_add,mul_div_cancel₀ _ hv.ne',mul_comm κ]
  rw [force,source,multiplier,smoothed,he,Real.sqrt_mul hv.le,sqrtM]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Integrated equation for the regularised square root on an arbitrary
characteristic segment. -/
theorem root_identity (h : Renormalized ε 0 W F) (hκ : 0 < κ) (hk : κ ≤ 1)
    (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W) (htb : t ≤ b) :
    ∀ᵐ z ∂volume.prod volume,
      smoothed κ z.2 (F b (flow ε (b-t) z).1 z.2) - smoothed κ z.2 (F t z.1 z.2) =
        ∫ r in Icc t b, force ε κ F r (flow ε (r-t) z) := by
  filter_upwards [characteristic h (normalizer hκ hk) (root_continuous κ).measurable ht hb htb]
    with z hz
  rw [normalized_root,normalized_root] at hz
  simp only [force,Renormalized.flight,integral_div]
  simp only [Renormalized.flight, ← mul_sub] at hz
  exact (eq_div_iff (sqrtM_pos z.2).ne').mpr ((mul_comm _ _).trans hz)

end BoltzmannBlowup.Fluid.LerayFlight
