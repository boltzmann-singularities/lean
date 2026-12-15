module

public import BoltzmannBlowup.Fluid.ExactData.Extension
public import BoltzmannBlowup.Collision.Geometry

/-!
# Smooth and positive preparation of the physical gas

In the exact Maxwellian preparation of §2 (`sec:regular`), the mean
is bounded while the density and temperature stay in a positive
compact interval. The corresponding Gaussian lower bound holds for
both signs of the heat amplitude. The joint Schwartz extension gives
rapid decay of all fluctuation derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

open BoltzmannBlowup.Fluid.Regular
open scoped SchwartzMap

variable {q B r ε a : ℝ} {w : Vel} {u : Vel → Vel} {ψ : Vel → ℝ}
  {χ : Base → ℝ} {F : 𝓢(Domain,ℝ)}

/-- The amplitude interval lies inside the interval used for the extension. -/
theorem amplitude (he : ε ≤ 1) (ha : a ∈ parameters ε) : |a| ≤ 1 :=
  (abs_le.mpr ha).trans (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using he⟩)

/-- A lower normalisation constant for velocities with mean bounded by B. -/
def lower (B : ℝ) :=
  (1/2:ℝ) * (3/2:ℝ)^(-(3:ℝ)/2) * ((2*Real.pi)^(-(3:ℝ)/2) * Real.exp (-2*B^2))

/-- The lower normalisation constant is positive. -/
theorem lower_pos (B : ℝ) : 0 < lower B := by unfold lower; positivity

/-- An elementary lower Gaussian independent of the sign of q. -/
theorem gaussian_lower (hq : |q| ≤ 1/2) (hw : ‖w‖ ≤ B) (v : Vel) :
    lower B * Real.exp (-2 * bracket v ^ 2) ≤ maxwell (1-q) w (1+q) v := by
  obtain ⟨hτ,ht,hn,_⟩ := thermal_range hq
  have hp : 0 < 1+q := by linarith only [hτ]
  have hc := Real.rpow_le_rpow_of_nonpos hp ht (by norm_num : -(3:ℝ)/2 ≤ 0)
  have hu : ‖v-w‖^2 ≤ 2*‖v‖^2 + 2*B^2 := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le v w).trans
      (add_le_add le_rfl hw)) 2
    nlinarith only [hs,sq_nonneg (‖v‖-B)]
  have he : -2*B^2 + -2 * bracket v ^ 2 ≤ -(‖v-w‖^2) / (2*(1+q)) := by
    rw [bracket_sq]
    have hh : 1 ≤ 2*(1+q) := by linarith only [hτ]
    have hl := div_le_self (sq_nonneg ‖v-w‖) hh
    rw [neg_div]
    linarith only [hl,hu]
  rw [lower,mul_assoc, mul_assoc ((2*Real.pi)^(-(3:ℝ)/2)),← Real.exp_add,maxwell_exp _ _ hp]
  have h₁ := mul_le_mul hn hc (by positivity) (by linarith only [hn])
  exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (by positivity)) (by positivity) (by linarith only [h₁,
      show 0 < (1/2:ℝ) * (3/2:ℝ)^(-(3:ℝ)/2) from by positivity])

/-- A common lower bound valid under the same cutoff as the Schwartz extension. -/
theorem Window.lower_bound (h : Window u ψ r χ) (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ ψ) :
    ∃ c > (0:ℝ), ∀ ε a, |ε| ≤ r → |a| ≤ 1 → ∀ x v,
      c * Real.exp (-2 * bracket v ^ 2) ≤ initial ε u ψ a x v := by
  have hf := h.frame hu hp
  obtain ⟨B,hB⟩ := hf.speed_compact.exists_bound_of_continuous hf.speed.continuous
  refine ⟨lower B,lower_pos _,fun ε a hε ha x v => ?_⟩
  have he := gaussian_lower (h.small (ε,a,x)) (hB (ε,a,x)) v
  obtain ⟨ht,hw⟩ := h.exact hε ha x
  rwa [ht,hw] at he

/-- Assembly of the uniform data estimates for any positive expansion
parameter in the window. -/
theorem Window.positive_data (h : Window u ψ r χ) (hu : ContDiff ℝ ∞ u)
    (hp : ContDiff ℝ ∞ ψ) (hF : Extension u ψ r F)
    (hε : 0 < ε) (he : ε ≤ 1) (hr : ε ≤ r) :
    PositiveData ε (datum ε u ψ) := by
  have hs : |ε| ≤ r := by rwa [abs_of_pos hε]
  let G : 𝓢(Domain,ℝ) := ε⁻¹ • F
  refine ⟨?_,fun a ha => ?_,fun n k => ?_,?_⟩
  · have hc : Continuous (fun p : ℝ × Phase => G (point ε p.1 p.2.1 p.2.2)) := by
      unfold point
      fun_prop
    refine hc.continuousOn.congr fun p hmem => ?_
    exact congrFun (hF.datum_eq hs (amplitude he hmem.1)) p.2
  · rw [hF.datum_eq hs (amplitude he ha)]
    unfold point
    fun_prop
  · obtain ⟨C,hC,hc⟩ := uniform_decay G n k
    refine ⟨C,hC,fun a ha z => ?_⟩
    rw [hF.datum_eq hs (amplitude he ha)]
    exact hc ε a z
  · obtain ⟨c,hc,hl⟩ := h.lower_bound hu hp
    refine ⟨c,2,hc,zero_lt_two,fun a ha x v => ?_⟩
    rw [reconstruct hε]
    exact hl ε a hs (amplitude he ha) x v


end BoltzmannBlowup.Fluid.Thermal.ExactData
