module

public import BoltzmannBlowup.Fluid.External.Period

/-!
# Compactness of the similarity paths

This is the model part of `eq:profile`. The viscosity change introduces
a factor two in physical time and a corresponding spatial scaling. A
single phase reduction then works throughout the observation window.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {W : Field} {s r : ℝ}

/-- The observation parameter in a profile path is strictly positive. -/
theorem profileWindow_pos (hs : s ∈ profileWindow) : 0 < s :=
  lt_of_lt_of_le (by norm_num) hs.1

/-- Phase of the rescaled viscosity-one solution at base scale r. -/
def phaseTime (r : ℝ) := -Real.log (2*r^2)

private theorem phaseTime_nonneg (hr : r ∈ scaleRange (1/2)) :
    0 ≤ phaseTime r := by
  have hrr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  have hb : r < Real.sqrt (1/2) / 2 := hr.2
  have ha := hr.1
  exact neg_nonneg.mpr (Real.log_nonpos (by positivity)
    (by nlinarith [sq_le_sq₀ ha.le (by positivity : 0 ≤ Real.sqrt (1/2) / 2) |>.mpr hb.le]))

/-- The exact path of the rescaled comparison flow. -/
theorem similar_path (W : Field) (hr : 0 < r) (hs : 0 < s) :
    profilePath (1/2) (twice (similarFlow W)) r s =
      (2 : ℝ) • rescale (Real.sqrt (2*s))⁻¹ (W (phaseTime r - Real.log s)) := by
  have ht : 1 - 2 * (1/2 - r^2*s) = 2*r^2*s := by ring
  have hroot : r * (ell 1 (2 * (1/2 - r^2*s)))⁻¹ = (Real.sqrt (2*s))⁻¹ := by
    unfold ell
    rw [ht, show 2*r^2*s = r^2*(2*s) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hr.le]
    field_simp
  have hlog : -Real.log (1 - 2 * (1/2 - r^2*s)) = phaseTime r - Real.log s := by
    rw [ht, Real.log_mul (by positivity) hs.ne', phaseTime]
    ring
  have he (v : Vel → Vel) : rescale r ((2:ℝ) • v) = (2:ℝ) • rescale r v := by
    funext x
    simp only [rescale, Pi.smul_apply, smul_comm r (2:ℝ)]
  unfold profilePath
  change rescale r ((2:ℝ) • similarFlow W (2*(1/2-r^2*s))) = _
  rw [he, similarFlow, rescale_rescale, hroot, hlog]

/-- The ideal comparison paths have convergent subsequences as scales vanish. -/
theorem RotatingProfile.compact (h : RotatingProfile W) :
    CompactAtZero (1/2) (twice (similarFlow W)) := by
  intro r hr _
  obtain ⟨φ,hφ,hc⟩ := h.subsequence (fun n => phaseTime (r n))
    (fun n => phaseTime_nonneg (hr n))
  refine ⟨φ,hφ,fun s hs => ?_⟩
  obtain ⟨v,hv⟩ := hc (Real.log s)
  refine ⟨(2:ℝ) • rescale (Real.sqrt (2*s))⁻¹ v, fun ψ σ hψ hσ hσ' => ?_⟩
  have hpos := profileWindow_pos hs
  have he (n) := similar_path W (hr (φ (ψ n))).1 (profileWindow_pos (hσ n))
  simp only [Function.comp_apply, he]
  exact ((hv ψ (fun n => Real.log (σ n)) hψ (hσ'.log hpos.ne')).rescale
    ((hσ'.const_mul 2).sqrt.inv₀ (by positivity)) (by positivity)).smul tendsto_const_nhds

end BoltzmannBlowup.Fluid
