module

public import BoltzmannBlowup.Fluid.Conclusion.Window

/-!
# The quantitative second derivative at dyadic radii

For Remark 3 in `sec:conclude`, the radius fixes the two possible times.
Equation `eq:diff` gives a curvature bound at one endpoint of this precise
window. The exponents add to 745/384, leaving the growth power 23/384.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {T : ℝ} {F : Gas}

/-- The spatial and temporal exponents of the curvature estimate in Remark 3. -/
theorem rate_identity {r : ℝ} (hr : 0 < r) :
    r^2 * r^(-(23:ℝ)/384) = r^((1:ℝ)/128) * r^((371:ℝ)/192) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr]
  norm_num

/-- Every sufficiently fine dyadic step gives the rate in Remark 3
at an endpoint of the window in (6.3). -/
theorem rate_of_windows {h τ D : ℕ → ℝ} {c : ℝ} (hT : 0 < T)
    (hs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (axisSlice F t))
    (hc : 0 < c) (hp : ∀ n, 0 < h n ∧ 0 < τ n ∧ 0 < D n)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, h n = ((2:ℝ)^n)⁻¹ ∧ τ n = h n ^ ((371:ℝ)/192))
    (hr : Tendsto (fun n => (h n)^((1:ℝ)/128) / D n) atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, ∀ t, T-t ∈ Icc (τ n/2) (τ n) →
      ∃ z : ℝ, c * D n ≤ z ∧ HasDerivAt (secondSample F (h n)) z t) :
    SecondDerivativeRate T F := by
  filter_upwards [hd, he, hτ.eventually_lt_const hT, hr.eventually_lt_const
    (show 0 < c/4 by positivity)] with n hg hf ht hr'
  obtain ⟨h₁,h₂,h₃⟩ := hp n
  obtain ⟨t,hw,hz⟩ := window_edge h₂ hf
  have ht' : t ∈ Ioo 0 T := by
    rcases hw with hw|hw <;> constructor <;> linarith only [hw,ht,h₂]
  obtain ⟨x,hx,hu⟩ := central_derivative (hs t ht') h₁
  dsimp only
  rw [← hg.1, ← hg.2]
  refine ⟨t,ht',hw,x,hx,?_⟩
  unfold secondSample at hz
  rw [hu,abs_mul,abs_of_pos (pow_pos h₁ 2)] at hz
  apply le_of_mul_le_mul_left _ (pow_pos h₁ 2)
  rw [rate_identity h₁, ← hg.2]
  rw [div_lt_iff₀ h₃] at hr'
  exact (mul_le_mul_of_nonneg_right hr'.le h₂.le).trans ((by ring : c/4 * D n * τ n =
    c * D n * τ n / 4).le.trans hz)

end BoltzmannBlowup.Fluid
