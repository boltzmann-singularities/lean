module

public import BoltzmannBlowup.Fluid.Conclusion.Axis

/-!
# Accumulation of spatial differences on shrinking time windows

In `eq:diff` the second difference of the time derivative has fixed
sign on the interval of length τ/2. The mean value theorem first in
time and then in space produces points of large curvature without
restricting which endpoint of the time interval is selected.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {T : ℝ} {F : Gas}

/-- Opposite sign to the density difference, to compensate for loss. -/
def secondSample (F : Gas) (h t : ℝ) : ℝ :=
  axisSlice F t h + axisSlice F t (-h) - 2 * axisSlice F t 0

/-- An endpoint at which the central difference is large. -/
theorem window_edge {τ h D : ℝ} (hp : 0 < τ)
    (he : ∀ t, T-t ∈ Icc (τ/2) τ →
      ∃ z : ℝ, D ≤ z ∧ HasDerivAt (secondSample F h) z t) :
    ∃ t, (T-t = τ ∨ T-t = τ/2) ∧ D * τ / 4 ≤ |secondSample F h t| := by
  have ht (t) (ht : t ∈ Icc (T-τ) (T-τ/2)) : T-t ∈ Icc (τ/2) τ :=
    ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have hh := endpoint_of_deriv_lower (F := secondSample F h)
    (G := deriv (secondSample F h)) (L := D) (show T-τ < T-τ/2 by linarith only [hp])
    (by
      intro s hs
      obtain ⟨z,-,hz⟩ := he s (ht s hs)
      rw [hz.deriv]
      exact hz)
    (by
      intro s hs
      obtain ⟨z,hz,hd⟩ := he s (ht s (Ioo_subset_Icc_self hs))
      rwa [hd.deriv])
  rw [show D * (T - τ/2 - (T-τ)) / 2 = D * τ / 4 by ring] at hh
  rcases le_max_iff.mp hh with ha | hb
  · exact ⟨T-τ,Or.inl (sub_sub_cancel ..),ha⟩
  · exact ⟨T-τ/2,Or.inr (sub_sub_cancel ..),hb⟩

/-- Lower bound on at least one endpoint of a time window. -/
theorem window_endpoint {τ h D : ℝ} (hp : 0 < τ)
    (he : ∀ t, T-t ∈ Icc (τ/2) τ →
      ∃ z : ℝ, D ≤ z ∧ HasDerivAt (secondSample F h) z t) :
    ∃ t, T-t ∈ Icc (τ/2) τ ∧ D * τ / 4 ≤ |secondSample F h t| := by
  obtain ⟨t,ht,h⟩ := window_edge hp he
  refine ⟨t,?_,h⟩
  rcases ht with ht|ht <;> rw [ht]
  · exact ⟨(half_lt_self hp).le,le_rfl⟩
  · exact ⟨le_rfl,(half_lt_self hp).le⟩

/-- A lower bound for the spatial difference of the time derivative
forces second derivatives of arbitrarily large size. -/
theorem second_of_windows {h τ D : ℕ → ℝ} {c : ℝ} (hT : 0 < T)
    (hs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (axisSlice F t))
    (hc : 0 < c) (hp : ∀ n, 0 < h n ∧ 0 < τ n ∧ 0 < D n)
    (hh : Tendsto h atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 0))
    (hr : Tendsto (fun n => h n ^ 2 / (τ n * D n)) atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, ∀ t, T-t ∈ Icc (τ n/2) (τ n) →
      ∃ z : ℝ, c * D n ≤ z ∧ HasDerivAt (secondSample F (h n)) z t) :
    AxisUnbounded 2 T F := by
  intro η hη L
  have hsmall : Tendsto (fun n => L * (h n ^ 2 / (τ n * D n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul L
  obtain ⟨n,hn,hn',ht',ha⟩ := (he.and ((hh.eventually_lt_const hη).and
    ((hτ.eventually_lt_const (lt_min hη hT)).and
      (hsmall.eventually_lt_const (show 0 < c/4 by positivity))))).exists
  obtain ⟨h₁,h₂,h₃⟩ := hp n
  obtain ⟨t,ht,hz⟩ := window_endpoint h₂ hn
  have ht₁ : t < T := by linarith only [ht.1,h₂]
  have ht₂ : 0 < t := by linarith only [ht.2,(lt_min_iff.mp ht').2]
  obtain ⟨r,hr,hd⟩ := central_derivative (hs t ⟨ht₂,ht₁⟩) h₁
  refine ⟨t,⟨by linarith only [ht.2,(lt_min_iff.mp ht').1],ht₁⟩,ht₂,r,hr.trans_lt hn',?_⟩
  unfold secondSample at hz
  rw [hd,abs_mul,abs_of_pos (pow_pos h₁ 2)] at hz
  change L < |iteratedDeriv 2 (axisSlice F t) r|
  change L * (h n ^ 2 / (τ n * D n)) < c/4 at ha
  rw [← mul_div_assoc,div_lt_iff₀ (mul_pos h₂ h₃)] at ha
  apply lt_of_mul_lt_mul_left _ (pow_pos h₁ 2).le
  linarith only [ha,hz]

end BoltzmannBlowup.Fluid
