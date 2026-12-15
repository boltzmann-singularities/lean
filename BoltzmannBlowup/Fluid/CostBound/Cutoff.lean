module

public import BoltzmannBlowup.Fluid.CostBound.Cap
public import BoltzmannBlowup.Fluid.Global.Velocity
public import BoltzmannBlowup.Fluid.Renormalized.Moment

/-!
# Uniform velocity truncation on bounded entropy slices

Remark 4 after `sec:conclude`. Use the rational renormalisation to
control large amplitudes and a continuous cutoff to control high
velocities. Both errors are small uniformly when entropy and mass
are bounded. The cutoff can then be absorbed into a velocity test.
The main declarations are `crop_confined` and `choose_crop`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.Global.CostBound

open Renormalized GainCompact

variable {f : Vel → ℝ} {a B H L δ θ : ℝ}

/-- Truncated amplitude, localised in velocity. -/
def crop (B : ℝ) (χ : ContDiffBump (0 : Vel)) (f : Vel → ℝ) (v : Vel) :=
  χ v * trunc B (f v)

/-- Amplitude and monotonicity bounds. -/
theorem crop_bounds (χ : ContDiffBump (0 : Vel)) (hB : 0 < B) (hf : Slice f) (v : Vel) :
    0 ≤ crop B χ f v ∧ crop B χ f v ≤ B ∧ crop B χ f v ≤ f v := by
  obtain ⟨ht,h₁,h₂⟩ := trunc_bounds hB (hf.nonneg v)
  have h := mul_le_of_le_one_left ht (χ.le_one (x := v))
  exact ⟨mul_nonneg χ.nonneg ht,h.trans h₁,h.trans h₂⟩

/-- The reduced density is in the class of the finite-test estimate. -/
theorem crop_confined (χ : ContDiffBump (0 : Vel)) (hB : 0 < B) (hf : Slice f) :
    Confined B χ.rOut (crop B χ f) := by
  refine ⟨χ.continuous.measurable.mul ((measurable_const.mul hf.meas).div
    (measurable_const.add hf.meas)),fun v => ?_,fun v hv => ?_⟩
  · obtain ⟨h,h',_⟩ := crop_bounds χ hB hf v
    exact (abs_of_nonneg h).trans_le h'
  · rw [crop,χ.zero_of_le_dist (by simpa using hv.le),zero_mul]

private theorem outer_bound (hθ : 0 < θ) (v : Vel) (hv : θ⁻¹ ≤ ‖v‖)
    (ha : 0 ≤ a) : a ≤ θ * (4 * (entropyTerm v a + tail v)) := by
  have hw : ‖v‖ ≤ bracket v ^ (2 : ℝ) := by
    rw [Real.rpow_two,bracket_sq]
    nlinarith only [sq_nonneg (‖v‖ - 1/2)]
  have hd := energy_dom v ha
  rw [abs_of_nonneg ha] at hd
  exact (inv_mul_le_iff₀ hθ).mp ((mul_le_mul_of_nonneg_right (hv.trans hw) ha).trans hd)

private theorem pointwise (hθ : 0 < θ) (hB : 0 < B)
    (ht : ∀ v a, 0 ≤ a → a - trunc B a ≤ θ * (entropyTerm v a + a))
    (χ : ContDiffBump (0 : Vel)) (hχ : χ.rIn = θ⁻¹) (hf : Slice f) (v : Vel) :
    |f v - crop B χ f v| ≤
      θ * ((entropyTerm v (f v) + f v) + 4 * (entropyTerm v (f v) + tail v)) := by
  obtain ⟨h₁,_,h₂⟩ := crop_bounds χ hB hf v
  have he := Renormalized.entropy_nonneg v (hf.nonneg v)
  rw [abs_of_nonneg (sub_nonneg.mpr h₂),mul_add]
  rcases le_total ‖v‖ θ⁻¹ with h | h
  · have hm : v ∈ closedBall (0 : Vel) χ.rIn := by simpa [hχ] using h
    rw [crop,χ.one_of_mem_closedBall hm,one_mul]
    have := tail_pos v
    exact (ht _ _ (hf.nonneg v)).trans (le_add_of_nonneg_right (by positivity))
  · exact ((sub_le_self _ h₁).trans (outer_bound hθ v h (hf.nonneg v))).trans
      (le_add_of_nonneg_left (mul_nonneg hθ.le (add_nonneg he (hf.nonneg v))))

/-- Choose a common truncation for every density with the specified
local entropy and mass bounds. -/
theorem choose_crop (hH : 0 ≤ H) (hL : 0 < L) (hδ : 0 < δ) :
    ∃ B > (0:ℝ), ∃ χ : ContDiffBump (0 : Vel), ∀ {f : Vel → ℝ},
      Slice f → mass f ≤ L → localEntropy f ≤ H → Close L δ f (crop B χ f) := by
  let C := H + L + 4 * (H + ∫ v, tail v)
  have hs : 0 ≤ ∫ v, tail v := integral_nonneg fun v => (tail_pos v).le
  have hC : 0 < C := by unfold C; positivity
  let θ := δ/C
  have hθ : 0 < θ := div_pos hδ hC
  obtain ⟨B,hB,ht⟩ := trunc_error hθ
  let χ : ContDiffBump (0 : Vel) := ⟨θ⁻¹, θ⁻¹ + 1, by positivity, by linarith⟩
  refine ⟨B,hB,χ,fun {f} hf hm he => ?_⟩
  have hc := (crop_confined χ hB hf).int
  have hb (v : Vel) := crop_bounds χ hB hf v
  refine ⟨hf.integrable,hc,?_,?_,?_⟩
  · simp_rw [abs_of_nonneg (hf.nonneg _)]
    exact hm
  · refine (integral_mono hc.abs hf.integrable fun v => ?_).trans hm
    exact (abs_of_nonneg (hb v).1).trans_le (hb v).2.2
  · let G (v : Vel) := (entropyTerm v (f v) + f v) + 4 * (entropyTerm v (f v) + tail v)
    have h₁ := hf.entropy.add hf.integrable
    have h₂ := (hf.entropy.add tail_integrable).const_mul 4
    have hg : Integrable G := h₁.add h₂
    have hg' : (∫ v, G v) ≤ C := by
      change (∫ v, (((fun u => entropyTerm u (f u)) + f) +
        (fun u => 4 * (((fun z => entropyTerm z (f z)) + tail) u))) v) ≤ C
      rw [integral_add' h₁ h₂, integral_add' hf.entropy hf.integrable,
        integral_const_mul, integral_add' hf.entropy tail_integrable]
      exact add_le_add (add_le_add he hm)
        (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by norm_num))
    refine (integral_mono (hf.integrable.sub hc).abs (hg.const_mul θ)
      (pointwise hθ hB ht χ rfl hf)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hg' hθ.le).trans_eq (div_mul_cancel₀ _ hC.ne')

end BoltzmannBlowup.Fluid.Global.CostBound
