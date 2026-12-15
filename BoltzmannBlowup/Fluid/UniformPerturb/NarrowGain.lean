module

public import BoltzmannBlowup.Fluid.UniformPerturb.Rate
public import BoltzmannBlowup.Fluid.UniformPerturb.Shift

/-!
# Gain estimate for narrow inputs at two spatial positions

For the localized version of `eq:control`, use `eq:plane` on the
faster narrow input, discarding the spatial decay of the slower input.
The estimates apply even when the two packet centres are unrelated.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}


namespace Fast

variable {K P L t : ℝ} {x y v : Vel}

private theorem narrow_ordered {m j : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1)
    (hm : 2 < m) (hj : 2 < j) (hj' : j < 3) (hmj : m+j=5) :
    ∃ C > (0:ℝ), ∀ t ∈ regularTimes T U, ∀ x v,
      OrderedBound (narrow ε T m t x) (fun z => bracket z ^ (-j)) v
        (C * (rate ε T t v * critical x v)) := by
  obtain ⟨D,hD,hd⟩ := ordered_plane_spatial hε hT zero_le_one le_rfl
    (show 1 + 1 < m by linarith) hj hj'.ne
  refine ⟨D,hD,fun t ht x v => ?_⟩
  have h := hd t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x v
  rwa [max_eq_left (sub_nonneg.mpr hj'.le),show m-(3-j)=2 by linarith,
    mul_assoc,rate_mul] at h

private theorem polynomial_first (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1) :
    ∃ C > (0:ℝ), ∀ t ∈ regularTimes T U, ∀ x v,
      OrderedBound (fun z => bracket z ^ (-(9:ℝ)/2)) (narrow ε T decayQ t x) v
        (C * timeWeight T t * critical x v) := by
  obtain ⟨D,hD,hd⟩ := ordered_mixed hε hT (μ := 0) le_rfl zero_le_one zero_le_one le_rfl
    (j := 5) (h := 9/2) (by norm_num) (by norm_num) (le_refl decayQ)
    (by norm_num [decayQ]) (show (3:ℝ)<9/2 by norm_num)
    (d := 3+transportB) (by norm_num [transportB]) (by norm_num [transportB,decayQ])
  refine ⟨D,hD,fun t ht x v => ?_⟩
  have h := hd t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x v
  rw [zero_add] at h
  refine (h.dom zero_le_one zero_le_one (fun u => ?_) (fun z => ?_)).enlarge ?_
  · simp only [one_mul,mixed,broad,neg_zero,Real.rpow_zero,mul_one,neg_div,
      abs_of_nonneg (Real.rpow_nonneg (bracket_pos u).le _)]
    exact le_add_of_nonneg_left (narrow_pos ..).le
  · rw [one_mul,mixed,abs_of_pos (narrow_pos ..)]
    exact le_add_of_nonneg_right (broad_pos ..).le
  · rw [one_mul,one_mul]; exact le_rfl

private theorem narrow_algebra {u w r k : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hr : 0 ≤ r) (hk : 0 ≤ k) :
    1 * 2 * (A * (r * u)) + (1 * 1 * (B * (r * w)) + C * k * u) ≤
      (2*A+B+C) * (r+k) * (u+w) := by
  have h₁ : 0 ≤ B * r * u := by positivity
  have h₂ : 0 ≤ C * r * u := by positivity
  have h₃ : 0 ≤ (2*A+C) * r * w := by positivity
  have h₄ : 0 ≤ (2*A+B) * k * u := by positivity
  have h₅ : 0 ≤ (2*A+B+C) * k * w := by positivity
  linarith only [h₁,h₂,h₃,h₄,h₅]

/-- The narrow derivative profile at x paired with the entire solution
envelope at y. The only cost beyond the usual time weight is the rate
whose time integral is bounded at each velocity. -/
theorem narrow_gain (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1) :
    ∃ C > (0:ℝ), ∀ t ∈ regularTimes T U, ∀ x y v,
      Bound (narrow ε T decayQ t x) (envelope ε T t y) v
        (C * (rate ε T t v + timeWeight T t) * (tails x v + tails y v)) := by
  obtain ⟨A,hA,ha⟩ := narrow_ordered hε hT hU
    (show 2 < decayQ by norm_num [decayQ]) (show 2 < decayP by norm_num [decayP])
    (by norm_num [decayP]) (by norm_num [decayP,decayQ])
  obtain ⟨B,hB,hb⟩ := narrow_ordered hε hT hU
    (show 2 < decayP by norm_num [decayP]) (show 2 < decayQ by norm_num [decayQ])
    (by norm_num [decayQ]) (by norm_num [decayP,decayQ])
  obtain ⟨C,hC,hc⟩ := polynomial_first hε hT hU
  refine ⟨2*A+B+C,by positivity,fun t ht x y v => ?_⟩
  have h₁ := (ha t ht x v).dom (F := narrow ε T decayQ t x) (G := envelope ε T t y)
    zero_le_one zero_le_two (fun _ => by rw [abs_of_pos (narrow_pos ..),one_mul])
    (fun u => by rw [abs_of_pos (Gain.envelope_pos ..)]; exact envelope_le ..)
  have h₂ := (hb t ht y v).dom (F := narrow ε T decayP t y) (G := narrow ε T decayQ t x)
    zero_le_one zero_le_one (fun _ => by rw [abs_of_pos (narrow_pos ..),one_mul])
    (fun u => by rw [abs_of_pos (narrow_pos ..),one_mul]; exact narrow_le ..)
  have h₃ := h₂.add_left (hc t ht x v) (measurable_narrow ..) (measurable_narrow ..)
  have h₄ := Bound.of_ordered h₁ h₃ (measurable_narrow ..) (measurable_envelope ..)
  have hu (z : Vel) : 0 ≤ critical z v := (broad_pos ..).le
  have hw (z : Vel) : critical z v ≤ tails z v := le_add_of_nonneg_right (broad_pos ..).le
  refine h₄.enlarge ((narrow_algebra hA.le hB.le hC.le (hu x) (hu y)
    (rate_nonneg ..) (timeWeight_nonneg ..)).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add (hw _) (hw _))
    (mul_nonneg (by positivity) (add_nonneg (rate_nonneg ..) (timeWeight_nonneg ..)))

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
