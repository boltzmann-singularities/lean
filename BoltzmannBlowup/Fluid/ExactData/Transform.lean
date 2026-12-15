module

public import BoltzmannBlowup.Fluid.ExactData.Product

/-!
# Pullback of the Gaussian in velocity

The velocity change in the completed square of §2 (`sec:regular`) leaves
the base variables unchanged. It is a smooth temperate map with at
most linear growth of the norm of the original variables in terms
of the transformed norm. Thus it preserves Schwartz functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

open Function
open scoped SchwartzMap

/-- Affine velocity change with parameters depending on the base. -/
def transform (q : Base → ℝ) (w : Base → Vel) (z : Domain) : Domain :=
  (z.1,dilation (q z.1) • (z.2-centre (q z.1) (w z.1)))

variable {q : Base → ℝ} {w : Base → Vel}

/-- Pair two temperate functions with a common source. -/
private theorem pair_growth {f : Domain → Base} {g : Domain → Vel}
    (hf : HasTemperateGrowth f) (hg : HasTemperateGrowth g) :
    HasTemperateGrowth (fun z => (f z,g z)) := by
  let F := ContinuousLinearMap.inl ℝ Base Vel
  let G := ContinuousLinearMap.inr ℝ Base Vel
  have he : (fun z => (f z,g z)) = (F ∘ f) + (G ∘ g) := by
    ext z <;> simp [F,G]
  rw [he]
  exact (F.hasTemperateGrowth.comp hf).add (G.hasTemperateGrowth.comp hg)

/-- Polynomial growth of all derivatives of the velocity transform. -/
theorem Frame.transform_growth (h : Frame q w) :
    HasTemperateGrowth (transform q w) := by
  have hf := (ContinuousLinearMap.fst ℝ Base Vel).hasTemperateGrowth
  have hg := (ContinuousLinearMap.snd ℝ Base Vel).hasTemperateGrowth
  have hc := h.centre_compact.hasTemperateGrowth h.centre_smooth
  have hs : HasTemperateGrowth (fun z : Domain => z.2 - centre (q z.1) (w z.1)) :=
    hg.sub (hc.comp hf)
  exact pair_growth hf ((h.dilation_growth.comp hf).smul hs)

/-- Coercivity estimate for the transformed variables. The lower
bound for dilation is independent of the base point. -/
theorem Frame.transform_coercive (h : Frame q w) :
    ∃ (k : ℕ) (C : ℝ), ∀ z, ‖z‖ ≤ C * (1 + ‖transform q w z‖)^k := by
  obtain ⟨R,hR⟩ := h.centre_compact.exists_bound_of_continuous h.centre_smooth.continuous
  have hR' : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  refine ⟨1,R+2,fun z => ?_⟩
  let b := centre (q z.1) (w z.1)
  let α := dilation (q z.1)
  have hα : 1/2 ≤ α := dilation_lower (h.small _)
  have ht : ‖z.2‖ ≤ 2 * ‖α • (z.2-b)‖ + R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [hα])]
    have h₂ := norm_add_le (z.2-b) b
    rw [sub_add_cancel] at h₂
    have hr : ‖b‖ ≤ R := hR _
    linarith only [h₂,hr,mul_le_mul_of_nonneg_right hα (norm_nonneg (z.2-b))]
  have hz : ‖z.1‖ ≤ ‖transform q w z‖ := by rw [Prod.norm_def (transform q w z)]; exact le_max_left _ _
  have hv : ‖α • (z.2-b)‖ ≤ ‖transform q w z‖ := by rw [Prod.norm_def (transform q w z)]; exact le_max_right _ _
  rw [pow_one,Prod.norm_def]
  have hn := norm_nonneg (transform q w z)
  apply max_le <;> linarith only [hR',ht,hz,hv,hn,mul_nonneg hR' hn]

/-- Localising the base variables makes the entire Maxwellian quotient
jointly Schwartz, before subtracting equilibrium. -/
theorem Frame.gaussian (h : Frame q w) {χ : Base → ℝ}
    (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ F : 𝓢(Domain,ℝ), ∀ z,
      F z = χ z.1 * (maxwell (1-q z.1) (w z.1) (1+q z.1) z.2 / sqrtM z.2) := by
  have hh : ContDiff ℝ ∞ (fun p => χ p * height (q p) (w p)) := hs.mul h.height_smooth
  obtain ⟨A,hA⟩ := product hh (hc.mul_right (f' := fun p => height (q p) (w p)))
  let F := SchwartzMap.compCLM ℝ h.transform_growth h.transform_coercive A
  refine ⟨F,fun z => ?_⟩
  change A (transform q w z) = _
  rw [hA,transform,quotient (h.small _),mul_assoc]


end BoltzmannBlowup.Fluid.Thermal.ExactData
