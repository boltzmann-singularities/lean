module

public import BoltzmannBlowup.Fluid.Thermal.Main
public import BoltzmannBlowup.Fluid.Conclusion.Density

/-!
# Uniform velocity-integral closeness for bounded perturbations

§2 and §6.2, `eq:approx` and `eq:diff`. The corrected thermal approximation
controls the absolute velocity error at each point, uniformly on the full slab.
The extra positive velocity power in the bounded branch makes the perturbation
integrable with an error of order ε² under the size restriction used when
selecting the pulse.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Mild Thermal BoltzmannBlowup.Fluid.Regular

variable {ε T S C B c δ a η : ℝ} {G : ℝ → Gas} {H F : Gas}
  {U : Field} {p : ℝ → Vel → ℝ} {ψ : Vel → ℝ}

/-- A uniform bound on the velocity integral of the absolute error for the
same perturbed solution that is used in the density normalisation. -/
theorem perturbation_near (hG : Near ε S C G) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hs : δ * (∫ v, differenceTail B v) ≤ ε^2) (ha : a ∈ parameters ε)
    (hF : Perturbation ε T S B c δ true (G a) H F) :
    ∀ t ∈ Icc 0 S, ∀ x, Integrable (fun v => |F t x v - M v|) ∧
      (∫ v, |F t x v - M v|) ≤ C * ε + ε^2 := by
  intro t ht x
  obtain ⟨hi,hu⟩ := hG a ha t ht x
  have hd := (integrable_differenceTail B).const_mul δ
  have hm : Measurable (fun v => |F t x v - M v|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ((hF.toSolution.weighted.joint.measurable ht x).sub continuous_M.measurable).norm
  have hb (v : Vel) : |F t x v - M v| ≤ |G a t x v - M v| + δ * differenceTail B v := by
    rw [show F t x v - M v = (G a t x v - M v) + (F t x v - G a t x v) by ring]
    exact (abs_add_le _ _).trans (add_le_add_right (bounded_difference hB hδ hF ht x v) _)
  have hf : Integrable (fun v => |F t x v - M v|) :=
    (hi.add hd).mono' hm.aestronglyMeasurable
      (.of_forall fun v => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hb v)
  refine ⟨hf,(integral_mono hf (hi.add hd) hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hd, integral_const_mul]
  exact add_le_add hu hs

/-- At a fixed parabolic stage the velocity-integral error is uniformly
small once ε is small, independently of the preparation parameter and
every bounded perturbation satisfying the prescribed size condition. -/
theorem background_close (hT : 0 < T) (hS : T < S) (hu : HydroSolution S U p)
    (hp : Seed ψ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ θ, Heat S U θ ∧ θ 0 = ψ ∧ 0 < θ T 0 ∧
      ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ G,
        Prepared ε S C U θ G ∧ (2*C+1) * Real.sqrt ε < θ T 0 / 4 ∧ Background ε T S δ U G ∧
        ∀ {B c δ a : ℝ} {H F : Gas}, 0 ≤ B → 0 ≤ δ →
          δ * (∫ v, differenceTail B v) ≤ ε^2 → a ∈ parameters ε →
          Perturbation ε T S B c δ true (G a) H F →
          ∀ t ∈ Icc 0 S, ∀ x, (∫ v, |F t x v - M v|) ≤ η := by
  obtain ⟨θ,hh,hψ,hm,C,hC,hc⟩ := background_near hT hS hu hp hδ
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hw := (he.const_mul C).add (he.pow 2)
  rw [mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at hw
  refine ⟨θ,hh,hψ,hm,C,hC,?_⟩
  filter_upwards [hc,hw.eventually_lt_const hη] with ε hε hs
  obtain ⟨G,hg,h₁,h₂,h₃⟩ := hε
  refine ⟨G,hg,h₁,h₂,?_⟩
  intro B c δ a H F hB hδ' hv ha hF t ht x
  exact (perturbation_near h₃ hB hδ' hv ha hF t ht x).2.trans hs.le

end BoltzmannBlowup.Fluid.GaussianPulse
