module

public import BoltzmannBlowup.Fluid.LerayEntropy.Endpoint
public import BoltzmannBlowup.Fluid.LerayEntropy.Flow
public import BoltzmannBlowup.Fluid.LerayEntropy.Laws
public import BoltzmannBlowup.Fluid.LerayFlight.Transpose
public import BoltzmannBlowup.Fluid.LerayMicro.Acoustic

/-!
# The incompressible momentum equation and energy inequality

In the energy-matched setting of Remark 4 in `sec:conclude`, the
solenoidal momentum law and the constitutive equation yield the
Navier–Stokes equation with viscosity two. No kinetic-to-fluid
limit theorem is assumed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging LerayFlight
open Pressure (D)

variable {U C : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate}
    {f : Vel → Vel} {G : MatrixField} {W : Probe}

private theorem flux_entry (hc : Convergence e F h q) (hg : WeakGradient (velocity h) G)
    (hs : ∀ i j, stressField q i j =ᵐ[future] fun z => -2 * (G i j z + G j i z))
    (hU : 0 ≤ U) {ψ : Vel → ℝ} (hw : Korn.Kernel ψ) (i j : Fin 3) :
    (∫ z, Spectral.limitingFlux h q i j ψ z ∂slab U) =
      (∫ z, (velocity h z.1 z.2 j * velocity h z.1 z.2 i - 2*G i j z) * ψ z.2 ∂slab U) -
      2 * ∫ z, G j i z * ψ z.2 ∂slab U := by
  have hm : slab U ≤ future := by rw [slab_eq_future]; exact Measure.restrict_le_self
  have hi (a b) : Integrable (fun z => G a b z * ψ z.2) (slab U) :=
    ((hg.mem a b).mono_measure hm).integrable_mul (hw.memLp.comp_snd _)
  obtain ⟨B,_,hb⟩ := hw.bound_abs
  have hu := hc.velocity_mem hU
  have hv : Integrable (fun z => (velocity h z.1 z.2 j * velocity h z.1 z.2 i -
      2*G i j z) * ψ z.2) (slab U) := by
    have ha := (component_mem hu j).integrable_mul (component_mem hu i)
    have hp : Integrable (fun z =>
        fieldComponent (velocity h) j z * fieldComponent (velocity h) i z * ψ z.2) (slab U) :=
      ha.mul_bdd (hw.smooth.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z => hb z.2)
    exact (hp.sub ((hi i j).const_mul 2)).congr (ae_of_all _ fun z => by
      simp only [Pi.sub_apply,fieldComponent]
      ring)
  rw [← integral_const_mul,← integral_sub hv ((hi j i).const_mul 2)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono hm (hs i j)] with z hz
  simp only [Spectral.limitingFlux,fieldComponent,hz]
  ring

/-- Integrated momentum law in the gradient formulation. -/
theorem Convergence.momentum (hc : Convergence e F h q) (hf : Family e F C)
    (hi : Dynamic.Initial e F f) (hg : WeakGradient (velocity h) G)
    (hs : ∀ i j, stressField q i j =ᵐ[future] fun z => -2 * (G i j z + G j i z))
    (hw : ∀ i, Korn.Kernel (W i)) (hd : ∀ x, (∑ i, D i (W i) x) = 0) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      (∑ j, ∫ x, velocity h t x j * W j x) - (∑ j, ∫ x, f x j * W j x) =
        ∑ j, ∑ i, ∫ z, (velocity h z.1 z.2 j * velocity h z.1 z.2 i - 2 * G i j z) *
          D i (W j) z.2 ∂slab t := by
  filter_upwards [Dynamic.flux_identity hc hf hf.acoustic hi hw hd,
    ae_restrict_mem measurableSet_Ici] with t ht (hp : 0 ≤ t)
  refine ht.trans ?_
  unfold Dynamic.testedFlux
  simp_rw [fun j i => flux_entry hc hg hs hp ((hw j).derivative i) i j]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,
    hg.transpose_zero (hc.velocity_mem hp) hp hw hd,mul_zero,sub_zero]

/-- Every weak accumulation point of an energy-matched gas family solves
incompressible Navier–Stokes with the prescribed initial velocity. -/
theorem Convergence.weak_flow (hc : Convergence e F h q) (hf : Family e F C)
    (hi : Dynamic.Initial e F f) (hm : MemLp f 2 volume)
    (he : Tendsto (initialScale e F) atTop (𝓝 ((1/2:ℝ) * ∫ x, ‖f x‖^2))) :
    ∃ G, WeakFlow (velocity h) G f := by
  obtain ⟨G,hg,hs,hb⟩ := hc.dissipation hf he
  exact ⟨G,hm,hc.velocity_meas,fun _ hU => hc.velocity_mem hU,hg,hc.incompressible hf,
    fun _ hw hd => hc.momentum hf hi hg hs hw hd,hb⟩

end BoltzmannBlowup.Fluid.LerayEntropy
