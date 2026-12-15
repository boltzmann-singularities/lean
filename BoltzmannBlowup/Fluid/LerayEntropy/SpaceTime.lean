module

public import BoltzmannBlowup.Fluid.LerayEntropy.Fiber

/-!
# Static probes on the time slab

For Remark 4 of `sec:conclude`, regroup the phase-space variables
so that the velocity integral is evaluated first. Tensor products
with static spatial tests allow the weak kinetic limits to be tested
on any finite time slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {U : ℝ}

/-- The tensor product of two real square-integrable functions is square integrable. -/
theorem tensor_mem {φ : X → ℝ} {w : Y → ℝ} (hp : MemLp φ 2 μ) (hw : MemLp w 2 ν) :
    MemLp (fun z : X × Y => φ z.1 * w z.2) 2 (μ.prod ν) := by
  have hm := hp.aestronglyMeasurable.comp_fst.mul hw.aestronglyMeasurable.comp_snd
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  simpa only [mul_pow,Pi.mul_apply] using hp.integrable_sq.mul_prod hw.integrable_sq

variable [SFinite μ] {g : Space X → ℝ}

/-- Integrating out the last variable preserves integrability and the total integral. -/
theorem window_integral (hg : Integrable g (window μ U)) :
    Integrable (fun z : ST => ∫ w, g (z.1,z.2,w) ∂μ) (slab U) ∧
    (∫ z : ST, ∫ w, g (z.1,z.2,w) ∂μ ∂slab U) = ∫ z, g z ∂window μ U := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc 0 U)) (volume : Measure Vel) μ
  have hi := hp.integrable_comp_of_integrable hg
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans
    (hp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding g)⟩

/-- Spatial and velocity tensor test on a finite time slab. -/
def tensorTest (ψ : Vel → ℝ) (w : X → ℝ) (z : Space X) := ψ z.2.1 * w z.2.2

/-- Test the velocity moment against a scalar spatial probe. -/
def probe (μ : Measure X) (f : ℝ → Vel → X → ℝ) (ψ : Vel → ℝ)
    (w : X → ℝ) (z : ST) := ψ z.2 * ∫ v, f z.1 z.2 v * w v ∂μ

variable {f : ℝ → Vel → X → ℝ} {ψ : Vel → ℝ} {w : X → ℝ}

/-- The test belongs to L², also when velocities mean collision variables. -/
theorem test_mem (hp : MemLp ψ 2 volume) (hw : MemLp w 2 μ) (U : ℝ) :
    MemLp (tensorTest ψ w) 2 (window μ U) :=
  (tensor_mem hp hw).comp_snd _

/-- The velocity projection is integrable and equivalent to a tensor test. -/
theorem probe_integral (hf : MemLp (flatten f) 2 (window μ U))
    (hp : MemLp ψ 2 volume) (hw : MemLp w 2 μ) :
    Integrable (probe μ f ψ w) (slab U) ∧
    (∫ z, probe μ f ψ w z ∂slab U) =
      ∫ z, flatten f z * tensorTest ψ w z ∂window μ U := by
  have he (z : ST) :
      (∫ v, flatten f (z.1,z.2,v) * tensorTest ψ w (z.1,z.2,v) ∂μ) =
        probe μ f ψ w z := by
    unfold probe
    rw [← integral_const_mul]
    exact integral_congr_ae <| ae_of_all _ fun v => mul_left_comm ..
  simpa only [Pi.mul_apply,he] using window_integral (hf.integrable_mul (test_mem hp hw U))

/-- Convergence of a velocity moment tested on a finite slab. -/
theorem weak_probe {s : ℕ → ℝ → Vel → X → ℝ}
    (hc : Weak (window μ U) (fun n => flatten (s n)) (flatten f))
    (hp : MemLp ψ 2 volume) (hw : MemLp w 2 μ) :
    Tendsto (fun n => ∫ z, probe μ (s n) ψ w z ∂slab U) atTop
      (𝓝 (∫ z, probe μ f ψ w z ∂slab U)) := by
  simp_rw [(fun n => (probe_integral (f := s n) (hc.seq n) hp hw).2),
    (probe_integral hc.limit hp hw).2]
  exact hc.test _ (test_mem hp hw U)

end BoltzmannBlowup.Fluid.LerayEntropy
