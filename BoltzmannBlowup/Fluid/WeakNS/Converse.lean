module

public import BoltzmannBlowup.Fluid.WeakNS.Interior
public import BoltzmannBlowup.Fluid.WeakNS.Spatial

/-!
# Distributional identities for the classical solution

For `eq:NS`, arbitrary spacetime tests are allowed. After reconstructing
the pressure gauge, the time product rule and Fubini give the weak
identity, with the pressure term vanishing on solenoidal tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open Pressure

variable {ν S T : ℝ} {u : Field}

namespace WeakNS

variable {φ f g : Scalar} {W : Idx → Scalar}

private theorem line_product (hS : 0 ≤ S) (h : Interior S φ)
    (hf : SobolevSlab S f) (hg : SobolevSlab S g) (he : Evolves S f g) (x : Vel) :
    (∫ t in Icc 0 S, f t x * dt φ t x + g t x * φ t x) = 0 := by
  have hc : Continuous (fun t => φ t x) :=
    h.smooth.continuous.comp (show Continuous (fun t : ℝ => (t,x)) by fun_prop)
  have hd : Continuous (fun t => dt φ t x) :=
    h.time.smooth.continuous.comp (show Continuous (fun t : ℝ => (t,x)) by fun_prop)
  suffices hh : ∀ t ∈ Ioo 0 S, HasDerivAt (fun r => f r x * φ r x)
      (f t x * dt φ t x + g t x * φ t x) t by
    have hp := integrated ((time_cont hf x).mul hc.continuousOn)
      (((time_cont hf x).mul hd.continuousOn).add ((time_cont hg x).mul hc.continuousOn))
      hh (right_mem_Icc.mpr hS)
    simp only [Pi.mul_apply,Pi.add_apply,h.outside (left_notMem_Ioo),h.outside (right_notMem_Ioo),
      mul_zero,sub_zero] at hp
    exact hp.symm
  · intro t ht
    rw [add_comm (f t x * dt φ t x)]
    exact ((he.deriv hg (Ioo_subset_Icc_self ht) x).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).mul (h.derivative t x)

/-- Test an integrated scalar equation against a moving spatial test. -/
theorem Interior.test_evolution (h : Interior S φ) (hS : 0 ≤ S)
    (hf : SobolevSlab S f) (hg : SobolevSlab S g) (he : Evolves S f g) :
    (∫ t in Icc 0 S, pair (f t) (dt φ t) + pair (g t) (φ t)) = 0 := by
  have hm : Integrable (Function.uncurry fun t x => f t x * dt φ t x + g t x * φ t x) (slab S) :=
    (h.time.product hS hf).add (h.product hS hg)
  refine Eq.trans ?_ ((integral_integral_swap hm).trans ?_)
  · refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    exact (integral_add ((h.time.slice t).integrable (hf.smooth t ht).continuous)
      ((h.slice t).integrable (hg.smooth t ht).continuous)).symm
  · simp only [line_product hS h hf hg he,integral_zero]

private theorem tested_momentum (hS : 0 ≤ S) (hv : Velocity S u)
    (he : ∀ i, Evolves S (component u i) (rate ν u i))
    (hw : ∀ i, Interior S (W i)) (hd : ∀ t, Solenoidal (fun i => W i t)) :
    (∫ t in Icc 0 S, pairing (value u t) (fun i => dt (W i) t) +
      action ν (value u t) (fun i => W i t)) = 0 := by
  let a := fun (i : Idx) t => pair (component u i t) (dt (W i) t) + pair (rate ν u i t) (W i t)
  have hi (i) (_ : i ∈ Finset.univ) : IntegrableOn (a i) (Icc 0 S) :=
    ((hw i).time.paired hS (hv.reg i)).add ((hw i).paired hS (hv.rate_reg ν i))
  have hz (i) : (∫ t in Icc 0 S, a i t) = 0 :=
    (hw i).test_evolution hS (hv.reg i) (hv.rate_reg ν i) (he i)
  refine Eq.trans ?_ ((integral_finsetSum _ hi).trans ?_)
  · refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp only [← rate_pairing hv ht ν (fun i => (hw i).slice t) (hd t),
      pairing,a,Finset.sum_add_distrib,value]
  · simp only [hz,Finset.sum_const_zero]

/-- All distributional tests follow from the integrated equation and
the divergence condition in the square-integrable pressure gauge. -/
theorem laws_of_evolves (hS : 0 ≤ S) (hv : Velocity S u)
    (he : ∀ i, Evolves S (component u i) (rate ν u i)) : Laws ν S u := by
  refine ⟨fun φ hφ => ?_,fun _ hw hd => tested_momentum hS hv he hw hd⟩
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have eq := div_pair (u := u) (t := t) (fun i => (hv.reg i).smooth t ht) (hφ.slice t)
  rw [show (∑ i, D i (value u t i)) = 0 from hv.div t ht] at eq
  simpa [pair] using eq

end WeakNS

/-- A classical solution obeys the velocity-only distributional equations
on every regular slab, with no restriction to separated tests. -/
theorem ClassicalFlow.distributionalFlow (h : ClassicalFlow ν T u) :
    DistributionalFlow ν T u :=
  ⟨h.velocity,h.compact,fun _ hS =>
    WeakNS.laws_of_evolves hS.1.le (Pressure.velocity h hS) (velocity_evolves h hS)⟩

end BoltzmannBlowup.Fluid
