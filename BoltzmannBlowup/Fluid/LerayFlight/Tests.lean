module

public import BoltzmannBlowup.Fluid.Renormalized.Tests
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tests constant along characteristics on a closed time interval

In Remark 4 (`sec:conclude`), the time traces in the weak kinetic law
allow us to recover the characteristic identity at any two times. To
test it, transport a smooth compact phase function and apply an
auxiliary time cutoff which equals one on a neighbourhood of the slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

local notation "flow" => Renormalized.flight

variable {ε W t r : ℝ} {ψ : Phase → ℝ}

/-- Phase displacements compose by adding their time offsets. -/
theorem flight_add (ε s t : ℝ) (z : Phase) :
    flow ε s (flow ε t z) = flow ε (s+t) z := by
  simp only [Renormalized.flight,Mild.freeX_add]

/-- Zero displacement is the identity. -/
theorem flight_zero (ε : ℝ) (z : Phase) : flow ε 0 z = z := by
  simp only [Renormalized.flight,Mild.freeX_zero]

/-- Phase volume is unchanged by a free flight. -/
theorem preserve (ε t : ℝ) :
    MeasurePreserving (flow ε t) (volume.prod volume) (volume.prod volume) :=
  measurePreserving_flight_shear (t/ε)

/-- A compactly supported test transported from time t. -/
def pull (ε t : ℝ) (χ : ℝ → ℝ) (ψ : Phase → ℝ) (p : ℝ × Phase) :=
  χ p.1 * ψ (flow ε (t-p.1) p.2)

private theorem pull_test (ε t : ℝ) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (hψ : ContDiff ℝ ∞ ψ) (hp : HasCompactSupport ψ) :
    Renormalized.Test (pull ε t χ ψ) := by
  let f := fun p : ℝ × Phase => (p.1,flow ε (p.1-t) p.2)
  have hf : Continuous f := by unfold f Renormalized.flight freeX; fun_prop
  refine ⟨ContDiff.of_le (n := ∞) ?_ (by simp),?_⟩
  · unfold pull Renormalized.flight freeX
    fun_prop
  refine HasCompactSupport.of_support_subset_isCompact
    ((hk.isCompact.prod hp.isCompact).image hf) ?_
  intro p h
  have hm : χ p.1 * ψ (flow ε (t-p.1) p.2) ≠ 0 := h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hm
  refine ⟨(p.1,flow ε (t-p.1) p.2),
    ⟨subset_closure (Function.mem_support.mpr h₁),subset_closure (Function.mem_support.mpr h₂)⟩,?_⟩
  simp only [f,flight_add,sub_add_sub_cancel,sub_self,flight_zero]

private theorem pull_constant {χ : ℝ → ℝ} (hc : χ =ᶠ[𝓝 r] 1)
    (hp : Renormalized.Test (pull ε t χ ψ)) (z : Phase) :
    Renormalized.transport ε (pull ε t χ ψ) r z = 0 := by
  have hd := (hp.kinetic ε).derivative r (flow ε (-r) z)
  have he : HasDerivAt
      (fun s => pull ε t χ ψ (s,flow ε s (flow ε (-r) z))) 0 r := by
    refine (hasDerivAt_const r (ψ (flow ε (t-r) z))).congr_of_eventuallyEq ?_
    filter_upwards [hc] with s hs
    simp only [pull,hs,Pi.one_apply,one_mul,flight_add,show t-s+(s + -r) = t-r by ring]
  have h := hd.unique he
  simpa only [flight_add,add_neg_cancel,flight_zero] using h

/-- Existence of the free-transport test, including the vanishing
transport derivative at both endpoints. -/
theorem transported_test (ε t : ℝ) (hW : 0 ≤ W) (hψ : ContDiff ℝ ∞ ψ)
    (hp : HasCompactSupport ψ) :
    ∃ φ : ℝ × Phase → ℝ, Renormalized.Test φ ∧ ∀ r ∈ Icc 0 W, ∀ z,
      φ (r,flow ε (r-t) z) = ψ z ∧ Renormalized.transport ε φ r z = 0 := by
  let χ : ContDiffBump (0:ℝ) := ⟨W+1,W+2,by positivity,by linarith⟩
  have hφ := pull_test ε t χ.contDiff χ.hasCompactSupport hψ hp
  refine ⟨_,hφ,fun r hr z => ?_⟩
  have hc : r ∈ Metric.ball (0:ℝ) χ.rIn := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hr.1]
    exact hr.2.trans_lt (lt_add_one W)
  refine ⟨?_,pull_constant (χ.eventuallyEq_one_of_mem_ball hc) hφ z⟩
  simp only [pull,χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hc),one_mul,
    flight_add,sub_add_sub_cancel,sub_self,flight_zero]

end BoltzmannBlowup.Fluid.LerayFlight
