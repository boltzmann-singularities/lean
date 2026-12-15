module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornLaw
public import BoltzmannBlowup.Fluid.Renormalized.Tests
public import BoltzmannBlowup.Fluid.Renormalized.Balance
public import BoltzmannBlowup.Fluid.Space.Sobolev

/-!
# The kinetic balance for static product tests

In the two limiting equations used for Remark 4 of `sec:conclude`,
time-independent spatial and velocity tests can be used on the entire
closed time interval. A smooth cutoff equal to one on a neighborhood
of the interval restores compact support in time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Pressure (D)

/-- Velocity-weighted directional derivative of a product test. -/
def streaming (ψ W : Vel → ℝ) (z : Phase) :=
  ∑ i, D i ψ z.1 * (z.2 i * W z.2)

/-- The endpoint integrand for a static product test. -/
def boundary (β : ℝ → ℝ) (F : Gas) (ψ W : Vel → ℝ) (t : ℝ) (z : Phase) :=
  Renormalized.normalized β F t z * (ψ z.1 * W z.2)

/-- The rate of change of the static pairing. -/
def change (ε : ℝ) (β γ : ℝ → ℝ) (F : Gas) (ψ W : Vel → ℝ) (t : ℝ) (z : Phase) :=
  Renormalized.normalized β F t z / ε * streaming ψ W z +
    (ε^2)⁻¹ * Renormalized.source γ F t z * (ψ z.1 * W z.2)

private def product (χ : ℝ → ℝ) (ψ W : Vel → ℝ) (z : ℝ × Phase) :=
  χ z.1 * (ψ z.2.1 * W z.2.2)

variable {ε U t : ℝ} {F : Gas} {ψ W : Vel → ℝ} {χ β γ : ℝ → ℝ}

private theorem test (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hs : Korn.Kernel ψ) (hw : Korn.Kernel W) :
    Renormalized.Test (product χ ψ W) := by
  have hp := hs.smooth
  have hq := hw.smooth
  refine ⟨ContDiff.of_le (n := ∞) ?_ (by simp),?_⟩
  · unfold product
    fun_prop
  refine HasCompactSupport.of_support_subset_isCompact
    (hk.isCompact.prod (hs.compact.isCompact.prod hw.compact.isCompact)) ?_
  intro z hz
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp
    (show χ z.1 * (ψ z.2.1 * W z.2.2) ≠ 0 from hz)
  obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp h₂
  exact ⟨subset_closure (Function.mem_support.mpr h₁),
    subset_closure (Function.mem_support.mpr h₃),subset_closure (Function.mem_support.mpr h₄)⟩

private theorem product_deriv (ht : χ =ᶠ[𝓝 t] 1)
    (hp : Renormalized.Test (product χ ψ W)) (hs : Korn.Kernel ψ) (ε : ℝ) (z : Phase) :
    Renormalized.transport ε (product χ ψ W) t z = ε⁻¹ * streaming ψ W z := by
  let y : Phase := (z.1 - (t/ε) • z.2,z.2)
  have hy : Renormalized.flight ε t y = z := by
    simp only [Renormalized.flight,y,freeX,sub_add_cancel,Prod.mk.eta]
  have hd := (hp.kinetic ε).derivative t y
  have hi := (hs.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (Renormalized.free_derivative ε t y)
  have hj : HasDerivAt
      (fun s => product χ ψ W (s,Renormalized.flight ε s y))
      (fderiv ℝ ψ (Renormalized.flight ε t y).1 (ε⁻¹ • y.2) * W y.2) t := by
    refine (hi.mul_const _).congr_of_eventuallyEq ?_
    filter_upwards [ht] with s hs'
    simp only [product,hs',Pi.one_apply,one_mul,Renormalized.flight,Function.comp_apply]
  have he := hd.unique hj
  rw [hy] at he
  rw [he,map_smul,smul_eq_mul,mul_assoc]
  have hx := congrArg (fderiv ℝ ψ z.1) (sum_axis z.2)
  rw [map_sum] at hx
  simp only [map_smul,smul_eq_mul] at hx
  change ε⁻¹ * (fderiv ℝ ψ z.1 z.2 * W z.2) = _
  rw [← hx, Finset.sum_mul]
  unfold streaming
  refine congrArg (ε⁻¹ * ·) <| Finset.sum_congr rfl fun i _ => ?_
  change z.2 i * D i ψ z.1 * W z.2 = _
  ring

/-- The transport equation in balance form for arbitrary static spatial and velocity
tests. The endpoint traces require no additional assumptions. -/
theorem static_balance (h : Renormalized ε 0 U F)
    (hb : Renormalized.Normalizer β γ) (hs : Korn.Kernel ψ) (hw : Korn.Kernel W) :
    Renormalized.Balance 0 U (boundary β F ψ W) (change ε β γ F ψ W) := by
  have hU := h.ordered
  let χ : ContDiffBump (0:ℝ) := ⟨U+1,U+2,by positivity,by linarith⟩
  have hp := test χ.contDiff χ.hasCompactSupport hs hw
  have ht (s : ℝ) (hs : s ∈ Icc 0 U) : s ∈ Metric.ball (0:ℝ) χ.rIn := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact hs.2.trans_lt (lt_add_one U)
  have ha (s : ℝ) (hs : s ∈ Icc 0 U) (z : Phase) :
      product χ ψ W (s,z) = ψ z.1 * W z.2 := by
    rw [product,χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (ht s hs)),one_mul]
  have hk : Renormalized.Balance 0 U
      (fun s z => Renormalized.normalized β F s z * product χ ψ W (s,z))
      (fun s z => Renormalized.normalized β F s z *
        Renormalized.transport ε (product χ ψ W) s z +
        (ε^2)⁻¹ * Renormalized.source γ F s z * product χ ψ W (s,z)) :=
    h.kinetic _ _ hb _ hp
  refine hk.congr (fun s h' => funext fun z => ?_) (fun s h' => funext fun z => ?_)
  · simp only [boundary,ha s h']
  · simp only [change,ha s h',product_deriv
      (χ.eventuallyEq_one_of_mem_ball (ht s h')) hp hs]
    rw [div_eq_mul_inv,mul_assoc]

end BoltzmannBlowup.Fluid.LerayEntropy
