module

public import BoltzmannBlowup.Fluid.LerayEntropy.ProbeError
public import BoltzmannBlowup.Fluid.LerayMicro.Fibre

/-!
# Endpoint and integrated errors in the leading equation

In Remark 4 of `sec:conclude`, normalized boundary values are
first order in the Knudsen number. The exact kinetic identity and
the velocity error estimate therefore force the leading equation
in the limit on every finite time slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

open LerayAveraging
open Pressure (D)

variable {t U C : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {ψ W : Vel → ℝ}
    {h : Gas} {q : Rate}

private theorem endpoint {ε a b d f : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (ha : |a| ≤ 4 * ε * (d * |f|)) :
    |a * b| ≤ 4 * ε * (f^2 + (d*b)^2) := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ?_
  have he : 4 * ε * (d * |f|) * |b| = 4 * ε * (|f| * |d*b|) := by
    rw [abs_mul,abs_of_pos hd]; ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
    (by rw [← mul_assoc]; simpa only [sq_abs] using two_mul_le_add_sq |f| |d*b|)

/-- Vanishing of the boundary at an arbitrary nonnegative time. -/
theorem boundary_zero (h : Family e F C) (ht : 0 ≤ t) (hs : Korn.Kernel ψ)
    (hw : Korn.Kernel W) :
    Tendsto (fun n => ∫ z, boundary beta (F n) ψ W t z ∂volume.prod volume)
      atTop (𝓝 0) := by
  let w (z : Phase) := ψ z.1 * weighted W z.2
  have hi : Integrable (fun z => w z ^ 2) (volume.prod volume) :=
    (tensor_mem hs.memLp (weighted_mem hw)).integrable_sq
  let K := C + ∫ z, w z ^ 2 ∂volume.prod volume
  refine squeeze_zero_norm (a := fun n => 4 * e n * K) (fun n => ?_)
    (by simpa only [mul_zero,zero_mul] using (h.small.const_mul 4).mul_const K)
  have he := h.positive n
  have hu := h.solution n t ht
  have hf := h.fluct_slice n ht
  have hb := (static_balance hu normalizer hs hw).boundary t ⟨ht,le_rfl⟩
  rw [Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans <|
    (integral_mono_ae hb.abs ((hf.int.add hi).const_mul (4*e n)) ?_).trans ?_
  · filter_upwards [hu.nonnegative t ⟨ht,le_rfl⟩] with z hz
    have h₁ := endpoint he (sqrtM_pos z.2)
      (b := ψ z.1 * W z.2) (endpoint_bound he hz)
    rw [mul_left_comm (sqrtM z.2) (ψ z.1)] at h₁
    exact h₁
  · simp only [Pi.add_apply,integral_const_mul,integral_add hf.int hi,K]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hf.le _) (by positivity)

/-- The leading integrand is integrable, and its integral can be decomposed into
directional probes and the collision probe. -/
theorem target_integral (hh : MemLp (flatten h) 2 (window volume U))
    (hq : MemLp (flatten q) 2 (window collisionVolume U))
    (hs : Korn.Kernel ψ) (hw : Korn.Kernel W) :
    Integrable (target h q ψ W) (slab U) ∧
    (∫ z, target h q ψ W z ∂slab U) =
      (∑ i, 2 * ∫ z, probe volume h (D i ψ) (transportTest W i) z ∂slab U) +
        -(1/2:ℝ) * ∫ z, probe collisionVolume q ψ (jumpTest W) z ∂slab U := by
  have hi (i) (_ : i ∈ Finset.univ) :
      Integrable (fun z => 2 * probe volume h (D i ψ) (transportTest W i) z) (slab U) :=
    (probe_integral hh (hs.derivative i).memLp (weighted_mem (hw.coord i))).1.const_mul _
  have hj := (probe_integral hq hs.memLp
    (Spectral.jump_memLp (weighted_mem hw))).1.const_mul (-(1/2:ℝ))
  refine ⟨(integrable_finsetSum _ hi).add hj,?_⟩
  unfold target jumpTest
  rw [integral_add (integrable_finsetSum _ hi) hj,integral_finsetSum _ hi]
  simp only [integral_const_mul]

/-- Vanishing integral of the leading term, using the two endpoint bounds. -/
theorem target_zero (h : Family e F C) (hU : 0 ≤ U)
    (hs : Korn.Kernel ψ) (hw : Korn.Kernel W) :
    Tendsto (fun n => ∫ z,
      target (fluct (e n) (F n)) (rate (e n) (F n)) ψ W z ∂slab U) atTop (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := target_error hs hw
  have hb := (boundary_zero h hU hs hw).sub (boundary_zero h le_rfl hs hw)
  rw [sub_zero] at hb
  let B (n : ℕ) := e n * ((4*e n+6) * C + 6 * (U*C))
  have hm : Tendsto (fun n => K * B n) atTop (𝓝 0) := by
    simpa only [B,zero_mul,mul_zero] using
      (h.small.mul (((h.small.const_mul 4).add_const 6).mul_const C |>.add_const
        (6 * (U*C)))).const_mul K
  suffices he : Tendsto
      (fun n => ((∫ z, boundary beta (F n) ψ W U z ∂volume.prod volume) -
        (∫ z, boundary beta (F n) ψ W 0 z ∂volume.prod volume)) -
        ∫ z, target (fluct (e n) (F n)) (rate (e n) (F n)) ψ W z ∂slab U)
      atTop (𝓝 0) by
    simpa only [sub_zero,sub_sub_cancel] using hb.sub he
  refine squeeze_zero_norm (fun n => ?_) hm
  have ha := static_balance (h.solution n U hU) normalizer hs hw
  have hc := cost_bound h n hU
  have hi := (target_integral (h.fluct_window n hU).1 (h.rate_window n hU).1 hs hw).1
  obtain ⟨hd,hd'⟩ := window_integral (μ := (volume : Measure Vel)) ha.rate
  have hi' := integral_prod _ ha.rate
  simp only [Function.uncurry_apply_pair] at hi'
  rw [Real.norm_eq_abs,ha.identity 0 ⟨le_rfl,hU⟩ U ⟨hU,le_rfl⟩ hU,← hi',← hd']
  refine (test_error hd hi (hc.1.const_mul K) ?_).trans ?_
  · filter_upwards [LerayMicro.fibre_ae h n hU] with z hz
    exact hk hz
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hc.2 hK

end BoltzmannBlowup.Fluid.LerayEntropy.Leading
