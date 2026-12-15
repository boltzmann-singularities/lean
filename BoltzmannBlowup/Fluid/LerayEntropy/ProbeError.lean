module

public import BoltzmannBlowup.Fluid.LerayEntropy.SpaceTime
public import BoltzmannBlowup.Fluid.LerayEntropy.TestError

/-!
# A common bound for transport and collision errors

In Remark 4 of `sec:conclude`, the normalized weak equation on
a compact velocity test approximates the linear identity up to a
uniformly integrable multiple of the Knudsen number.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

open Pressure (D)

/-- Velocity-weighted test for one direction of transport. -/
def transportTest (W : Vel → ℝ) (i : Fin 3) := weighted (fun v => v i * W v)

/-- Jump test for the collision source. -/
def jumpTest (W : Vel → ℝ) := Spectral.jump (weighted W)

/-- Leading term after velocity integration. -/
def target (h : Gas) (q : Rate) (ψ W : Vel → ℝ) (z : ST) :=
  (∑ i, 2 * probe volume h (D i ψ) (transportTest W i) z) +
    -(1/2:ℝ) * probe collisionVolume q ψ (jumpTest W) z

/-- Scaled entropy and production on space-time. -/
def cost (ε : ℝ) (F : Gas) (z : ST) :=
  budget ε (fluct ε F z.1 z.2) (rate ε F z.1 z.2)

variable {ε t U C : ℝ} {F : Gas} {x : Vel} {ψ W : Vel → ℝ}

private theorem multiplies {a b c r A B : ℝ} (ha : |a| ≤ A) (hd : |b - c| ≤ B * r) :
    |a*b - a*c| ≤ A*B * r := by
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The total pointwise error for one pair of compact tests. -/
theorem target_error (hs : Korn.Kernel ψ) (hw : Korn.Kernel W) :
    ∃ K ≥ (0:ℝ), ∀ {ε F t x}, Fiber ε F t x →
      |(∫ v, change ε beta gamma F ψ W t (x,v)) -
          target (fluct ε F) (rate ε F) ψ W (t,x)| ≤ K * cost ε F (t,x) := by
  obtain ⟨A,hA,ha⟩ := hs.bound_abs
  obtain ⟨B,hB,hb⟩ := hw.bound_abs
  choose a ha' hu using fun i => (hs.derivative i).bound_abs
  choose b hb' hv using fun i => (hw.coord i).bound_abs
  refine ⟨(∑ i, a i*b i) + A*B,add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (ha' i).le (hb' i).le)
    (mul_nonneg hA.le hB.le),?_⟩
  intro ε F t x h
  rw [h.integrated normalizer beta_meas gamma_meas ψ hw, target, add_sub_add_comm,
    ← Finset.sum_sub_distrib,add_mul,Finset.sum_mul]
  refine (abs_add_le ..).trans <| add_le_add
    ((Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun i _ => ?_) ?_
  · simp only [probe,transportTest,mul_left_comm (2:ℝ)]
    exact multiplies (hu i x) (h.transport_error (hw.coord i) (hv i))
  · simp only [probe,jumpTest,mul_left_comm (-(1/2:ℝ))]
    exact multiplies (ha x) (h.source_error hw hb)

/-- The cost is integrable and has an explicit vanishing upper bound. -/
theorem cost_bound {e : ℕ → ℝ} {G : ℕ → Gas}
    (h : Family e G C) (n : ℕ) (hU : 0 ≤ U) :
    Integrable (cost (e n) (G n)) (LerayAveraging.slab U) ∧
    (∫ z, cost (e n) (G n) z ∂LerayAveraging.slab U) ≤
      e n * ((4*e n+6) * C + 6 * (U*C)) := by
  obtain ⟨hp,hp'⟩ := h.rate_window n hU
  obtain ⟨hd,hd'⟩ := h.fluct_window n hU
  obtain ⟨ha,h₁⟩ := window_integral hp.integrable_sq
  obtain ⟨hb,h₂⟩ := window_integral hd.integrable_sq
  simp only [flatten] at ha hb h₁ h₂
  have he := h.positive n
  refine ⟨((ha.const_mul _).add (hb.const_mul _)).const_mul _,?_⟩
  unfold cost budget
  rw [integral_const_mul,integral_add (ha.const_mul _) (hb.const_mul _),
    integral_const_mul,integral_const_mul,h₁,h₂]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hp' (by positivity))
    (mul_le_mul_of_nonneg_left hd' (by norm_num))) he.le

end BoltzmannBlowup.Fluid.LerayEntropy.Leading
