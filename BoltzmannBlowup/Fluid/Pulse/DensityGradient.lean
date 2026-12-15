module

public import BoltzmannBlowup.Fluid.Pulse.DensityLp

/-!
# The rescaled density gradient of the full pulse

In `sec:conclude` the bounded-density branch requires a vanishing
L³ norm on each spatial ball. Local stabilisation, Fatou's lemma and
the uniform estimates for long truncations give exactly this limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {S : Packets} {N : ℕ} {ε T t d : ℝ}

private theorem real_lp_partial {μ : Measure Vel} {f : ℕ → Vel → ℝ}
    (hf : ∀ k, MemLp (f k) 3 μ) (J : ℕ) :
    MemLp (∑ k ∈ Finset.range J, f k) 3 μ ∧
    (eLpNorm (∑ k ∈ Finset.range J, f k) 3 μ).toReal ≤
      ∑ k ∈ Finset.range J, (eLpNorm (f k) 3 μ).toReal := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    refine ⟨ih.1.add (hf J),le_trans ?_ (add_le_add_left ih.2 _)⟩
    rw [← ENNReal.toReal_add ih.1.eLpNorm_ne_top (hf J).eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ih.1.eLpNorm_ne_top,(hf J).eLpNorm_ne_top⟩) (eLpNorm_add_le (by norm_num))

/-- Spatial gradients in rescaled coordinates distribute over the finite pulse. -/
theorem ReadyFrom.density_gradient_cut (hN : ReadyFrom S N) (hε : 0 < ε)
    (T d : ℝ) (J : ℕ) (i : Fin 3) (t : ℝ) :
    rescaledDensityDerivative T (cut ε T S d N J) i t =
      ∑ k ∈ Finset.range J, rescaledDensityDerivative T (cell ε T S d (N+k)) i t := by
  have hd (k : ℕ) : Differentiable ℝ (fun y =>
      rho (cell ε T S d (N+k)) t (ell T t • y)) :=
    (((hN.add k).rho_cell_smooth hε T d t).comp
      (contDiff_const_smul (ell T t))).differentiable (by simp)
  funext x
  simp only [Finset.sum_apply,rescaledDensityDerivative,hN.rho_cut hε]
  rw [fderiv_fun_sum (A := fun k y => rho (cell ε T S d (N+k)) t (ell T t • y))
    (fun k _ => hd k x),sum_apply]

/-- The local gradients of the truncated pulses eventually equal the full gradient. -/
theorem eventually_gradient_cut (hε : 0 < ε) (ht : t < T)
    (S : Packets) (d : ℝ) (N : ℕ) (i : Fin 3) (x : Vel) : ∀ᶠ J in atTop,
      rescaledDensityDerivative T (cut ε T S d N J) i t x =
      rescaledDensityDerivative T (pulse ε T S d N) i t x := by
  filter_upwards [eventually_rho_cut hε ht S d N (ell T t • x)] with J hJ
  have he : (fun y => rho (cut ε T S d N J) t (ell T t • y)) =ᶠ[𝓝 x]
      (fun y => rho (pulse ε T S d N) t (ell T t • y)) :=
    hJ.comp_tendsto ((show Continuous (fun y : Vel => ell T t • y) by fun_prop).tendsto x)
  rw [rescaledDensityDerivative,rescaledDensityDerivative,he.fderiv_eq]

private theorem density_gradient_limit (hN : ReadyFrom S N) (hε : 0 < ε) (ht : t < T)
    (i : Fin 3) (R : ℝ) {C : ℝ} (hc : ∀ᶠ J in atTop,
      ∑ k ∈ Finset.range J, densityCost ε T S i R t (N+k) ≤ C) :
    MemLp (rescaledDensityDerivative T (pulse ε T S (densityPower true) N) i t) 3 (inside R) ∧
    (eLpNorm (rescaledDensityDerivative T (pulse ε T S (densityPower true) N) i t)
      3 (inside R)).toReal ≤ C := by
  obtain ⟨_,_,h⟩ := densityCost_rate
  let d := densityPower true
  let f := fun k => rescaledDensityDerivative T (cell ε T S d (N+k)) i t
  have hf (k : ℕ) : MemLp (f k) 3 (inside R) := (h (hN.add k) hε ht i R).1
  have hm := density_derivative_continuous (hN.rho_pulse_smooth hε d ht) T i
  refine lp_closed (f := fun J => ∑ k ∈ Finset.range J, f k)
    (fun J => (real_lp_partial hf J).1) hm.aestronglyMeasurable ?_ ?_
  · intro x
    refine EventuallyEq.tendsto ?_
    filter_upwards [eventually_gradient_cut hε ht S d N i x] with J hJ
    rw [hN.density_gradient_cut hε] at hJ
    exact hJ
  filter_upwards [hc] with J hJ
  exact (real_lp_partial hf J).2.trans hJ

/-- Local L³ finiteness for each earlier time, and convergence to zero. -/
theorem ReadyFrom.density_gradient (hN : ReadyFrom S N) (hε : 0 < ε)
    (T : ℝ) (i : Fin 3) (R : ℝ) :
    (∀ t < T, MemLp (rescaledDensityDerivative T (pulse ε T S (densityPower true) N) i t)
      3 (inside R)) ∧
    Tendsto (fun t => (eLpNorm
      (rescaledDensityDerivative T (pulse ε T S (densityPower true) N) i t)
        3 (inside R)).toReal) (𝓝[<] T) (𝓝 0) := by
  constructor
  · intro t ht
    obtain ⟨C,hC,h⟩ := densityCost_rate
    refine (density_gradient_limit hN hε ht i R (C := C * tail N) ?_).1
    refine Eventually.of_forall fun J => ?_
    refine (Finset.sum_le_sum fun k _ => (h (hN.add k) hε ht i R).2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rate_le_tail N J) hC
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [self_mem_nhdsWithin,hN.densityCost_small hε T i R (δ/2) (half_pos hδ)]
    with t ht hc
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (density_gradient_limit hN hε ht i R hc).2.trans_lt (half_lt_self hδ)

end BoltzmannBlowup.Fluid.Pulse
