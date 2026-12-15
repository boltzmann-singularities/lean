module

public import BoltzmannBlowup.Fluid.Quotient.Rescaled
public import BoltzmannBlowup.Fluid.Current.Matching

/-!
# Strong convergence of the density gradient on rescaled balls

For `eq:rho` the free density already has a vanishing L³ derivative
in scaled coordinates. The remaining contribution is bounded by
the product of the focusing scale and the derivative error. This
proves `density_gradient`, the estimate used in the quotient rule for
`th:main` (iv).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Velocity

open Perturb

private theorem scaled_column {r : ℝ} {f : Vel → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Vel) (i : Fin 3) :
    scalarColumn i (fun y => f (r • y)) x = r * scalarColumn i f (r • x) := by
  have h := ((hf.differentiable (by simp) (r • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r))
  change fderiv ℝ (f ∘ fun z => r • z) x (axis i) = _
  rw [h.fderiv]
  simp [scalarColumn]

private theorem scaled_difference {s r : ℝ} {f g : Vel → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Vel) (i : Fin 3) :
    scalarColumn i (fun y => f (r • y)) x - s * scalarColumn i (fun y => g (r • y)) x =
      r * fderiv ℝ (f - s • g) (r • x) (axis i) := by
  have h₁ := hf.differentiable (by simp) (r • x)
  have h₂ := hg.differentiable (by simp) (r • x)
  rw [scaled_column hf, scaled_column hg, fderiv_sub h₁ (h₂.const_smul _),
    fderiv_const_smul h₂, sub_apply, smul_apply, smul_eq_mul]
  unfold scalarColumn
  ring

private theorem lp_linear {R : ℝ} {f g : Vel → ℝ} {a B : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hB : 0 ≤ B)
    (h : ∀ x, |f x - a * g x| ≤ B) :
    lp R 3 f ≤ B * lp R 3 (fun _ => (1 : ℝ)) + |a| * lp R 3 g := by
  have hs := hg.const_smul a
  have h₁ : lp R 3 (f - a • g) ≤ B * lp R 3 (fun _ => (1 : ℝ)) := by
    refine lp_dom (hf.sub hs) continuous_const hB (fun x _ => ?_) _
    simpa only [norm_one, mul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs] using h x
  have h₂ : lp R 3 (a • g) ≤ |a| * lp R 3 g := by
    refine lp_dom hs hg (abs_nonneg _) (fun x _ => ?_) _
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  have ht := lp_add (R := R) (show (1 : ℝ≥0∞) ≤ 3 by norm_num) (hf.sub hs) hs
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add h₁ h₂)

/-- Local L³ smallness transfers from a smooth free density to the
perturbed solution by the current comparison estimate. -/
theorem density_gradient_of_free {ε T : ℝ} {u : Field} {H F : Gas}
    (hT : 0 < T) (hs : ∀ t < T, ContDiff ℝ ∞ (rho H t))
    (hg : ∀ i : Fin 3, ∀ R : ℝ, Tendsto (fun t =>
      (eLpNorm (Pulse.rescaledDensityDerivative T H i t) 3
        (volume.restrict (Metric.ball 0 R))).toReal) (𝓝[<] T) (𝓝 0))
    (hc : Current.Output ε T u H F) (R : ℝ) (i : Fin 3) :
    Tendsto (fun t => lp R 3 (scalarColumn i (density T F t))) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨C, hC, he⟩ := hc.density
  have hp : Tendsto (fun t => lp R 3 (scalarColumn i (density T H t))) (𝓝[<] T) (𝓝 0) :=
    hg i R
  have h := (((density_cost T).mul_const C).mul_const
    (lp R 3 (fun _ => (1 : ℝ)))).add ((Current.leading_limit ε T).abs.mul hp)
  simp only [zero_mul, mul_zero, add_zero] at h
  refine squeeze_zero' (.of_forall fun _ => lp_nonneg ..) ?_ h
  filter_upwards [eventually_before hT] with t ht
  have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hts : 0 < timeScale T t := Gain.timeScale_pos ht.2.ne
  refine lp_linear (scalarColumn_cont (density_smooth (hc.smooth t ht) T) i)
    (scalarColumn_cont (density_smooth (hs t ht.2) T) i)
    (by positivity) (fun x => ?_)
  unfold density
  rw [scaled_difference (hc.smooth t ht) (hs t ht.2), abs_mul, abs_of_pos hr,
    mul_right_comm (ell T t)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he t ht _ i) hr.le

/-- The derivative of the rescaled density converges to zero in L³ on
each fixed ball. -/
theorem density_gradient {ε T δ : ℝ} {u : Field} {H F : Gas}
    (hT : 0 < T) (hh : Pulse.Output ε T u true δ H)
    (hc : Current.Output ε T u H F) (R : ℝ) (i : Fin 3) :
    Tendsto (fun t => lp R 3 (scalarColumn i (density T F t))) (𝓝[<] T) (𝓝 0) :=
  density_gradient_of_free hT hh.rho_smooth (fun j S => (hh.density_gradient rfl j S).2) hc R i

end BoltzmannBlowup.Fluid.Velocity
