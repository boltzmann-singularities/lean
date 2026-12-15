module

public import BoltzmannBlowup.Fluid.Quotient.Limits

/-!
# Multiplying a bounded current by the density correction

The quotient in `th:main` (iv) differs from the rescaled current by
a scalar multiple of it. Uniform convergence of this scalar and
local L³ convergence of its gradient are enough, by the local
L⁶ bounds coming from `eq:match`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Velocity

/-- A derivative of a scalar field along a coordinate axis. -/
def scalarColumn (i : Fin 3) (f : Vel → ℝ) (x : Vel) : ℝ := fderiv ℝ f x (axis i)

/-- Continuity of the spatial partial derivatives. -/
theorem scalarColumn_cont {f : Vel → ℝ} (h : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (scalarColumn i f) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Product rule for a spatial derivative column. -/
theorem column_smul {g : Vel → ℝ} {u : Vel → Vel} (hg : ContDiff ℝ 1 g)
    (hu : MemX u) (i : Fin 3) :
    spatialDerivative i (g • u) = g • spatialDerivative i u + scalarColumn i g • u := by
  funext x
  rw [spatialDerivative, fderiv_smul (hg.differentiable (by simp) x)
    (hu.differentiable x)]
  rfl

/-- A C¹ scalar error vanishing locally uniformly with vanishing local L³ gradient. -/
structure ScalarError (T : ℝ) (g : ℝ → Vel → ℝ) : Prop where
  /-- Regularity prior to focusing. -/
  smooth : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (g t)
  /-- Locally uniform convergence to zero. -/
  uniform : ∀ R > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, ∀ x,
    ‖x‖ ≤ R → |g t x| ≤ η
  /-- Local L³ convergence of the derivatives. -/
  gradient : ∀ R > (0 : ℝ), ∀ i, Tendsto (fun t => lp R 3 (scalarColumn i (g t))) (𝓝[<] T) (𝓝 0)

namespace ScalarError

variable {T D R : ℝ} {g : ℝ → Vel → ℝ} {u : Field}

private theorem differentiated_factor (hg : ScalarError T g)
    (hT : 0 < T) (hu : ∀ t ∈ Ico 0 T, MemX (u t))
    (hb : ∀ᶠ t in 𝓝[<] T, xNorm (u t) ≤ D) (hR : 0 < R) (i : Fin 3) :
    Tendsto (fun t => lp R 2 (scalarColumn i (g t) • u t)) (𝓝[<] T) (𝓝 0) := by
  have h := (hg.gradient R hR i).mul_const D
  rw [zero_mul] at h
  refine squeeze_zero' (.of_forall fun _ => lp_nonneg ..) ?_ h
  filter_upwards [eventually_before hT, hb] with t ht h'
  exact (lp_holder (scalarColumn_cont (hg.smooth t ht) i) (hu t ht).1.continuous).trans
    (mul_le_mul_of_nonneg_left ((lp_six_x (hu t ht) R).trans h') (lp_nonneg ..))

/-- Applying the correction to any X-bounded current gives an error tending to
zero in local H¹. -/
theorem multiply (hg : ScalarError T g) (hT : 0 < T)
    (hu : ∀ t ∈ Ico 0 T, MemX (u t)) (hD : 0 < D)
    (hb : ∀ᶠ t in 𝓝[<] T, xNorm (u t) ≤ D) :
    LocalH1 T (fun t => g t • u t) := by
  have hs (t : ℝ) (ht : t ∈ Ico 0 T) : ContDiff ℝ 1 (u t) :=
    (hu t ht).1.of_le (by simp)
  refine localH1_mk (fun t ht => (hg.smooth t ht).smul (hs t ht)) ?_ ?_
  · intro R hR
    let K := lp R 3 (fun _ => (1 : ℝ))
    have hK : 0 ≤ K := lp_nonneg ..
    have hb' : ∀ᶠ t in 𝓝[<] T, lp R 2 (u t) ≤ K * D + 1 := by
      filter_upwards [eventually_before hT, hb] with t ht h
      exact ((lp_two_x (hu t ht) R).trans (mul_le_mul_of_nonneg_left h hK)).trans
        (le_add_of_nonneg_right zero_le_one)
    exact factor_limit hT (by positivity : 0 < K * D + 1)
      (fun t ht => (hs t ht).continuous) (fun t ht => (hg.smooth t ht).continuous)
      hb' (hg.uniform R hR)
  · intro R hR i
    have hb' : ∀ᶠ t in 𝓝[<] T, lp R 2 (spatialDerivative i (u t)) ≤ D := by
      filter_upwards [eventually_before hT, hb] with t ht h using
        (lp_column_x (hu t ht) R i).trans h
    have h₁ := factor_limit (u := fun t => spatialDerivative i (u t)) (g := g)
      hT hD (fun t ht => column_cont (hs t ht) i)
      (fun t ht => (hg.smooth t ht).continuous) hb' (hg.uniform R hR)
    have h₂ := hg.differentiated_factor hT hu hb hR i
    have h := sum_limit (f := fun t => g t • spatialDerivative i (u t))
      (g := fun t => scalarColumn i (g t) • u t) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hT
      (fun t ht => (hg.smooth t ht).continuous.smul (column_cont (hs t ht) i))
      (fun t ht => (scalarColumn_cont (hg.smooth t ht) i).smul (hs t ht).continuous) h₁ h₂
    refine h.congr' ?_
    filter_upwards [eventually_before hT] with t ht
    rw [column_smul (hg.smooth t ht) (hu t ht)]

end ScalarError

end BoltzmannBlowup.Fluid.Velocity
