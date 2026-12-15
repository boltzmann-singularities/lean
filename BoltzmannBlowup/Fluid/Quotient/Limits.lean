module

public import BoltzmannBlowup.Fluid.Quotient.Local
public import BoltzmannBlowup.Fluid.Conclusion.Rate

/-!
# Convergence of the local velocity norms

The X limit in `eq:match` implies local H¹ convergence in the sense
of `th:main` (iv). We also record preservation of the zero limit
by addition and a criterion for multiplication by a uniformly small
factor on each ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Velocity

variable {T R : ℝ} {u v : Field}

/-- Continuity of a spatial derivative column. -/
theorem column_cont {f : Vel → Vel} (h : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (spatialDerivative i f) :=
  (h.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Membership in the local spaces is automatic for C¹ representatives. -/
theorem localH1_mk (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (u t))
    (hv : ∀ R > (0 : ℝ), Tendsto (fun t => lp R 2 (u t)) (𝓝[<] T) (𝓝 0))
    (hd : ∀ R > (0 : ℝ), ∀ i,
      Tendsto (fun t => lp R 2 (spatialDerivative i (u t))) (𝓝[<] T) (𝓝 0)) :
    LocalH1 T u := by
  intro R hR
  exact ⟨fun t ht => ⟨hs t ht, local_mem (hs t ht).continuous R 2,
    fun i => local_mem (column_cont (hs t ht) i) R 2⟩, hv R hR, hd R hR⟩

/-- A sum of two errors small in a local norm is small in the same norm. -/
theorem sum_limit {E : Type*} [NormedAddCommGroup E] {f g : ℝ → Vel → E}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hT : 0 < T)
    (hf : ∀ t ∈ Ico 0 T, Continuous (f t)) (hg : ∀ t ∈ Ico 0 T, Continuous (g t))
    (h₁ : Tendsto (fun t => lp R p (f t)) (𝓝[<] T) (𝓝 0))
    (h₂ : Tendsto (fun t => lp R p (g t)) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => lp R p (f t + g t)) (𝓝[<] T) (𝓝 0) := by
  have h := h₁.add h₂
  rw [zero_add] at h
  refine squeeze_zero' (.of_forall fun _ => lp_nonneg ..) ?_ h
  filter_upwards [eventually_before hT] with t ht using lp_add hp (hf t ht) (hg t ht)

/-- Local H¹ convergence to zero is stable under addition. -/
theorem localH1_add (hT : 0 < T) (hu : LocalH1 T u) (hv : LocalH1 T v) :
    LocalH1 T (fun t => u t + v t) := by
  have hs (t : ℝ) (ht : t ∈ Ico 0 T) := ((hu 1 zero_lt_one).1 t ht).1
  have hs' (t : ℝ) (ht : t ∈ Ico 0 T) := ((hv 1 zero_lt_one).1 t ht).1
  refine localH1_mk (fun t ht => (hs t ht).add (hs' t ht)) ?_ ?_
  · intro R hR
    exact sum_limit (by norm_num) hT (fun t ht => (hs t ht).continuous)
      (fun t ht => (hs' t ht).continuous) (hu R hR).2.1 (hv R hR).2.1
  · intro R hR i
    have h := sum_limit (R := R) (p := 2) (f := fun t => spatialDerivative i (u t))
      (g := fun t => spatialDerivative i (v t)) (by norm_num) hT
      (fun t ht => column_cont (hs t ht) i) (fun t ht => column_cont (hs' t ht) i)
      ((hu R hR).2.2 i) ((hv R hR).2.2 i)
    refine h.congr' ?_
    filter_upwards [eventually_before hT] with t ht
    rw [spatialDerivative_add i ((hs t ht).differentiable (by simp))
      ((hs' t ht).differentiable (by simp))]

/-- X convergence after rescaling implies convergence in local H¹. -/
theorem localH1_of_x (hT : 0 < T) (hu : ∀ t ∈ Ico 0 T, MemX (u t))
    (hx : Tendsto (fun t => xNorm (u t)) (𝓝[<] T) (𝓝 0)) : LocalH1 T u := by
  refine localH1_mk (fun t ht => (hu t ht).1.of_le (by simp)) ?_ ?_
  · intro R hR
    have hl := hx.const_mul (lp R 3 (fun _ => (1 : ℝ)))
    rw [mul_zero] at hl
    refine squeeze_zero' (.of_forall fun _ => lp_nonneg ..) ?_ hl
    filter_upwards [eventually_before hT] with t ht using lp_two_x (hu t ht) R
  · intro R hR i
    refine squeeze_zero' (.of_forall fun _ => lp_nonneg ..) ?_ hx
    filter_upwards [eventually_before hT] with t ht using lp_column_x (hu t ht) R i

/-- Multiplication by a uniformly small factor on a fixed ball. -/
theorem factor_limit {g : ℝ → Vel → ℝ} {D : ℝ} (hT : 0 < T) (hD : 0 < D)
    (hu : ∀ t ∈ Ico 0 T, Continuous (u t)) (hg : ∀ t ∈ Ico 0 T, Continuous (g t))
    (hb : ∀ᶠ t in 𝓝[<] T, lp R 2 (u t) ≤ D)
    (hs : ∀ η > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, ∀ x, ‖x‖ ≤ R → |g t x| ≤ η) :
    Tendsto (fun t => lp R 2 (g t • u t)) (𝓝[<] T) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have h : 0 < (η / 2) / D := by positivity
  filter_upwards [eventually_before hT, hb, hs _ h] with t ht hb' h'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lp_nonneg ..)]
  refine ((lp_factor (hu t ht) (hg t ht) h.le h' 2).trans
    (mul_le_mul_of_nonneg_left hb' h.le)).trans_lt ?_
  rw [div_mul_cancel₀ _ hD.ne']
  exact half_lt_self hη

end BoltzmannBlowup.Fluid.Velocity
