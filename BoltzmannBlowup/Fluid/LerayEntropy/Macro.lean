module

public import BoltzmannBlowup.Fluid.LerayEntropy.Stress
public import BoltzmannBlowup.Fluid.LerayEntropy.Energy
public import BoltzmannBlowup.Fluid.LerayAveraging.Basic

/-!
# Macroscopic velocity and stress of the limit

We integrate the sharp projections over position and time in Remark 4
of `sec:conclude`. The velocity retains the square-root fluctuation
factor two. The collision stress is a symmetric traceless tensor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy Averaging LerayAveraging

/-- Fluid velocity of a square-root fluctuation. -/
def velocity (h : Gas) (t : ℝ) (x : Vel) : Vel := WithLp.toLp 2 (momentum (h t x))

/-- Space-time components of the collision stress. -/
def stressField (q : Rate) (i j : Fin 3) (z : ST) := flux (q z.1 z.2) i j

/-- Squared Frobenius norm of the matrix field. -/
def matrixSq (A : Fin 3 → Fin 3 → ST → ℝ) (z : ST) := ∑ i, ∑ j, A i j z ^ 2

/-- Components are bounded in square by the matrix norm squared. -/
theorem entry_sq_le (A : Fin 3 → Fin 3 → ST → ℝ) (i j : Fin 3) (z : ST) :
    A i j z ^ 2 ≤ matrixSq A z :=
  (Finset.single_le_sum (f := fun j => A i j z ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, A i j z ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Squared Frobenius norms of real matrix fields are nonnegative. -/
theorem matrixSq_nonneg (A : Fin 3 → Fin 3 → ST → ℝ) (z : ST) : 0 ≤ matrixSq A z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Component formula of the velocity. -/
theorem velocity_apply (h : Gas) (t : ℝ) (x : Vel) (i : Fin 3) :
    velocity h t x i = momentum (h t x) i := rfl

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {t U C E : ℝ}

/-- Measurability of the velocity obtained from the weak limit. -/
theorem Convergence.velocity_meas (hc : Convergence e F h q) :
    Measurable (Function.uncurry (velocity h)) := by
  refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
    (f := fun z : ST => momentum (h z.1 z.2)) (measurable_pi_iff.mpr fun i => ?_)
  have hh : Measurable (fun p : ST × Vel => h p.1.1 p.1.2 p.2) :=
    hc.hmeas.comp MeasurableEquiv.prodAssoc.measurable
  have hm : Measurable (fun p : ST × Vel => 2 * sqrtM p.2 * h p.1.1 p.1.2 p.2 * p.2 i) :=
    (((continuous_sqrtM.measurable.comp measurable_snd).const_mul 2).mul hh).mul
      (show Continuous (fun p : ST × Vel => p.2 i) by fun_prop).measurable
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of the collision-space stress jumps. -/
theorem stress_jump_meas (i j : Fin 3) :
    Measurable (Spectral.jump (stressMode i j)) := by
  have hm : Measurable (Spectral.sum (stressMode i j)) :=
    (((stress_continuous i j).comp continuous_fst).mul
      (continuous_sqrtM.comp continuous_snd)).measurable.add
      (((continuous_sqrtM.comp continuous_fst).mul
        ((stress_continuous i j).comp continuous_snd)).measurable)
  exact (hm.comp after_preserving.measurable).sub (hm.comp before_preserving.measurable)

/-- The limiting stress is jointly measurable. -/
theorem Convergence.stress_meas (hc : Convergence e F h q) (i j : Fin 3) :
    Measurable (stressField q i j) := by
  have hh : Measurable (fun p : ST × Pair => q p.1.1 p.1.2 p.2) :=
    hc.qmeas.comp MeasurableEquiv.prodAssoc.measurable
  exact (hh.mul ((stress_jump_meas i j).comp measurable_snd)).stronglyMeasurable
    |>.integral_prod_right'.measurable

/-- The norm of the limiting stress is measurable. -/
theorem Convergence.stress_sq_meas (hc : Convergence e F h q) :
    Measurable (matrixSq (stressField q)) :=
  Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _
    (fun j _ => (hc.stress_meas i j).pow_const _))

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X × Y → ℝ} {ψ : X → ℝ} {K : ℝ}

/-- Integrate any nonnegative quadratic moment bound over its base measure. -/
theorem integrate_projection (hf : MemLp f 2 (μ.prod ν)) (hm : Measurable f)
    (hψ : Measurable ψ) (hp : ∀ x, 0 ≤ ψ x)
    (hb : ∀ x, MemLp (fun y => f (x,y)) 2 ν → ψ x ≤ K * ∫ y, f (x,y)^2 ∂ν) :
    Integrable ψ μ ∧ (∫ x, ψ x ∂μ) ≤ K * ∫ z, f z ^ 2 ∂μ.prod ν := by
  have hi := hf.integrable_sq
  have he : ∀ᵐ x ∂μ, ψ x ≤ K * ∫ y, f (x,y)^2 ∂ν := by
    filter_upwards [hi.prod_right_ae] with x hx
    exact hb x ((memLp_two_iff_integrable_sq
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx)
  have hK := hi.integral_prod_left.const_mul K
  have hψi := hK.mono' hψ.aestronglyMeasurable (he.mono fun x hx => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp x)]
    exact hx)
  refine ⟨hψi,?_⟩
  rw [integral_prod _ hi,← integral_const_mul]
  exact integral_mono_ae hψi hK he

end

end BoltzmannBlowup.Fluid.LerayEntropy
