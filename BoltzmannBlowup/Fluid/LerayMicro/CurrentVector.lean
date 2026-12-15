module

public import BoltzmannBlowup.Fluid.LerayMicro.CurrentSlab
public import BoltzmannBlowup.Fluid.LerayAveraging.Strong

/-!
# Strong convergence of the vector velocity

In Remark 4 (`sec:conclude`), we combine the three scalar acoustic
limits into the Euclidean norm of the velocity and pass from L² to
L¹ on every box of finite measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Physical

open Averaging LerayAveraging LerayEntropy Energy

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {U R C : ℝ}

/-- A vector-valued L² error tending to zero on a finite measure space
has vanishing L¹ norm. -/
theorem vanishing_l1 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : ℕ → X → Vel} (hi : ∀ n, MemLp (g n) 2 μ)
    (hs : Tendsto (fun n => ∫ x, ‖g n x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖g n x‖ ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨a,ha,he⟩ := small_multiple (μ.real univ) (half_pos hδ)
  have ht := hs.const_mul a⁻¹
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hu := ((hi n).integrable (by norm_num)).norm
  have hv := (((memLp_two_iff_integrable_sq_norm (hi n).aestronglyMeasurable).mp
    (hi n)).const_mul a⁻¹)
  have hw : Integrable (fun _ => a) μ := integrable_const _
  refine (integral_mono hu (hw.add hv) ?_).trans_lt ?_
  · intro x
    change ‖g n x‖ ≤ a + a⁻¹ * ‖g n x‖ ^ 2
    field_simp
    linarith only [sq_nonneg (a - ‖g n x‖),mul_nonneg ha.le (norm_nonneg (g n x))]
  · rw [integral_add' hw hv,integral_const,smul_eq_mul,integral_const_mul]
    linarith only [hn,he]

/-- Projected velocity error on a space-time box. -/
def projected (ε : ℝ) (G h : Gas) (z : ST) :=
  velocity (fluct ε G) z.1 z.2 - velocity h z.1 z.2

/-- Joint measurability of the velocity error on the original slab. -/
theorem projected_meas (hc : Convergence e F h q) (hF : LerayEntropy.Family e F C)
    (hU : 0 ≤ U) (R : ℝ) (n : ℕ) :
    AEStronglyMeasurable (projected (e n) (F n) h) (box U R) := by
  have hm := velocity_meas (control_extend hF n hU).meas
  refine (hm.sub hc.velocity_meas).aestronglyMeasurable.congr ?_
  have ht : ∀ᵐ z ∂box U R, z.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with z hz
  have he : fluct (e n) (extend U (F n)) z.1 = fluct (e n) (F n) z.1 := by
    funext x v
    rw [fluct,fluct,extend_eq _ hz]
  simp only [Pi.sub_apply,Function.uncurry,velocity,projected,he]

/-- Local strong convergence in the Euclidean L² norm. -/
theorem projected_limit (hc : Convergence e F h q) (hF : LerayEntropy.Family e F C)
    (hU : 0 < U) (hR : 0 < R) :
    (∀ n, MemLp (projected (e n) (F n) h) 2 (box U R)) ∧
    Tendsto (fun n => ∫ z, ‖projected (e n) (F n) h z‖ ^ 2 ∂box U R) atTop (𝓝 0) := by
  let d (i : Fin 3) (n : ℕ) (z : ST) :=
    (fieldComponent (velocity (fluct (e n) (F n))) i z - fieldComponent (velocity h) i z)^2
  have hp (i) := hc.velocity_strong hF hF.acoustic hU hR i
  have hi (n) (i) (_ : i ∈ Finset.univ) : Integrable (d i n) (box U R) := (hp i).1 n
  have he (n) (z : ST) : ‖projected (e n) (F n) h z‖ ^ 2 = ∑ i, d i n z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  constructor
  · intro n
    refine (memLp_two_iff_integrable_sq_norm (projected_meas hc hF hU.le R n)).mpr ?_
    simp_rw [he]
    exact integrable_finsetSum _ (hi n)
  · have ht (i) : Tendsto (fun n => ∫ z, d i n z ∂box U R) atTop (𝓝 0) := (hp i).2
    have hl := ((ht 0).add (ht 1)).add (ht 2)
    rw [zero_add,zero_add] at hl
    refine hl.congr (fun n => ?_)
    simp_rw [he]
    rw [integral_finsetSum _ (hi n),Fin.sum_univ_three]

end BoltzmannBlowup.Fluid.LerayMicro.Physical
