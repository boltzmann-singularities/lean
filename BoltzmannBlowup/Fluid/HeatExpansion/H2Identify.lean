module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Cauchy
public import BoltzmannBlowup.Fluid.HeatExpansion.H2Velocity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Identification of the collision limit

The graph limit in §2 (`sec:regular`, `eq:approx`) represents the actual
velocity integral at almost every spatial point. `identify` takes a
common subsequence with strong velocity L² convergence at almost every
position and applies closedness of the velocity collision.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

variable {f g : Phase → ℝ} {F G : ℕ → Phase → ℝ} {U V W : Data}
  {hF : ∀ n, Core (F n)} {hG : ∀ n, Core (G n)}

/-- Convergence of the squared phase error in any component. -/
theorem phase_limit (h : Tendsto (fun n => graph (hF n)) atTop (𝓝 U)) (i : Index)
    (he : U i =ᵐ[phaseVolume] f) :
    Tendsto (fun n => ∫ z, (slot i.val (F n) z - f z) ^ 2 ∂phaseVolume) atTop (𝓝 0) := by
  have hi := tendsto_component h i
  have ht := (hi.sub (tendsto_const_nhds (x := U i))).norm.pow 2
  rw [sub_self,norm_zero,show (0:ℝ)^2 = 0 by norm_num] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hm := (Lp.memLp _).ae_eq he
  have he' : U i = hm.toLp f :=
    Lp.ext (he.trans hm.coeFn_toLp.symm)
  change ‖((hF n).derivative i.val).mem.toLp _ - U i‖ ^ 2 = _
  rw [he',← MemLp.toLp_sub,LerayEntropy.norm_square]
  rfl

private theorem slice_limit (h : Tendsto (fun n => graph (hF n)) atTop (𝓝 U))
    (he : U base =ᵐ[phaseVolume] f) :
    TendstoInMeasure volume (fun n x => gap (atX (F n) x) (atX f x)) atTop 0 := by
  let a (n : ℕ) := sliceEnergy (F n-f)
  have hq (n : ℕ) : Integrable (fun z => (F n z-f z)^2) phaseVolume :=
    ((hF n).mem.sub ((Lp.memLp _).ae_eq he)).integrable_sq
  have ha (n : ℕ) : Integrable (a n) := (hq n).integral_prod_left
  have hn (n : ℕ) (x : Vel) : 0 ≤ a n x := integral_nonneg fun _ => sq_nonneg _
  have ht : Tendsto (fun n => (ha n).toL1 (a n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (phase_limit h base he).congr' (Eventually.of_forall fun n => ?_)
    change (∫ z, (F n z - f z)^2 ∂phaseVolume) = ‖(ha n).toL1 (a n)‖
    rw [Integrable.norm_toL1_eq_lintegral_eNorm,← integral_norm_eq_lintegral_eNorm
      (ha n).aestronglyMeasurable,integral_prod _ (hq n)]
    simp_rw [Real.norm_of_nonneg (hn _ _)]
    rfl
  exact ((tendstoInMeasure_of_tendsto_Lp ht).congr_left
    (fun n => (ha n).coeFn_toL1)).congr_right (Lp.coeFn_zero _ _ _)

/-- The graph limit obtained from colliding approximants has the desired
zeroth component as a phase-space L² equivalence class. -/
theorem identify (hu : Represents f U) (hv : Represents g V)
    (hf : Tendsto (fun n => graph (hF n)) atTop (𝓝 U))
    (hg : Tendsto (fun n => graph (hG n)) atTop (𝓝 V))
    (hw : Tendsto (fun n => graph ((hF n).collide (hG n))) atTop (𝓝 W)) :
    W base =ᵐ[phaseVolume] collision f g := by
  obtain ⟨σ,hσ,hu'⟩ := (slice_limit hf hu.base_eq).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,hv'⟩ := ((slice_limit hg hv.base_eq).comp
    hσ.tendsto_atTop).exists_seq_tendsto_ae
  have hm := (Lp.stronglyMeasurable (W base)).measurable
  have hq := SquareBound.of_int hm (Lp.memLp (W base)).integrable_sq
  obtain ⟨ρ,hρ,hw'⟩ := ((slice_limit hw EventuallyEq.rfl).comp
    (hσ.tendsto_atTop.comp hτ.tendsto_atTop)).exists_seq_tendsto_ae
  rw [EventuallyEq,Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm
    (measurable_collision hu.measurable hv.measurable))]
  filter_upwards [hu.square.atX_ae,hv.square.atX_ae,hq.atX_ae,hu',hv',hw'] with
    x hx hy hz ax ay az
  exact (velocity_closed (fun n => (hF (σ (τ (ρ n)))).velocity x)
    (fun n => (hG (σ (τ (ρ n)))).velocity x) hx hy hz
    (ax.comp (hτ.tendsto_atTop.comp hρ.tendsto_atTop)) (ay.comp hρ.tendsto_atTop) az).symm

end BoltzmannBlowup.Fluid.H2
