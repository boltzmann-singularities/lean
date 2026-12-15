module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Evolution

/-!
# Spatially continuous velocity representatives

For §2 (`sec:regular`, `eq:approx`) the H² control yields continuity
with values in L² of velocity. On the tensor core this is immediate,
and the scalar Sobolev estimate makes convergence of graphs uniform
in the spatial variable. `Represents.continuous_slices` identifies the
limit with the prescribed measurable representative almost everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- The velocity Hilbert space with Lebesgue measure. -/
abbrev Velocity := Lp ℝ 2 (volume : Measure Vel)

/-- Nonnegativity of the Sobolev constant. -/
theorem pointConstant_nonneg : 0 ≤ pointConstant := sq_nonneg _

namespace Core

variable {f g : Phase → ℝ}

/-- The spatially continuous field of velocity classes for a core element. -/
def view (hf : Core f) (x : Vel) : Velocity :=
  (hf.velocity x).mem.toLp (atX f x)

/-- Slices recover their original representative almost everywhere in velocity. -/
theorem view_ae (hf : Core f) (x : Vel) : hf.view x =ᵐ[volume] atX f x :=
  (hf.velocity x).mem.coeFn_toLp

/-- Continuity on the tensor core. -/
theorem view_continuous (hf : Core f) : Continuous hf.view := by
  induction hf with
  | @tensor u q hu hq =>
    apply (hu.smooth.continuous.smul
      (continuous_const (y := hq.mem.toLp q))).congr
    exact fun x => (MemLp.toLp_const_smul (u x) hq.mem).symm
  | add hf hg h₁ h₂ =>
    apply (h₁.add h₂).congr
    exact fun x => (MemLp.toLp_add (hf.velocity x).mem (hg.velocity x).mem).symm

/-- The velocity class is bounded independently of the position. -/
theorem view_norm (hf : Core f) (x : Vel) :
    ‖hf.view x‖ ≤ Real.sqrt pointConstant * ‖graph hf‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt pointConstant_nonneg,graph_norm,view,LerayEntropy.norm_square]
  exact (hf.slice x).le

/-- Pointwise distance is controlled by the distance of graphs. -/
theorem view_dist (hf : Core f) (hg : Core g) (x : Vel) :
    dist (hf.view x) (hg.view x) ≤ Real.sqrt pointConstant * dist (graph hf) (graph hg) := by
  rw [dist_eq_norm,dist_eq_norm,← graph_sub,view,view,← MemLp.toLp_sub]
  exact (hf.sub hg).view_norm x

end Core

variable {f : Phase → ℝ} {U : Data} {F : ℕ → Phase → ℝ} {hF : ∀ n, Core (F n)}

private theorem view_limit (h : Tendsto (fun n => graph (hF n)) atTop (𝓝 U)) :
    ∃ g : Vel → Velocity, Continuous g ∧
      (∀ x, ‖g x‖ ≤ Real.sqrt pointConstant * ‖U‖) ∧
      ∀ x, Tendsto (fun n => (hF n).view x) atTop (𝓝 (g x)) := by
  have hc (x : Vel) : CauchySeq (fun n => (hF n).view x) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg) (fun _ => Core.view_dist _ _ x) ?_
    simpa only [mul_zero] using
      (cauchySeq_iff_tendsto_dist_atTop_0.mp h.cauchySeq).const_mul (Real.sqrt pointConstant)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  have hi : TendstoUniformly (fun n => (hF n).view) g atTop := by
    have ht := (h.dist (tendsto_const_nhds (x := U))).const_mul (Real.sqrt pointConstant)
    rw [dist_self,mul_zero] at ht
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_comm]
    refine lt_of_le_of_lt ?_ hn
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (hg x))
      ((tendsto_const_nhds.dist h).const_mul _) fun m => (hF n).view_dist (hF m) x
  exact ⟨g,hi.continuous (Frequently.of_forall fun n => (hF n).view_continuous),
    fun x => le_of_tendsto_of_tendsto' (hg x).norm (h.norm.const_mul _) fun n =>
      (hF n).view_norm x,hg⟩

/-- The velocity-valued Sobolev embedding into bounded continuous fields. -/
theorem Represents.continuous_slices (hf : Represents f U) :
    ∃ g : Vel → Velocity, Continuous g ∧
      (∀ x, ‖g x‖ ≤ Real.sqrt pointConstant * ‖U‖) ∧
      ∀ᵐ x, g x =ᵐ[volume] atX f x := by
  obtain ⟨F,hF,ht⟩ := hf.approximable
  obtain ⟨g,hg,hb,hl⟩ := view_limit ht
  refine ⟨g,hg,hb,?_⟩
  have hh : TendstoInMeasure phaseVolume F atTop f :=
    ((tendstoInMeasure_of_tendsto_Lp (tendsto_component ht base)).congr_left
      (fun n => graph_ae (hF n) base)).congr_right hf.base_eq
  obtain ⟨σ,hσ,ha⟩ := hh.exists_seq_tendsto_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with x hx
  have he : TendstoInMeasure volume (fun n => atX (F (σ n)) x) atTop (g x) :=
    (tendstoInMeasure_of_tendsto_Lp ((hl x).comp hσ.tendsto_atTop)).congr_left
      (fun n => (hF (σ n)).view_ae x)
  obtain ⟨τ,hτ,hd⟩ := he.exists_seq_tendsto_ae
  filter_upwards [hd,hx] with v hv hv'
  exact tendsto_nhds_unique hv (hv'.comp hτ.tendsto_atTop)

end BoltzmannBlowup.Fluid.H2
