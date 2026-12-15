module

public import BoltzmannBlowup.Fluid.GapEnergy.Trajectory
public import BoltzmannBlowup.Fluid.GapEnergy.Modes

/-!
# Velocity projection on the full weak derivative graph

Section `sec:regular` uses Π in X. We apply the integral projection to
each phase L² derivative class. The projection is symmetric and
contractive and commutes with taking spatial derivatives on the tensor
core, so it preserves the closed weak derivative graph.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

/-- The Gaussian projection acting fibrewise on phase L². -/
def phaseProject (u : Lp ℝ 2 phaseVolume) : Lp ℝ 2 phaseVolume :=
  (project_square (H2.phase_bound u)).memLp.toLp (project u)

/-- The phase projection is a contraction. -/
theorem phaseProject_norm (u : Lp ℝ 2 phaseVolume) : ‖phaseProject u‖^2 ≤ ‖u‖^2 := by
  rw [phaseProject,LerayEntropy.norm_square]
  exact (project_square (H2.phase_bound u)).le

/-- The phase projection is symmetric. -/
theorem phaseProject_symm (u v : Lp ℝ 2 phaseVolume) :
    ⟪phaseProject u,v⟫ = ⟪u,phaseProject v⟫ := by
  have hu := H2.phase_bound u
  have hv := H2.phase_bound v
  have h₁ := LerayEntropy.pairing (project_square hu).memLp (Lp.memLp v)
  have h₂ := LerayEntropy.pairing (project_square hv).memLp (Lp.memLp u)
  rw [Lp.toLp_coeFn] at h₁ h₂
  rw [real_inner_comm (phaseProject v),phaseProject,phaseProject,h₁,h₂,
    integral_prod _ ((project_square hu).mul hv),integral_prod _ ((project_square hv).mul hu)]
  refine integral_congr_ae ?_
  filter_upwards [hu.atX_ae,hv.atX_ae] with x hx hy
  change (∫ w, Spectral.P (atX u x) w * atX v x w) =
    ∫ w, Spectral.P (atX v x) w * atX u x w
  rw [Spectral.integral_P_mul _ hy.memLp,Spectral.integral_P_mul _ hx.memLp]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The projection acts by the displayed integral on any measurable
representative of the velocity class. -/
theorem phaseProject_ae {u : Lp ℝ 2 phaseVolume} {f : Phase → ℝ}
    (hf : Measurable f) (he : u =ᵐ[phaseVolume] f) : phaseProject u =ᵐ[phaseVolume] project f := by
  refine ((project_square (H2.phase_bound u)).memLp.coeFn_toLp).trans ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (project_measurable (Lp.stronglyMeasurable _).measurable) (project_measurable hf))).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  refine ae_of_all _ fun v => ?_
  unfold project Spectral.P atX
  refine Finset.sum_congr rfl fun i _ => congrArg (· * Spectral.basis i v) ?_
  exact integral_congr_ae (hx.mono fun w h => congrArg (Spectral.basis i w * ·) h)

/-- Apply the same phase projection to each of the thirteen weak
derivative slots. -/
def projectData : H2.Data →L[ℝ] H2.Data :=
  LinearMap.mkContinuous
    { toFun := fun U => WithLp.toLp 2 fun i => phaseProject (U i)
      map_add' := by
        intro u v
        refine PiLp.ext fun i => ext_inner_right ℝ fun w => ?_
        change ⟪phaseProject (u i + v i),w⟫ = ⟪phaseProject (u i) + phaseProject (v i),w⟫
        rw [phaseProject_symm,inner_add_left,inner_add_left,phaseProject_symm,phaseProject_symm]
      map_smul' := by
        intro a u
        refine PiLp.ext fun i => ext_inner_right ℝ fun w => ?_
        change ⟪phaseProject (a • u i),w⟫ = ⟪a • phaseProject (u i),w⟫
        rw [phaseProject_symm,real_inner_smul_left,real_inner_smul_left,phaseProject_symm] }
    1 fun U => by
      rw [one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ => phaseProject_norm (U i)

private theorem mode_P (q : Vel → ℝ) : H2.Mode (Spectral.P q) := by
  choose B _ hb using fun i : Fin 5 =>
    Expansion.weighted_bounded (Spectral.CollisionMode.basic i).growth
  refine ⟨Spectral.P_continuous _,Spectral.P_memLp _,∑ i,
    |∫ w, Spectral.basis i w * q w| * B i,fun v => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Spectral.basis_eq,Expansion.weighted,mul_comm] using hb i v

private theorem project_tensor (u q : Vel → ℝ) :
    project (fun z => u z.1 * q z.2) = fun z => u z.1 * Spectral.P q z.2 := by
  funext z
  simp only [project,Spectral.P,atX,mul_left_comm (Spectral.basis _ _) (u _),
    integral_const_mul,Finset.mul_sum,mul_assoc]

/-- Projecting all derivative slots preserves the closed graph of X. -/
theorem projection_mem : ∀ U ∈ H2.graphRange.topologicalClosure,
    projectData U ∈ H2.graphRange.topologicalClosure := by
  change H2.graphRange.topologicalClosure ≤ H2.graphRange.topologicalClosure.comap
    projectData.toLinearMap
  refine H2.graphRange.topologicalClosure_minimal ?_
    (H2.graphRange.isClosed_topologicalClosure.preimage projectData.continuous)
  rintro _ ⟨f,hf,rfl⟩
  change projectData (H2.graph hf) ∈ H2.graphRange.topologicalClosure
  induction hf with
  | @tensor u q hu hq =>
    have he : projectData (H2.graph (.tensor hu hq)) = H2.graph (.tensor hu (mode_P q)) := by
      refine PiLp.ext fun i => Lp.ext ?_
      have ha := phaseProject_ae ((H2.Core.tensor hu hq).derivative i.val).continuous.measurable
        (H2.graph_ae (.tensor hu hq) i)
      refine ha.trans ((EventuallyEq.of_eq ?_).trans
        (H2.graph_ae (.tensor hu (mode_P q)) i).symm)
      rw [H2.Core.slot_tensor hu,H2.Core.slot_tensor hu,project_tensor]
    rw [he]
    exact (H2.graph_represents _).mem
  | add hf hg ih₁ ih₂ =>
    rw [H2.graph_add hf hg,map_add]
    exact H2.graphRange.topologicalClosure.add_mem ih₁ ih₂

/-- The velocity projection as an operator on the closed H² graph. -/
def projector : H2.X →L[ℝ] H2.X := projectData.restrict projection_mem

/-- Every derivative slot of Πu is obtained by projecting that slot. -/
theorem projector_slot (u : H2.X) (i : H2.Index) :
    (projector u).val i =ᵐ[phaseVolume] project (u.val i) :=
  phaseProject_ae (Lp.stronglyMeasurable _).measurable EventuallyEq.rfl

/-- The operator on X is the velocity projection in each position fibre. -/
theorem projector_rep {f : Phase → ℝ} {u : H2.X} (hf : H2.Represents f u.val) :
    H2.Represents (project f) (projector u).val :=
  (H2.X.rep _).congr (project_measurable hf.measurable)
    (phaseProject_ae hf.measurable hf.base_eq)

/-- Symmetry persists in the full H² inner product. -/
theorem projector_symm (u v : H2.X) : ⟪projector u,v⟫ = ⟪u,projector v⟫ := by
  change ⟪projectData u.val,v.val⟫ = ⟪u.val,projectData v.val⟫
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => phaseProject_symm (u.val i) (v.val i)

end BoltzmannBlowup.Fluid.GapEnergy
