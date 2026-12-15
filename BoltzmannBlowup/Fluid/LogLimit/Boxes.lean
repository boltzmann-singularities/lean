module

public import BoltzmannBlowup.Fluid.LogLimit.Trajectory

/-!
# Integrating comparison costs over a box of initial phase points

For the comparison argument in Remark 4 (`sec:conclude`), we keep the
same velocity ball and enlarge the spatial ball by the maximal flight
length. The volume-preserving change of position gives the required
bound at every fixed time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global

namespace LogLimit

open Averaging

variable {ε a b U t R : ℝ} {f g : Vel → Vel → ℝ} {F G : Gas}

/-- A closed product of spatial and velocity balls. -/
def block (R V : ℝ) : Set Phase :=
  Metric.closedBall (0 : Vel) R ×ˢ Metric.closedBall 0 V

/-- Characterisation of the box. -/
theorem mem_block {R V : ℝ} {z : Phase} :
    z ∈ block R V ↔ ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ V := by simp [block]

/-- Compactness of every phase box. -/
theorem block_compact (R V : ℝ) : IsCompact (block R V) :=
  (isCompact_closedBall ..).prod (isCompact_closedBall ..)

/-- Enlarged spatial radius after free flight. -/
def radius (ε U R : ℝ) := R + (U/ε) * R

/-- Flight either forwards or backwards takes a phase box into the enlarged box. -/
theorem shear_mem {z : Phase} (hε : 0 < ε) (ht : |t| ≤ U) (hz : z ∈ block R R) :
    (freeX ε t z.1 z.2,z.2) ∈ block (radius ε U R) R := by
  obtain ⟨hx,hv⟩ := mem_block.mp hz
  refine mem_block.mpr ⟨(norm_add_le ..).trans (add_le_add hx ?_),hv⟩
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hε]
  exact mul_le_mul (div_le_div_of_nonneg_right ht hε.le) hv (norm_nonneg _) (by
    exact div_nonneg ((abs_nonneg _).trans ht) hε.le)

/-- The integral of a nonnegative function on a sheared box is controlled
by its integral on the enlarged phase box. -/
theorem shear_le {u : Phase → ℝ} (hε : 0 < ε) (ht : |t| ≤ U)
    (hc : Continuous u) (hn : ∀ z, 0 ≤ u z) (R : ℝ) :
    (∫ z in block R R, u (freeX ε t z.1 z.2,z.2) ∂volume.prod volume) ≤
      ∫ z in block (radius ε U R) R, u z ∂volume.prod volume := by
  refine ((measurePreserving_flight_shear (t/ε)).setIntegral_image_emb
    (flightShear _).measurableEmbedding u (block R R)).symm.trans_le ?_
  exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact (block_compact ..))
    (ae_of_all _ hn) (Eventually.of_forall fun _ hz =>
      let ⟨_,hy,he⟩ := hz
      he ▸ shear_mem hε ht hy)

/-- Express the comparison in time-then-phase order. -/
theorem comparison_cost (h : Capped.Solution ε a f F) (k : Capped.Solution ε b g G)
    (U L V : ℝ) :
    comparisonCost U L V a b F G =
      ∫ t in Icc 0 U, ∫ z in block L V, cost a b (F t z.1) (G t z.1) z.2
        ∂volume.prod volume := by
  have hb : Integrable (fun z : ℝ × Vel => costBall V a b (F z.1 z.2) (G z.1 z.2))
      (box U L) := by
    rw [box_eq]
    exact ((costBall_continuous h k V).mono (t := region U L)
      (fun _ hx => ⟨hx.1.1,trivial⟩)).integrableOn_compact (region_compact ..)
  rw [comparisonCost,integral_prod _ hb]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hi := ((cost_joint h k).phase ht.1).continuousOn.integrableOn_compact
    (μ := volume.prod volume) (block_compact L V)
  unfold IntegrableOn block at hi
  rw [← Measure.prod_restrict] at hi
  rw [block,← Measure.prod_restrict]
  exact (integral_prod _ hi).symm

/-- Integrability on a bounded cylinder for every continuous gas. -/
theorem cylinder {W : Gas} (hw : Mild.Joint (Icc 0 U) W) (R V : ℝ) :
    Integrable (fun z : ℝ × Phase => W z.1 z.2.1 z.2.2)
      ((volume.restrict (Icc 0 U)).prod ((volume.prod volume).restrict (block R V))) := by
  rw [Measure.prod_restrict]
  exact (ContinuousOn.mono hw (t := Icc 0 U ×ˢ block R V) (fun _ hz => ⟨hz.1,trivial⟩)).integrableOn_compact
    (isCompact_Icc.prod (block_compact ..))

/-- The total cost along trajectories in a phase box is bounded by
the comparison cost on a larger spatial ball. -/
theorem charge_integral (h : Capped.Solution ε a f F) (k : Capped.Solution ε b g G)
    (U R : ℝ) :
    IntegrableOn (charge ε U a b F G) (block R R) (volume.prod volume) ∧
    (∫ z in block R R, charge ε U a b F G z ∂volume.prod volume) ≤
      (ε^2)⁻¹ * comparisonCost U (radius ε U R) R a b F G := by
  let W : Gas := fun s x => cost a b (F s x) (G s x)
  have hw : Mild.Joint (Icc 0 U) W := (cost_joint h k).mono Icc_subset_Ici_self
  have hg : Mild.Joint (Icc 0 U) (fun s x v => W s (freeX ε s x v) v) :=
    Moments.moving_joint hw ε
  have ha := cylinder hg R R
  have hb := cylinder hw (radius ε U R) R
  refine ⟨ha.integral_prod_right.const_mul (ε^2)⁻¹,?_⟩
  simp only [charge,integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  rw [← integral_prod_symm _ ha,integral_prod _ ha, comparison_cost h k]
  refine integral_mono_ae ha.integral_prod_left hb.integral_prod_left ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact shear_le h.knudsen (show |t| ≤ U by rw [abs_of_nonneg ht.1]; exact ht.2)
    (hw.phase ht) (fun z => cost_nonneg (fun _ => (h.positive t ht.1 z.1 _).le)
      (fun _ => (k.positive t ht.1 z.1 _).le) a b z.2) R

end LogLimit
end BoltzmannBlowup.Fluid.Global
