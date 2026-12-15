module

public import BoltzmannBlowup.Fluid.Moments.Control

/-!
# Integrable majorants in characteristic coordinates

The trace in `th:main` (i) requires a strong phase norm for the transport
calculation in `sec:perturbation`. In characteristic coordinates the
initial fluctuation and the time integral of the absolute source give a
single integrable majorant for the whole slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U B c D : ℝ} {F S : Gas}

/-- Evaluate a gas at the point reached by free transport from time zero. -/
def moving (ε : ℝ) (F : Gas) : Gas := fun s y v => F s (freeX ε s y v) v

/-- Moving coordinates preserve joint continuity on every time set. -/
theorem moving_joint {E : Set ℝ} (h : Mild.Joint E F) (ε : ℝ) : Mild.Joint E (moving ε F) :=
  ContinuousOn.comp h (f := fun p : ℝ × Phase => (p.1,freeX ε p.1 p.2.1 p.2.2,p.2.2))
    (by unfold freeX; fun_prop) (fun _ hz => ⟨hz.1,trivial⟩)

/-- The source shifted to initial positions is still admissible. -/
theorem moving_source (h : Mild.Source T U S) (ε : ℝ) : Mild.Source T U (moving ε S) := by
  obtain ⟨K,hK⟩ := h.bounded
  exact ⟨moving_joint h.joint ε, K, fun s hs x v => hK s hs _ v⟩

/-- A signed source with the scaling of the kinetic equation. -/
theorem signed_eq (ε : ℝ) (F : Gas) (t : ℝ) : Mild.signed ε F t =
    fun x v => (ε ^ 2)⁻¹ * collision (F t) (F t) x v := rfl

/-- The absolute characteristic source times the second moment weight. -/
def movingWeight (ε : ℝ) (F : Gas) (p : ℝ × Phase) :=
  phaseWeight 2 (moving ε (Mild.signed ε F) p.1) p.2

namespace Control

/-- The total absolute source is integrable also in moving coordinates. -/
theorem moving_int (h : Control ε T U B c D F) :
    Integrable (movingWeight ε F) ((volume.restrict (Icc 0 U)).prod (volume.prod volume)) := by
  obtain ⟨K,_,hK⟩ := h.source_bound
  obtain ⟨C,hC⟩ := Mild.kernel_bounds h.knudsen h.focus h.slab
  have hs := moving_source (hC.signed_source h.knudsen h.radius h.toSolution.weighted) ε
  refine (phase_bounds (j := 2) (source_meas hs)
    (((Gain.integrableOn_timeWeight T 0 U).const_mul K).const_mul |(ε ^ 2)⁻¹|) ?_).1
  filter_upwards [Mild.ae_regularTimes T U] with t ht
  exact ((hK t ht).scale ((ε ^ 2)⁻¹)).flight ε t

/-- A common majorant for the fluctuations in characteristic coordinates. -/
theorem majorant (h : Control ε T U B c D F) :
    ∃ m : Phase → ℝ, Integrable m (volume.prod volume) ∧ ∀ t ∈ Icc 0 U,
      ∀ᵐ z ∂volume.prod volume, phaseWeight 2 (moving ε F t - equilibrium) z ≤ m z := by
  have hi := h.moving_int
  have h₀ := (h.phase 0 ⟨le_rfl,h.endpoint⟩).integrable
  refine ⟨_,h₀.add hi.integral_prod_right, fun t ht => ?_⟩
  filter_upwards [hi.prod_left_ae] with z hz
  have hsub : (∫ s in Icc 0 t, movingWeight ε F (s,z)) ≤
      ∫ s in Icc 0 U, movingWeight ε F (s,z) :=
    setIntegral_mono_set hz (ae_of_all _ fun _ => phaseWeight_nonneg _ _ _)
      (ae_of_all _ (Icc_subset_Icc le_rfl ht.2))
  refine le_trans ?_ (add_le_add le_rfl hsub)
  let q (s : ℝ) := moving ε (Mild.signed ε F) s z.1 z.2
  have he : (moving ε F t - equilibrium) z.1 z.2 =
      (F 0 - equilibrium) z.1 z.2 + ∫ s in Icc 0 t, q s := by
    simp only [Pi.sub_apply, moving, h.mild t ht, q, Mild.signed]
    ring
  change phaseWeight 2 (moving ε F t - equilibrium) z ≤ phaseWeight 2 (F 0 - equilibrium) z +
    ∫ s in Icc 0 t, bracket z.2 ^ (2 : ℝ) * |q s|
  rw [phaseWeight, he, phaseWeight, integral_const_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add le_rfl abs_integral_le_integral_abs))
    (weight_pos _ _).le

/-- The weighted norm of the fluctuation is continuous. -/
theorem norm_continuous (h : Control ε T U B c D F) :
    ContinuousOn (fun t => phaseNorm 2 (F t - equilibrium)) (Icc 0 U) := by
  obtain ⟨m,hi,hm⟩ := h.majorant
  let W (s : ℝ) := phaseWeight 2 (moving ε F s - equilibrium)
  have he (s : ℝ) : phaseNorm 2 (F s - equilibrium) = ∫ z, W s z ∂volume.prod volume :=
    (integral_flight_shear (s / ε) (phaseWeight 2 (F s - equilibrium))).symm
  intro t ht
  unfold ContinuousWithinAt
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence m ?_ ?_ hi
    (ae_of_all _ fun z => ?_)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((h.phase s hs).flight ε s).integrable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hm s hs] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (phaseWeight_nonneg _ _ _)]
    exact hz
  · have hc := h.joint.line ε z.1 z.2 t ht
    exact ((hc.tendsto.sub_const (M z.2)).abs.const_mul (bracket z.2 ^ (2 : ℝ)))

end Control

end BoltzmannBlowup.Fluid.Moments
