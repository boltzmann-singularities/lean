module

public import BoltzmannBlowup.Fluid.Current.Output
public import BoltzmannBlowup.Fluid.Classical.Integral

/-!
# Smooth velocity moments from local bounds

At fixed time before the focus (`sec:conclude`, `eq:match`), a local
integrable bound on the phase derivatives with two velocity moments
gives smoothness of the mass and current. The same criterion applies
to functions of locally bounded velocity support. Main statements
`Slice.dominated` and `pulse_slice`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

variable {ε T t : ℝ} {F : Gas}

/-- Local integrable bounds on each phase jet with two moments. -/
structure Slice (F : Gas) (t : ℝ) : Prop where
  /-- Smoothness in phase space. -/
  phase : ContDiff ℝ ∞ (Function.uncurry (F t))
  /-- Integrability uniform over each bounded set of positions. -/
  moments : ∀ (m : ℕ) (R : ℝ), ∃ b : Vel → ℝ, Integrable b ∧ ∀ x v,
    ‖x‖ ≤ R → bracket v ^ 2 * ‖Classical.jet m F t (x,v)‖ ≤ b v

/-- The local bounds in the classical regularity theorem give the required slices. -/
theorem classical_slice (h : Classical.Regularity ε T F) (ht : t ∈ Ico 0 T) :
    Slice F t := by
  refine ⟨h.phase t ht, fun m R => ?_⟩
  obtain ⟨b, hb, he⟩ := h.moments m t ht R
  exact ⟨b, hb, he t ⟨ht.1, le_rfl⟩⟩

/-- Smooth phase slices with locally bounded velocity support obey all
differentiation and moment bounds, for finite and infinite packets. -/
theorem slice_of_support (hs : ContDiff ℝ ∞ (Function.uncurry (F t)))
    (hv : ∀ R : ℝ, ∃ L : ℝ, ∀ x v : Vel, ‖x‖ ≤ R → L ≤ ‖v‖ → F t x v = 0) :
    Slice F t := by
  refine ⟨hs, fun m R => ?_⟩
  obtain ⟨L, hL⟩ := hv (R+1)
  let K := Metric.closedBall (0 : Vel) R ×ˢ Metric.closedBall (0 : Vel) L
  have hc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hg : Continuous (fun z : Phase => bracket z.2 ^ 2 * ‖Classical.jet m F t z‖) :=
    ((bracket_contDiff.continuous.comp continuous_snd).pow 2).mul
      (hs.continuous_iteratedFDeriv (m := m) (by simp)).norm
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨(Metric.closedBall (0 : Vel) L).indicator (fun _ => C),
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top), fun x v hx => ?_⟩
  by_cases hv : v ∈ Metric.closedBall (0 : Vel) L
  · rw [indicator_of_mem hv]
    exact (le_abs_self _).trans (hC (x,v)
      ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hx, hv⟩)
  · rw [indicator_of_notMem hv]
    have hv' : L < ‖v‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hv
    have he : Function.uncurry (F t) =ᶠ[𝓝 (x,v)] 0 := by
      have h₁ := (continuous_fst.norm.continuousAt (x := (x,v))).eventually
        (gt_mem_nhds (show ‖x‖ < R + 1 by linarith))
      have h₂ := (continuous_snd.norm.continuousAt (x := (x,v))).eventually (lt_mem_nhds hv')
      filter_upwards [h₁, h₂] with z hz hz'
      exact hL z.1 z.2 (le_of_lt hz) (le_of_lt hz')
    rw [Classical.jet, (he.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_zero]
    simp

/-- Local boundedness of velocity support bounds all the weighted phase jets. -/
theorem pulse_slice {δ : ℝ} {u : Field} {d : Bool}
    (h : Pulse.Output ε T u d δ F) (ht : t < T) : Slice F t := by
  exact slice_of_support (h.smooth t) (h.velocity_support t ht)

namespace Slice

variable (h : Slice F t)
include h

/-- Smooth spatial dependence at a fixed velocity. -/
theorem smooth (v : Vel) : ContDiff ℝ ∞ (fun x => F t x v) :=
  h.phase.comp (contDiff_id.prodMk contDiff_const)

/-- The norm of a purely spatial jet is bounded by the full phase jet. -/
theorem spatial_le (m : ℕ) (x v : Vel) :
    ‖iteratedFDeriv ℝ m (fun y => F t y v) x‖ ≤ ‖Classical.jet m F t (x,v)‖ := by
  let A := ContinuousLinearMap.inl ℝ Vel Vel
  let g : Phase → ℝ := fun z => Function.uncurry (F t) (z + (0,v))
  have hg : ContDiff ℝ ∞ g := h.phase.comp (contDiff_id.add contDiff_const)
  have ha : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one (fun y => ?_)
    simp [A, Prod.norm_def]
  have he : (fun y => F t y v) = g ∘ A := by
    funext y
    simp [g, A]
  rw [he, A.iteratedFDeriv_comp_right hg x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) ha)).trans ?_
  unfold g
  rw [iteratedFDeriv_comp_add_right]
  simp [Classical.jet, A]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Vel → E}

/-- A velocity observable bounded by two moments preserves local domination
of each spatial derivative. -/
theorem dominated (hw : Continuous w) (hw' : ∀ v, ‖w v‖ ≤ bracket v ^ 2) :
    Classical.Dominated volume (fun v x => F t x v • w v) := by
  have hs (v : Vel) : ContDiff ℝ ∞ (fun x => F t x v • w v) :=
    (h.smooth v).smul contDiff_const
  have hm (x : Vel) : Continuous (fun v => F t x v • w v) :=
    (h.phase.continuous.comp (continuous_const.prodMk continuous_id)).smul hw
  refine ⟨ae_of_all _ hs, Classical.jet_measurable (ae_of_all _ hs)
    (fun x => (hm x).aestronglyMeasurable), fun m x => ?_⟩
  obtain ⟨b, hb, he⟩ := h.moments m (‖x‖ + 1)
  refine ⟨{y : Vel | ‖y‖ < ‖x‖ + 1},
    continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds (by linarith)),
    b, hb, ae_of_all _ (fun v y hy => ?_)⟩
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (w v)
  change ‖iteratedFDeriv ℝ m (L ∘ (fun z => F t z v)) y‖ ≤ b v
  rw [L.iteratedFDeriv_comp_left (h.smooth v).contDiffAt (by simp)]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  have hl : ‖L‖ ≤ bracket v ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul]
    exact hw' _
  exact (mul_le_mul hl (h.spatial_le m y v) (norm_nonneg _) (sq_nonneg _)).trans
    (he y v (le_of_lt hy))

end Slice

end BoltzmannBlowup.Fluid.Current
