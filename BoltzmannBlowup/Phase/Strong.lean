module

public import BoltzmannBlowup.Phase.TransportBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.CompactOpen

/-!
# Strong continuity of free transport at every real Sobolev order

For §2.5 of Theorem 1 (`theo:main`), realise phase H^s by measurable
Fourier profiles with finite weighted square integral, modulo null sets.
Multiplication by the square root of the weight identifies this space
with ordinary L². Move this multiplier through the shear by evaluating it
at the inverse shear. Its variation is controlled by dominated convergence,
and composition with the shear is continuous on ordinary L².

`continuous_phaseDriftL2` gives norm continuity in this realisation.
`phaseDrift_strong_continuity` expresses it using the weighted integrals
of §2.5. Neither statement requires a classical Fourier integral.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology

namespace BoltzmannBlowup

private theorem phase_sqrt_smul_sq (s : ℝ) (p : Vel × Vel) (z : ℂ) :
    ‖Real.sqrt (phaseWeight s p) • z‖ ^ 2 = phaseWeight s p * ‖z‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (phaseWeight_nonneg _ _)]

private theorem phase_toLp_dist_sq {f g : Vel × Vel → ℂ}
    (hf : MemLp f 2 (volume.prod volume)) (hg : MemLp g 2 (volume.prod volume)) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 =
      ∫ p, ‖f p - g p‖ ^ 2 ∂volume.prod volume := by
  rw [dist_eq_norm, ← hf.toLp_sub hg, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hf.sub hg).coeFn_toLp] with p hp
  rw [real_inner_self_eq_norm_sq, hp, Pi.sub_apply]

private theorem continuous_phase_sqrt (s : ℝ) :
    Continuous (fun p => Real.sqrt (phaseWeight s p)) := by
  have h : Continuous (fun p : Vel × Vel => 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
  exact (h.rpow_const (p := s) (fun _ => Or.inl (by positivity))).sqrt

/-- Pull back just the square root of the weight by the inverse shear. -/
private def inverseWeighted (s : ℝ) (F : Vel × Vel → ℂ) (t : ℝ) (p : Vel × Vel) : ℂ :=
  Real.sqrt (phaseWeight s (phaseDrift (-t) p)) • F p

private theorem inverseWeighted_bound {s t T : ℝ} (ht : |t| ≤ T)
    (F : Vel × Vel → ℂ) (p : Vel × Vel) :
    ‖inverseWeighted s F t p‖ ^ 2 ≤
      (2 + 2 * T ^ 2) ^ |s| * (phaseWeight s p * ‖F p‖ ^ 2) := by
  rw [inverseWeighted, phase_sqrt_smul_sq, ← mul_assoc]
  have h : |(-t)| ≤ T := by simpa only [abs_neg] using ht
  exact mul_le_mul_of_nonneg_right (phaseWeight_drift_abs s h p) (sq_nonneg _)

variable {s : ℝ} {F : Vel × Vel → ℂ}

private theorem inverseWeighted_memLp (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (t : ℝ) :
    MemLp (inverseWeighted s F t) 2 (volume.prod volume) := by
  have hd : Continuous (phaseDrift (-t)) := by unfold phaseDrift; fun_prop
  have hg : AEStronglyMeasurable (inverseWeighted s F t) (volume.prod volume) :=
    ((continuous_phase_sqrt s).comp hd).measurable.aestronglyMeasurable.smul hm
  refine (memLp_two_iff_integrable_sq_norm hg).mpr ?_
  refine (hi.const_mul ((2 + 2 * |t| ^ 2) ^ |s|)).mono'
    (hg.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact inverseWeighted_bound (s := s) (t := t) le_rfl F p

private theorem inverseWeighted_tendsto (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (t : ℝ) :
    Tendsto (fun u => ∫ p, ‖inverseWeighted s F u p - inverseWeighted s F t p‖ ^ 2
      ∂volume.prod volume) (𝓝 t) (𝓝 0) := by
  let T := |t| + 1
  let C := (2 + 2 * T ^ 2) ^ |s|
  have ht : |t| < T := lt_add_of_pos_right _ zero_lt_one
  have hz : (∫ _ : Vel × Vel, (0 : ℝ) ∂volume.prod volume) = 0 := integral_zero _ _
  rw [← hz]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => 4 * (C * (phaseWeight s p * ‖F p‖ ^ 2)))
    (Eventually.of_forall fun u => ?_) ?_ ((hi.const_mul C).const_mul 4)
    (Eventually.of_forall fun p => ?_)
  · have h := (inverseWeighted_memLp hm hi u).sub (inverseWeighted_memLp hm hi t)
    exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).aestronglyMeasurable
  · have ha : Tendsto (fun u : ℝ => |u|) (𝓝 t) (𝓝 |t|) := tendsto_id.abs
    filter_upwards [ha.eventually (gt_mem_nhds ht)] with u hu
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (phase_norm_sub_sq _ _).trans ?_
    have hu' := inverseWeighted_bound (s := s) hu.le F p
    have ht' := inverseWeighted_bound (s := s) ht.le F p
    unfold C
    linarith only [hu', ht']
  · have hd : Continuous (fun u : ℝ => phaseDrift (-u) p) := by unfold phaseDrift; fun_prop
    have hc : Continuous (fun u => inverseWeighted s F u p) :=
      ((continuous_phase_sqrt s).comp hd).smul (continuous_const (y := F p))
    have hh : Continuous (fun u => ‖inverseWeighted s F u p - inverseWeighted s F t p‖ ^ 2) :=
      (hc.sub (continuous_const (y := inverseWeighted s F t p))).norm.pow 2
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hh.tendsto t

private theorem continuous_inverseWeighted (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) :
    Continuous (fun t => (inverseWeighted_memLp hm hi t).toLp (inverseWeighted s F t)) := by
  let A := fun t => (inverseWeighted_memLp hm hi t).toLp (inverseWeighted s F t)
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun u => dist (A u) (A t) ^ 2) (𝓝 t) (𝓝 0) := by
    simp only [A, phase_toLp_dist_sq]
    exact inverseWeighted_tendsto hm hi t
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using h.sqrt

private theorem inverseWeighted_comp (s : ℝ) (F : Vel × Vel → ℂ) (t : ℝ) (p : Vel × Vel) :
    inverseWeighted s F t (phaseDrift t p) = Real.sqrt (phaseWeight s p) • F (phaseDrift t p) := by
  rw [inverseWeighted, phaseDrift_add, neg_add_cancel, phaseDrift_zero]

/-- The weighted Fourier representative of a shear belongs to ordinary L². -/
theorem phaseDrift_memLp (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (t : ℝ) :
    MemLp (fun p => Real.sqrt (phaseWeight s p) • F (phaseDrift t p)) 2 (volume.prod volume) :=
  ((inverseWeighted_memLp hm hi t).comp_measurePreserving (measurePreserving_phaseDrift t)).ae_eq
    (Eventually.of_forall (inverseWeighted_comp s F t))

/-- The orbit of a Fourier profile in the L² realisation of phase H^s. -/
def phaseDriftL2 (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (t : ℝ) :
    Lp (α := Vel × Vel) ℂ 2 (volume.prod volume) :=
  (phaseDrift_memLp hm hi t).toLp _

/-- Free transport acts strongly continuously on phase H^s for every real s. -/
theorem continuous_phaseDriftL2 (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) :
    Continuous (phaseDriftL2 hm hi) := by
  let d : ℝ → C(Vel × Vel, Vel × Vel) := fun t =>
    ⟨phaseDrift t, by unfold phaseDrift; fun_prop⟩
  have hd : Continuous d := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ × (Vel × Vel) => phaseDrift z.1 z.2)
    unfold phaseDrift
    fun_prop
  have hp : ∀ t, MeasurePreserving (d t) (volume.prod volume) (volume.prod volume) :=
    fun t => measurePreserving_phaseDrift t
  have h := (continuous_inverseWeighted hm hi).compMeasurePreservingLp hd hp (by simp)
  refine h.congr fun t => ?_
  rw [Lp.toLp_compMeasurePreserving, phaseDriftL2]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall (inverseWeighted_comp s F t))

private theorem phaseDrift_gap_point (s : ℝ) (F : Vel × Vel → ℂ) (u t : ℝ) (p : Vel × Vel) :
    ‖Real.sqrt (phaseWeight s p) • F (phaseDrift u p) -
      Real.sqrt (phaseWeight s p) • F (phaseDrift t p)‖ ^ 2 =
    phaseGapDensity s (F ∘ phaseDrift u) (F ∘ phaseDrift t) p := by
  simp only [← smul_sub, phase_sqrt_smul_sq, phaseGapDensity, Function.comp_apply]

/-- The squared L² distance on this orbit equals the squared phase Sobolev gap. -/
theorem phaseDriftL2_dist_sq (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (u t : ℝ) :
    dist (phaseDriftL2 hm hi u) (phaseDriftL2 hm hi t) ^ 2 =
      ∫ p, phaseGapDensity s (F ∘ phaseDrift u) (F ∘ phaseDrift t) p ∂volume.prod volume := by
  unfold phaseDriftL2
  rw [phase_toLp_dist_sq]
  exact integral_congr_ae (Eventually.of_forall (phaseDrift_gap_point s F u t))

/-- Every distance integral in the strong continuity statement is absolutely convergent. -/
theorem phaseDrift_gap_integrable (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (u t : ℝ) :
    Integrable (phaseGapDensity s (F ∘ phaseDrift u) (F ∘ phaseDrift t)) (volume.prod volume) := by
  have h := (phaseDrift_memLp hm hi u).sub (phaseDrift_memLp hm hi t)
  have hh := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  exact hh.congr (Eventually.of_forall (phaseDrift_gap_point s F u t))

/-- The weighted square integral of the difference tends to zero at every time. -/
theorem tendsto_phaseGap_phaseDrift (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (t : ℝ) :
    Tendsto (fun u => ∫ p, phaseGapDensity s (F ∘ phaseDrift u) (F ∘ phaseDrift t) p
      ∂volume.prod volume) (𝓝 t) (𝓝 0) := by
  have h := (tendsto_iff_dist_tendsto_zero.mp ((continuous_phaseDriftL2 hm hi).tendsto t)).pow 2
  simpa only [phaseDriftL2_dist_sq, zero_pow (by decide : 2 ≠ 0)] using h

/-- Free transport preserves finite phase H^s energy and is strongly continuous
in that norm for arbitrary real s and arbitrary measurable Fourier data. -/
theorem phaseDrift_strong_continuity (hm : AEStronglyMeasurable F (volume.prod volume))
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) :
    (∀ t : ℝ, Integrable (fun p => phaseWeight s p * ‖F (phaseDrift t p)‖ ^ 2)
      (volume.prod volume)) ∧
    ∀ t : ℝ, Tendsto (fun u => ∫ p, phaseGapDensity s (F ∘ phaseDrift u) (F ∘ phaseDrift t) p
      ∂volume.prod volume) (𝓝 t) (𝓝 0) :=
  ⟨phase_drift_integrable hi, tendsto_phaseGap_phaseDrift hm hi⟩

end BoltzmannBlowup
