module

public import BoltzmannBlowup.Fluid.LerayMicro.Concentration

/-!
# Uniform velocity tightness on a time slab

The envelope from the proof of the microscopic estimate for Remark 4
(`sec:conclude`) gives velocity tightness even before using short
flights. Here all positions are retained, and finitely many initial
members of the sequence are treated by dominated convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- Part of phase space with large velocities. -/
def exterior (A : ℝ) : Set (ST × Vel) := univ ×ˢ (closedBall (0:Vel) A)ᶜ

/-- Squared fluctuation outside a velocity ball. -/
def tailEnergy (A : ℝ) (H : Gas) :=
  (exterior A).indicator (fun p => field H p ^ 2)

variable {K U C A δ : ℝ} {e : ℕ → ℝ} {G : ℕ → Gas} {H : Gas} {W : Vel → ℝ}

/-- Measurability of the exterior. -/
theorem exterior_meas (A : ℝ) : MeasurableSet (exterior A) :=
  MeasurableSet.univ.prod measurableSet_closedBall.compl

/-- The exterior energy is nonnegative. -/
theorem tailEnergy_nonneg (A : ℝ) (H : Gas) (p : ST × Vel) : 0 ≤ tailEnergy A H p :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- Integrated tail estimate on the original slab. -/
theorem Control.velocity_tail (h : Control C H) (hw : Profile W) (hU : 0 ≤ U) (A : ℝ) :
    (∫ p, tailEnergy A H p ∂full U) ≤
      (∫ p, excess W H p ∂full (U+1)) + U*C * ∫ v, outside W A v := by
  have hi := (h.energy hU).int.indicator (exterior_meas A)
  have hl := full_mono (show U ≤ U+1 from le_add_of_nonneg_right zero_le_one)
  have he := h.excess_int (add_nonneg hU zero_le_one) hw.continuous.measurable hw.nonneg
  have hs := he.mono_measure hl
  have ht := h.envelope_tail hw hU A
  refine (integral_mono hi (hs.add ht.1) ?_).trans ?_
  · intro p
    simp only [Pi.add_apply]
    by_cases hp : p ∈ exterior A
    · rw [indicator_of_mem hp,outside,indicator_of_mem hp.2]
      exact envelope W H p
    · rw [indicator_of_notMem hp]
      exact add_nonneg (excess_nonneg ..) (mul_nonneg (density_nonneg ..)
        (indicator_nonneg (fun v _ => hw.nonneg v) _))
  · rw [integral_add' hs ht.1]
    exact add_le_add (integral_mono_measure hl (ae_of_all _ (excess_nonneg W H)) he) ht.2

/-- Original and extended fields have identical tails on the interval. -/
theorem tail_extend (F : Gas) (ε A U : ℝ) :
    tailEnergy A (fluct ε (extend (U+1) F)) =ᵐ[full U] tailEnergy A (fluct ε F) := by
  have ht : ∀ᵐ p ∂full U, p.1.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
  filter_upwards [ht] with p hp
  have h₁ : p.1.1 ∈ Icc 0 (U+1) :=
    Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) hp
  by_cases h : p ∈ exterior A
  · simp only [tailEnergy,indicator_of_mem h,field,fluct,extend_eq F h₁]
  · simp only [tailEnergy,indicator_of_notMem h]

/-- Every individual tail tends to zero on the slab. -/
theorem tail_zero (h : Control C H) (hU : 0 ≤ U) :
    Tendsto (fun A => ∫ p, tailEnergy A H p ∂full U) atTop (𝓝 0) := by
  have hi := (h.energy hU).int
  have ht : Tendsto (fun A => ∫ p, tailEnergy A H p ∂full U) atTop
      (𝓝 (∫ _ : ST × Vel, (0:ℝ) ∂full U)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => field H p ^ 2)
      (.of_forall fun A => (hi.indicator (exterior_meas A)).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall fun p => ?_) hi (.of_forall fun p => ?_)
    · exact (norm_indicator_le_norm_self (fun q => field H q ^ 2) p).trans
        (Real.norm_of_nonneg (sq_nonneg _)).le
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖p.2‖] with A hA
      simp [tailEnergy,exterior,hA]
  simpa only [integral_zero] using ht

/-- Global velocity tightness for the whole family, with uniformity
over all positions and the chosen bounded time interval. -/
theorem tight_of_gap (hk : Gap K) (hK : 0 < K) (h : LerayEntropy.Family e G C)
    (hU : 0 < U) (hδ : 0 < δ) :
    ∀ᶠ A in atTop, ∀ n,
      (∫ p, tailEnergy A (fluct (e n) (G n)) p ∂full U) ≤ δ := by
  have hη : 0 < δ/4 := by positivity
  obtain ⟨a,ha,hp⟩ := prepare hk hK h hU hη
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  have hw := profile_good ha
  have hv : Tendsto (fun A => U*C * ∫ v, outside (profile a) A v) atTop (𝓝 0) := by
    simpa only [mul_zero] using hw.tail.const_mul (U*C)
  let H (n : ℕ) := fluct (e n) (extend (U+1) (G n))
  have hc (n : ℕ) : Control C (H n) := control_extend h n (add_nonneg hU.le zero_le_one)
  have hf : ∀ᶠ A in atTop, ∀ n ∈ Iio N,
      (∫ p, tailEnergy A (H n) p ∂full U) < δ :=
    (eventually_all_finite (finite_Iio N)).mpr fun n _ =>
      (tail_zero (hc n) hU.le).eventually (gt_mem_nhds hδ)
  filter_upwards [hf,hv.eventually (gt_mem_nhds hη)] with A hf' hv' n
  rw [← integral_congr_ae (tail_extend (G n) (e n) A U)]
  rcases lt_or_ge n N with hn | hn
  · exact (hf' n hn).le
  · exact ((hc n).velocity_tail hw hU.le A).trans
      ((add_le_add (hN n hn).2 hv'.le).trans_eq (by ring))

end BoltzmannBlowup.Fluid.LerayMicro
