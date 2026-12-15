module

public import BoltzmannBlowup.Fluid.LerayFlight.Endpoints
public import BoltzmannBlowup.Fluid.LerayFlight.Columns

/-!
# Testing the source by the clipped change

On one characteristic segment, the weak transport equation gives a
lower bound for the time integral of the absolute source multiplied
by the clipped change. This supplies one side of the short-flight
estimate of Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Averaging Metric

local notation "flow" => Renormalized.flight

variable {R ε κ W B t b : ℝ} {F : Gas}

/-- The clipped change between the ends of a segment from t to b. -/
def step (ε κ B : ℝ) (F : Gas) (t b : ℝ) (z : Phase) :=
  cap ε κ B z.2 (F t z.1 z.2) (F b (flow ε (b-t) z).1 z.2)

/-- The source along the segment weighted by its clipped change. -/
def work (ε κ B : ℝ) (F : Gas) (t b : ℝ) (p : ℝ × Phase) :=
  step ε κ B F t b p.2 * |force ε κ F p.1 (flow ε (p.1-t) p.2)|

/-- The integral in phase space of the squared clipped change. -/
def stepEnergy (ε κ B : ℝ) (F : Gas) (t b R : ℝ) :=
  ∫ z, step ε κ B F t b z ^ 2 ∂square R

/-- Truncation bounds for the weight. -/
theorem step_bounds (hε : 0 < ε) (hB : 0 < B) (κ : ℝ) (F : Gas) (t b : ℝ) (z : Phase) :
    step ε κ B F t b z ∈ Icc 0 (B / ε) := cap_bounds hε hB _ _ _ _

/-- Measurability uses only the two boundary slices. -/
theorem step_meas (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (κ B : ℝ) : Measurable (step ε κ B F t b) := by
  have hv : Measurable (fun z : Phase => κ * M z.2) :=
    measurable_const.mul (continuous_M.measurable.comp measurable_snd)
  have ht' := (hv.add (h.slice_measurable ht)).sqrt
  have hb' := (hv.add ((h.slice_measurable hb).comp (preserve ε (b-t)).measurable)).sqrt
  have ha : Measurable (fun z : Phase => |smoothed κ z.2 (F b (flow ε (b-t) z).1 z.2) -
      smoothed κ z.2 (F t z.1 z.2)|) := by
    simp_rw [← Real.norm_eq_abs]
    exact (hb'.sub ht').norm
  exact (ha.min measurable_const).div_const _

/-- The clipped change is square integrable even without estimates on
the two boundary densities beyond measurability. -/
theorem step_int (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (hB : 0 < B) (κ R : ℝ) :
    Integrable (fun z => step ε κ B F t b z ^ 2) (square R) := by
  refine Integrable.of_bound ((step_meas h ht hb κ B).pow_const 2).aestronglyMeasurable
    ((B / ε)^2) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh := step_bounds h.knudsen hB κ F t b z
  exact pow_le_pow_left₀ hh.1 hh.2 _

/-- Integrability of the regularised source in the tube swept out by a
phase box. The Maxwellian has a positive lower bound on its velocity ball. -/
theorem force_tube (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (hκ : 0 < κ) (hk : κ ≤ 1) (hR : 0 ≤ R) :
    Integrable (fun p : ℝ × Phase => force ε κ F p.1 (flow ε (p.1-t) p.2))
      ((volume.restrict (Icc t b)).prod (square R)) := by
  obtain ⟨l,hl,hv⟩ := sqrtM_lower hR
  let S := closedBall (0 : Vel) R
  have hs : IsCompact S := isCompact_closedBall _ _
  have hi := source_tube h (normalizer hκ hk) ht hb (hs.prod hs)
  rw [← Measure.prod_restrict] at hi
  have hm : Measurable (fun p : ℝ × Phase => (sqrtM p.2.2)⁻¹) :=
    (continuous_sqrtM.measurable.comp measurable_snd.snd).inv
  simp only [force,div_eq_mul_inv]
  refine (hi.const_mul (ε^2)⁻¹).mul_bdd (c := l⁻¹) hm.aestronglyMeasurable ?_
  have hz : ∀ᵐ p : ℝ × Phase ∂(volume.restrict (Icc t b)).prod (square R), p.2.2 ∈ S :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hs.measurableSet))
  filter_upwards [hz] with p hp
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sqrtM_pos _))]
  change (sqrtM p.2.2)⁻¹ ≤ l⁻¹
  simpa only [one_div] using one_div_le_one_div_of_le hl (hv _ hp)

/-- Joint integrability of the source times the clipped change. -/
theorem work_int (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (hκ : 0 < κ) (hk : κ ≤ 1) (hR : 0 ≤ R) (hB : 0 < B) :
    Integrable (work ε κ B F t b) ((volume.restrict (Icc t b)).prod (square R)) := by
  have hi := (force_tube h ht hb hκ hk hR).norm
  simp only [Real.norm_eq_abs] at hi
  refine hi.bdd_mul (c := B/ε)
    ((step_meas h ht hb κ B).comp measurable_snd).aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  have hz := step_bounds h.knudsen hB κ F t b p.2
  rw [Real.norm_eq_abs,abs_of_nonneg hz.1]
  exact hz.2

/-- The characteristic identity bounds the square of the clipped change
by a time integral with only one factor of that change. -/
theorem work_lower (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (htb : t ≤ b) (hκ : 0 < κ) (hk : κ ≤ 1) (hR : 0 ≤ R) (hB : 0 < B) :
    ε * stepEnergy ε κ B F t b R ≤
      ∫ p, work ε κ B F t b p ∂(volume.restrict (Icc t b)).prod (square R) := by
  have hi := work_int h ht hb hκ hk hR hB
  rw [stepEnergy,← integral_const_mul,integral_prod_symm _ hi]
  refine integral_mono_ae ((step_int h ht hb hB κ R).const_mul _) hi.integral_prod_right ?_
  filter_upwards [(root_identity h hκ hk ht hb htb).filter_mono (ae_mono (square_le R))]
    with z hz
  have hs : ε * step ε κ B F t b z ≤
      ∫ r in Icc t b, |force ε κ F r (flow ε (r-t) z)| := by
    rw [step,cap,mul_div_cancel₀ _ h.knudsen.ne',hz]
    exact (min_le_left _ _).trans abs_integral_le_integral_abs
  simp only [work,integral_const_mul]
  rw [sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (step_bounds h.knudsen hB κ F t b z).1


end BoltzmannBlowup.Fluid.LerayFlight
