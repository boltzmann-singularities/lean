module

public import BoltzmannBlowup.Fluid.Renormalized.Young
public import BoltzmannBlowup.Fluid.Moments.Algebra

/-!
# Uniform local velocity moments from entropy

For Remark 4, `sec:conclude`, `uniform_moment` applies on every
spatial ball without a velocity cutoff. The bound depends only on
the initial entropy and the ball, so `Global.local_moment` holds on
the entire future interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {ε S U t H : ℝ} {F : Gas} {f : Vel → Vel → ℝ}

/-- A nonnegative phase density with a finite entropy bound. -/
structure FiniteEntropy (f : Vel → Vel → ℝ) (H : ℝ) : Prop where
  /-- A measurable representative. -/
  measurable : Measurable (Function.uncurry f)
  /-- Nonnegative almost everywhere. -/
  nonneg : ∀ᵐ z ∂volume.prod volume, 0 ≤ f z.1 z.2
  /-- Finiteness of relative entropy in the whole space. -/
  integrable : Integrable (fun z : Phase => entropyTerm z.2 (f z.1 z.2)) (volume.prod volume)
  /-- The entropy bound. -/
  le : entropy f ≤ H

/-- The phase measure localised only in position. -/
abbrev localVolume (R : ℝ) : Measure Phase :=
  (volume.restrict (Metric.closedBall (0:Vel) R)).prod volume

/-- The localised measure is dominated by the global measure. -/
theorem localVolume_le (R : ℝ) : localVolume R ≤ volume.prod volume :=
  Measure.prod_mono Measure.restrict_le_self le_rfl

/-- The assumptions of the entropy comparison hold at every time. -/
theorem finiteEntropy (h : Renormalized ε S U F) (ht : t ∈ Icc S U) :
    FiniteEntropy (F t) (entropy (F S)) :=
  ⟨h.slice_measurable ht,h.nonnegative t ht,h.entropy_law.finite t ht,h.entropy_le ht⟩

namespace FiniteEntropy

/-- Nonnegativity of the localised data. -/
theorem local_nonneg (h : FiniteEntropy f H) (R : ℝ) :
    ∀ᵐ z ∂localVolume R, 0 ≤ f z.1 z.2 :=
  ae_mono (localVolume_le R) h.nonneg

/-- Localised entropy integrability. -/
theorem local_int (h : FiniteEntropy f H) (R : ℝ) :
    Integrable (fun z : Phase => entropyTerm z.2 (f z.1 z.2)) (localVolume R) :=
  h.integrable.mono_measure (localVolume_le R)

/-- The localised entropy bound. -/
theorem local_le (h : FiniteEntropy f H) (R : ℝ) :
    (∫ z, entropyTerm z.2 (f z.1 z.2) ∂localVolume R) ≤ H := by
  rw [localVolume, Measure.restrict_prod_eq_prod_univ]
  exact (setIntegral_le_integral h.integrable
    (h.nonneg.mono fun _ ha => entropy_nonneg _ ha)).trans h.le

/-- A quantitative bound for all velocities in a ball of positions. -/
theorem moment (h : FiniteEntropy f H) (R : ℝ) :
    Integrable (phaseWeight 2 f) (localVolume R) ∧
    (∫ z, phaseWeight 2 f z ∂localVolume R) ≤
      4 * (H + ∫ z, tail z.2 ∂localVolume R) := by
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0:Vel) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0:Vel) R).measure_lt_top.ne
  have hi : Integrable (fun z => tail z.2) (localVolume R) :=
    tail_integrable.comp_snd (volume.restrict (Metric.closedBall (0:Vel) R))
  have hm := ((h.local_int R).add hi).const_mul 4
  have hb : ∀ᵐ z ∂localVolume R, phaseWeight 2 f z ≤
      4 * (entropyTerm z.2 (f z.1 z.2) + tail z.2) :=
    (h.local_nonneg R).mono fun _ ha => energy_dom _ ha
  have he : Integrable (phaseWeight 2 f) (localVolume R) := by
    refine hm.mono' (Moments.phaseWeight_meas 2 h.measurable).aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    rwa [Real.norm_eq_abs,abs_of_nonneg (Moments.phaseWeight_nonneg _ _ _)]
  refine ⟨he,(integral_mono_ae he hm hb).trans ?_⟩
  simp only [integral_const_mul,Pi.add_apply,integral_add (h.local_int R) hi]
  gcongr
  exact h.local_le R

end FiniteEntropy

/-- A bound uniform in the density under a common entropy budget. -/
theorem uniform_moment (H R : ℝ) :
    ∃ A > (0:ℝ), ∀ {f : Vel → Vel → ℝ}, FiniteEntropy f H →
      Integrable (phaseWeight 2 f) (localVolume R) ∧
      (∫ z, phaseWeight 2 f z ∂localVolume R) ≤ A := by
  let C := 4 * (H + ∫ z, tail z.2 ∂localVolume R)
  refine ⟨|C|+1,by positivity,fun h => ?_⟩
  exact ⟨(h.moment R).1,(h.moment R).2.trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))⟩

/-- Uniform local energy on the entire slab. -/
theorem local_moment (h : Renormalized ε S U F) (R : ℝ) :
    ∃ A > (0:ℝ), ∀ t ∈ Icc S U,
      Integrable (phaseWeight 2 (F t)) (localVolume R) ∧
      (∫ z, phaseWeight 2 (F t) z ∂localVolume R) ≤ A := by
  obtain ⟨A,hA,hb⟩ := uniform_moment (entropy (F S)) R
  exact ⟨A,hA,fun _ ht => hb (h.finiteEntropy ht)⟩

/-- Uniform local energy on the entire future half-line. -/
theorem Global.local_moment (h : Global ε S F) (R : ℝ) :
    ∃ A > (0:ℝ), ∀ t ≥ S,
      Integrable (phaseWeight 2 (F t)) (localVolume R) ∧
      (∫ z, phaseWeight 2 (F t) z ∂localVolume R) ≤ A := by
  obtain ⟨A,hA,hb⟩ := uniform_moment (entropy (F S)) R
  exact ⟨A,hA,fun _ ht => hb ((h _ ht).finiteEntropy ⟨ht,le_rfl⟩)⟩

end BoltzmannBlowup.Fluid.Renormalized
