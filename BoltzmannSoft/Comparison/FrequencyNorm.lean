module

public import BoltzmannSoft.Comparison.Unique

/-!
# The time integral of the essential supremum of the frequency

The opening assertion of §2.3 of Theorem 1 (`theo:main`) concerns
the L∞ norm in position and velocity of the frequency in (1.1),
`eq:be`. Its sublevel sets are measurable because the complementary
superlevel sets of the frequency have measurable slice volumes.
Rearrangement and (2.1), `eq:line`, then give a finite time integral
even on compact intervals containing the focus.

Main declarations `GasBall.frequency_norm_measurable`,
`GasBall.lintegral_frequency_norm_lt_top` and
`GasBall.frequency_norm_integrableOn`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannSoft

private theorem measurable_eLpNorm_top {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {F : X × Y → ℝ} (hF : Measurable F) :
    Measurable (fun t => eLpNorm (fun z => F (t, z)) ⊤ μ) := by
  apply measurable_of_Iic
  intro c
  let A := {p : X × Y | ¬ ‖F p‖ₑ ≤ c}
  have hA : MeasurableSet A := (measurableSet_le hF.eNorm measurable_const).compl
  have he : (fun t => eLpNorm (fun z => F (t, z)) ⊤ μ) ⁻¹' Iic c =
      (fun t => μ (Prod.mk t ⁻¹' A)) ⁻¹' {0} := by
    ext t
    have hm : Measurable (fun z => F (t, z)) := hF.comp measurable_prodMk_left
    change eLpNorm (fun z => F (t, z)) ⊤ μ ≤ c ↔ μ {z | ¬ ‖F (t, z)‖ₑ ≤ c} = 0
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm, ← ae_iff]
    exact ⟨fun h => (ENNReal.ae_le_essSup (fun z => ‖F (t, z)‖ₑ)).mono
      fun _ hz => hz.trans h,
      fun h => essSup_le_of_ae_le c h⟩
  rw [he]
  exact (measurable_measure_prodMk_left hA) (measurableSet_singleton _)

variable {k : Kernel} {R : ℝ} {f : Gas}

/-- The extended L∞ norm of the frequency is Borel in time. -/
theorem GasBall.frequency_norm_measurable (hf : GasBall k R f) :
    Measurable (fun t => eLpNorm (fun z : Vel × Vel => loss k f t z.1 z.2) ⊤
      (volume.prod volume)) :=
  measurable_eLpNorm_top _ (BoltzmannSoft.loss_measurable k hf.1)

/-- The phase L∞ norm of the frequency has finite time integral on
every compact slab, including those crossing time one. -/
theorem GasBall.lintegral_frequency_norm_lt_top (hf : GasBall k R f) (T : ℝ) :
    (∫⁻ t in Icc 0 T, eLpNorm (fun z : Vel × Vel => loss k f t z.1 z.2) ⊤
      (volume.prod volume)) < ⊤ := by
  obtain ⟨B, hB⟩ := Comparison.exists_frequencyBound k T hf.radius_nonneg
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 T)] B :=
    (ae_restrict_mem measurableSet_Icc).mono hB.nonneg
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∫ t in Icc 0 T, B t))
  rw [ofReal_integral_eq_lintegral_ofReal hB.integrable hn]
  apply lintegral_mono_ae
  filter_upwards [hB.on_ball hf] with t ht
  have hm : Measurable (fun z : Vel × Vel => loss k f t z.1 z.2) :=
    Comparison.slice_measurable hf.loss_measurable t
  rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (hf.loss_nonneg t z.1 z.2)]
  exact ht.bound z.1 z.2

/-- The real-valued phase L∞ norm is locally integrable in time as
asserted at the start of §2.3. -/
theorem GasBall.frequency_norm_integrableOn (hf : GasBall k R f) (T : ℝ) :
    IntegrableOn (fun t => (eLpNorm (fun z : Vel × Vel => loss k f t z.1 z.2) ⊤
      (volume.prod volume)).toReal) (Icc 0 T) :=
  integrable_toReal_of_lintegral_ne_top hf.frequency_norm_measurable.aemeasurable
    (hf.lintegral_frequency_norm_lt_top T).ne

end BoltzmannSoft
