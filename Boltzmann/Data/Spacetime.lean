module

public import Boltzmann.Data.Distribution
public import Boltzmann.Data.Energy
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Integrability in spacetime from the characteristic estimates

For `eq:uniform` (4.6) and the limiting argument in §5, the density is bounded by
W and its source is integrable along characteristics with the same weight. These
estimates provide the absolute integrability hypotheses of
`distributional_of_characteristic`. As a check, `free_distributional` specialises
the result to the tilted Gaussian flow.

The general implication is `distributional_of_W`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set

/-- Constancy of the transported envelope on every characteristic. -/
theorem W_flight (p t : ℝ) (y v : Vel) : W p t (y + t • v) v = W p 0 y v := by
  unfold W H Y
  rw [add_assoc, ← add_smul, show t + (1 - t) = 1 - 0 by ring]

/-- The envelope is absolutely integrable on the full spacetime slab. -/
theorem integrableOn_W_openSlab {p : ℝ} (hp : 3 < p) :
    IntegrableOn (fun z : ℝ × Vel × Vel => W p z.1 z.2.1 z.2.2) openSlab := by
  apply (measurePreserving_slabFlight.integrable_comp_emb slabFlight.measurableEmbedding).mp
  have hi : IntegrableOn (fun _ => (1 : ℝ)) (Ioo (0 : ℝ) 2) :=
    integrableOn_const ((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  refine (hi.integrable.mul_prod (integrable_W hp 0)).congr (Eventually.of_forall fun z => ?_)
  change 1 * W p 0 z.2.1 z.2.2 = W p z.1 (z.2.1 + z.1 • z.2.2) z.2.2
  rw [one_mul, W_flight]

/-- A bound on absolute integrals along free lines suffices for spacetime integrability. -/
theorem integrableOn_of_line_bound {p A : ℝ} (hp : 3 < p) {Q : Gas}
    (hm : AEStronglyMeasurable (fun z : ℝ × Vel × Vel => Q z.1 z.2.1 z.2.2)
      (volume.restrict openSlab))
    (hi : ∀ y v, IntegrableOn (fun t => Q t (y + t • v) v) (Ioo (0 : ℝ) 2))
    (hb : ∀ y v, (∫ t in Ioo (0 : ℝ) 2, |Q t (y + t • v) v|) ≤ A * W p 0 y v) :
    IntegrableOn (fun z : ℝ × Vel × Vel => Q z.1 z.2.1 z.2.2) openSlab := by
  apply (measurePreserving_slabFlight.integrable_comp_emb slabFlight.measurableEmbedding).mp
  have hms := hm.comp_measurePreserving measurePreserving_slabFlight
  refine (integrable_prod_iff' hms).mpr ⟨Eventually.of_forall fun z => hi z.1 z.2, ?_⟩
  refine ((integrable_W hp 0).const_mul A).mono' hms.prod_swap.norm.integral_prod_right'
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_eq_abs]
  exact hb z.1 z.2

/-- The distributional conclusion of §5 using the weight estimates and
the limiting characteristic identity. -/
theorem distributional_of_W {p A B : ℝ} (hp : 3 < p) {f Q : Gas}
    (hf : AEStronglyMeasurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)
      (volume.restrict openSlab))
    (hw : ∀ t ∈ Ioo (0 : ℝ) 2, ∀ x v, |f t x v| ≤ A * W p t x v)
    (hm : AEStronglyMeasurable (fun z : ℝ × Vel × Vel => Q z.1 z.2.1 z.2.2)
      (volume.restrict openSlab))
    (hi : ∀ y v, IntegrableOn (fun t => Q t (y + t • v) v) (Ioo (0 : ℝ) 2))
    (hb : ∀ y v, (∫ t in Ioo (0 : ℝ) 2, |Q t (y + t • v) v|) ≤ B * W p 0 y v)
    (hid : CharacteristicIdentity f Q) : Distributional f Q := by
  refine distributional_of_characteristic ?_ (integrableOn_of_line_bound hp hm hi hb) hid
  refine ((integrableOn_W_openSlab hp).integrable.const_mul A).mono' hf ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
  exact (Real.norm_eq_abs _).trans_le (hw z.1 hz.1 z.2.1 z.2.2)

/-- The free profile solves the distributional homogeneous transport equation. -/
theorem free_distributional {p ε : ℝ} (hp : 5 < p) (hε : 0 < ε) :
    Distributional (free p ε) (fun _ _ _ => 0) := by
  refine distributional_of_W (show 3 < p by linarith)
    ((free_analytic p ε).contDiff (n := 0)).continuous.aestronglyMeasurable
    (A := freeBound p * ε) (B := 0) ?_ aestronglyMeasurable_const ?_ ?_ ?_
  · intro t _ x v
    exact (abs_of_pos (free_pos p hε t x v)).trans_le (free_le_W hp hε.le t x v)
  · exact fun _ _ => integrableOn_zero
  · intro y v
    simp
  · intro y v t _
    rw [free_eq_datum p ε t, add_sub_cancel_right]
    simp [datum]

end Boltzmann
