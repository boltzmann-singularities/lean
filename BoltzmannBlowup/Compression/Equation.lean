module

public import BoltzmannBlowup.Compression.Density
public import BoltzmannBlowup.Compression.Frequency
public import BoltzmannBlowup.Comparison.Data
public import BoltzmannBlowup.Conservation.Polar

/-!
# Exact cancellation for the compression solution

For Nikol'skii's example in §1.1 the two Maxwellian products agree in
every collision. The gain and loss in (1.1), `eq:boltzmann`, exist
separately at every point before time one. Together with free transport
this gives both the classical equation and its integral on each free line.

Main declarations `compression_gain_eq_loss`, `compression_pde`,
`compression_mild` and `compression_balance`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace

namespace BoltzmannBlowup

/-- Conservation of shifted energy makes the gain integrand independent of angle. -/
theorem compression_gainTerm (k : Kernel) (t : ℝ) (x v : Vel) (z : CollisionSpace) :
    gainTerm k (compression t x) (compression t x) v z =
      compression t x v * (‖v - z.1‖ ^ k.γ * compression t x z.1) := by
  have hσ : ‖z.2.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
  unfold gainTerm compression
  rw [gaussian_invariant _ _ _ _ _ hσ, mul_left_comm]

/-- The gain is absolutely integrable in the partner and the angle before time one. -/
theorem compression_gain_integrable (k : Kernel) {t : ℝ} (ht : t < 1) (x v : Vel) :
    Integrable (gainTerm k (compression t x) (compression t x) v) collisionMeasure := by
  have hi := ((compression_frequency_integrable k ht x v).const_mul
    (compression t x v)).comp_fst scattering
  exact hi.congr (Eventually.of_forall fun z => (compression_gainTerm k t x v z).symm)

/-- The gain and full loss cancel identically at every point before the focus. -/
theorem compression_gain_eq_loss (k : Kernel) {t : ℝ} (ht : t < 1) (x v : Vel) :
    gain k compression compression t x v = compression t x v * loss k compression t x v := by
  have hi : Integrable (gainTerm k (compression t x) (compression t x) v)
      ((volume : Measure Vel).prod scattering) := compression_gain_integrable k ht x v
  change (∫ z, gainTerm k (compression t x) (compression t x) v z
    ∂(volume : Measure Vel).prod scattering) = _
  rw [integral_prod _ hi]
  simp only [compression_gainTerm, integral_const, probReal_univ, one_smul,
    integral_const_mul, loss]

/-- Nikol'skii's compression solves (1.1) in classical gradient form at all t < 1. -/
theorem compression_pde (k : Kernel) {t : ℝ} (ht : t < 1) (x v : Vel) :
    deriv (fun s => compression s x v) t +
      ⟪v, gradient (fun y => compression t y v) x⟫ =
        gain k compression compression t x v - compression t x v * loss k compression t x v := by
  rw [compression_transport, compression_gain_eq_loss k ht, sub_self]

/-- The full loss term is time integrable along any compact segment before the focus. -/
theorem compression_loss_term_time (k : Kernel) {a b : ℝ} (hb : b < 1) (y v : Vel) :
    IntegrableOn (fun t => compression t (y + t • v) v *
      loss k compression t (y + t • v) v) (Icc a b) := by
  simp only [compression_on_line]
  exact (compression_loss_time k hb y v).integrable.const_mul _

/-- The gain separately is time integrable on the same compact segments. -/
theorem compression_gain_time (k : Kernel) {a b : ℝ} (hb : b < 1) (y v : Vel) :
    IntegrableOn (fun t => gain k compression compression t (y + t • v) v) (Icc a b) := by
  refine (compression_loss_term_time k hb y v).congr_fun ?_ measurableSet_Icc
  exact fun t ht => (compression_gain_eq_loss k (lt_of_le_of_lt ht.2 hb) _ v).symm

/-- The integrated equation holds on every free line before time one. -/
theorem compression_mild (k : Kernel) {a b : ℝ} (hb : b < 1) (y v : Vel) :
    compression b (y + b • v) v = compression a (y + a • v) v +
      ∫ t in Icc a b, collisionRhs k compression t (y + t • v) v := by
  rw [compression_on_line, compression_on_line, setIntegral_eq_zero_of_forall_eq_zero, add_zero]
  intro t ht
  rw [collisionRhs, compression_gain_eq_loss k (lt_of_le_of_lt ht.2 hb), sub_self]

/-- The characteristic balance of §1.2 with the compression's own initial data. -/
theorem compression_balance (k : Kernel) {T : ℝ} (hT : T < 1) (z : Vel × Vel) :
    ComparisonBalance k (compression 0) T compression z := by
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht' := lt_of_le_of_lt ht.2 hT
    exact ⟨compression_gain_integrable k ht' _ _, compression_frequency_integrable k ht' _ _⟩
  · exact (compression_gain_time k hT z.1 z.2).integrable.sub
      (compression_loss_term_time k hT z.1 z.2)
  · intro t ht
    simpa only [zero_smul, add_zero] using
      compression_mild k (a := 0) (lt_of_le_of_lt ht.2 hT) z.1 z.2

end BoltzmannBlowup
