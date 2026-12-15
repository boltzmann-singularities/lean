module

public import BoltzmannBlowup.Fluid.LerayMicro.Uniform

/-!
# The observable acoustic pairing

For Remark 4 (`sec:conclude`), add the exact four scalar balances.
The renormalised pairings can be replaced by the pressure and momentum
at the endpoints with a uniform error tending to zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Acoustic

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic LerayFlight MomentBalance
open Pressure (D)

/-- Space-time measure for a general subinterval of the slab. -/
abbrev interval (a b : ℝ) :=
  (volume.restrict (Icc a b)).prod (volume : Measure Vel)

/-- The observed moment pairing with a static test pair. -/
def observed (ε : ℝ) (G : Gas) (t : ℝ) (φ : Potential) (V : Probe) :=
  (∫ x, φ x * Dynamic.moment ε G energy (t,x)) +
    ∑ i, ∫ x, V i x * Dynamic.moment ε G (coord i) (t,x)

/-- Combined rate of change of the four observed moments. -/
def total (ε : ℝ) (G : Gas) (φ : Potential) (V : Probe) (z : ST) :=
  rhs ε G energy φ z + ∑ j, rhs ε G (coord j) (V j) z

variable {U C a b : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas}
  {φ : Potential} {V : Probe}

/-- Every subinterval is dominated by the original slab. -/
theorem interval_le (ha : a ∈ Icc (0:ℝ) U) (hb : b ∈ Icc (0:ℝ) U) :
    interval a b ≤ slab U :=
  Measure.prod_mono (Measure.restrict_mono_set _ (Icc_subset_Icc ha.1 hb.2)) le_rfl

/-- Measurability and integrability of the combined rate on the slab. -/
theorem total_int (h : LerayEntropy.Family e F C) (hU : 0 < U)
    (hφ : Good φ) (hv : ∀ i, Good (V i)) (n : ℕ) :
    Integrable (total (e n) (F n) φ V) (slab U) := by
  have he := h.balance hU (W := energy) (.inl rfl) (kernel hφ)
  have hu (i) := h.balance hU (W := coord i) (.inr ⟨i,rfl⟩) (kernel (hv i))
  exact (he.2.1 n).add (integrable_finsetSum _ fun i _ => (hu i).2.1 n)

/-- Exact balance for the four observed terms. -/
theorem observed_balance (h : LerayEntropy.Family e F C) (hU : 0 < U)
    (hφ : Good φ) (hv : ∀ i, Good (V i)) (n : ℕ)
    (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U) (hab : a ≤ b) :
    observed (e n) (F n) b φ V - observed (e n) (F n) a φ V =
      ∫ z, total (e n) (F n) φ V z ∂interval a b := by
  have he := h.balance hU (W := energy) (.inl rfl) (kernel hφ)
  have hu (i) := h.balance hU (W := coord i) (.inr ⟨i,rfl⟩) (kernel (hv i))
  have ie : Integrable (rhs (e n) (F n) energy φ) (interval a b) :=
    (he.2.1 n).mono_measure (interval_le ha hb)
  have iu (i) (_ : i ∈ Finset.univ) :
      Integrable (rhs (e n) (F n) (coord i) (V i)) (interval a b) :=
    ((hu i).2.1 n).mono_measure (interval_le ha hb)
  unfold total observed
  rw [integral_add ie (integrable_finsetSum _ iu),integral_finsetSum _ iu,
    add_sub_add_comm,← Finset.sum_sub_distrib]
  exact congrArg₂ (· + ·) (he.2.2.1 n a ha b hb hab)
    (Finset.sum_congr rfl fun i _ => (hu i).2.2.1 n a ha b hb hab)

/-- The exact pairing differs from the pressure and momentum pairing
by a vanishing error, uniform over all times. -/
theorem pairing_error (h : LerayEntropy.Family e F C)
    (hφ : Good φ) (hv : ∀ i, Good (V i)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n t, 0 ≤ t →
      |observed (e n) (F n) t φ V -
        pairing (pressure (fluct (e n) (F n))) (velocity (fluct (e n) (F n))) t φ V| ≤ δ n := by
  obtain ⟨p,hp,hp'⟩ := trace_error h (W := energy) (.inl rfl) (kernel hφ)
  choose u hu hu' using fun i =>
    trace_error h (W := coord i) (.inr ⟨i,rfl⟩) (kernel (hv i))
  refine ⟨fun n => p n + ∑ i, u i n,?_,fun n t ht => ?_⟩
  · simp only [Fin.sum_univ_three]
    simpa only [zero_add] using hp.add (((hu 0).add (hu 1)).add (hu 2))
  · unfold observed LerayFlight.pairing
    rw [add_sub_add_comm,← Finset.sum_sub_distrib]
    exact (abs_add_le ..).trans (add_le_add (hp' n t ht)
      ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hu' i n t ht)))

end BoltzmannBlowup.Fluid.LerayMicro.Acoustic
