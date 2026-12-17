module

public import Boltzmann.Data.Povzner.UniformPair
public import Boltzmann.Data.Povzner.Gronwall
public import Boltzmann.Data.Povzner.Balance
public import Boltzmann.Data.Povzner.Fatou

/-!
# Testing with arbitrary even powers at a fixed regularisation

The first Gronwall argument of §5, `eq:mom` (5.1), is carried out with the bounded
transported observables. Fatou gives finiteness of the moment at every time.
Dominated convergence in the scalar balance then gives the exact identity for the
full power, without postulating integrability of that power times the collision
operator.

The main results are `Regularised.capped_bound`, `Regularised.fixed_bound` and
`Regularised.balance`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Filter Topology Set

/-- A regularised solution with the zeroth-order estimates used in §5.
No higher moment estimates appear in these hypotheses. -/
structure Regularised (p γ j A : ℝ) (μ : Measure ℝ) (f Q : Gas) : Prop where
  /-- Fixed-time estimates from the construction. -/
  slice : ∀ t ∈ Icc (0 : ℝ) 2, Slice p γ j A t (f t)
  /-- Characteristic equation from the initial time. -/
  characteristic : CharacteristicIdentity f Q
  /-- Absolute spacetime integrability of the source. -/
  integrable : IntegrableOn (fun z : ℝ × Vel × Vel => Q z.1 z.2.1 z.2.2) openSlab
  /-- Physical collision operator in the interior. -/
  collision : ∀ t ∈ Ioo (0 : ℝ) 2, ∀ x v,
    Q t x v = scatteringIntegral (radialApprox γ j) μ (f t x) (f t x) v

/-- Fixed-cutoff coefficient in the bounded-test Gronwall inequality. -/
def fixedGrowth (p γ j A : ℝ) (μ : Measure ℝ) (n : ℕ) : ℝ :=
  capConst n μ * (A * fixedConst p γ j)

/-- Density of the full weighted phase integral at time t. -/
def momentDensity (f : Gas) (d : Mode) (n : ℕ) (t : ℝ) (z : Vel × Vel) : ℝ :=
  d.test n t z.1 z.2 * f t z.1 z.2

namespace Regularised

variable {p γ j A : ℝ} {μ : Measure ℝ} {f Q : Gas} (h : Regularised p γ j A μ f Q)
  (d : Mode) (n : ℕ)

include h

/-- Bounds on the initial slice. -/
theorem initial : Slice p γ j A 0 (f 0) :=
  h.slice 0 (by norm_num)

/-- The fixed-cutoff coefficient is nonnegative. -/
theorem fixedGrowth_nonneg : 0 ≤ fixedGrowth p γ j A μ n :=
  mul_nonneg (capConst_nonneg n μ)
    (mul_nonneg h.initial.amplitude (fixedConst_nonneg p γ h.initial.j_pos))

/-- A power moment density is nonnegative everywhere on the slab. -/
theorem density_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (z : Vel × Vel) :
    0 ≤ momentDensity f d n t z :=
  mul_nonneg (power_nonneg _ _ _ _) ((h.slice t ht).nonneg _ _)

variable [IsFiniteMeasure μ]

/-- Exact balance for every capped test, using only the bounded weak identity. -/
theorem balance_cap {T : ℝ} (hT : 0 ≤ T) :
    Balance (fun t => pairing (f t) (d.cap n T t))
      (fun t => pairRate (radialApprox γ j) μ (f t) (d.cap n T t)) :=
  balance_of_characteristic h.characteristic h.integrable (d.measurable_cap n T 0)
    (fun _ _ => capped_abs_le n hT _ _ _) (d.cap_line n T) (h.initial.integrable_cap d n hT)
    (fun t ht => (h.slice t (Ioo_subset_Icc_self ht)).weak_cap μ d n hT (h.collision t ht))

/-- The bounded-test estimate is independent of the test cutoff T. -/
theorem capped_bound {C T t : ℝ} (h₀ : IntegralBound (momentDensity f d n 0) C volume)
    (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) 2) :
    pairing (f t) (d.cap n T t) ≤ C * Real.exp (2 * fixedGrowth p γ j A μ n) := by
  have hB := h.balance_cap d n hT
  have hc : pairing (f 0) (d.cap n T 0) ≤ C := by
    apply (integral_mono (h.initial.integrable_cap d n hT) h₀.integrable ?_).trans h₀.le
    exact fun z => mul_le_mul_of_nonneg_right (min_le_left _ _) (h.initial.nonneg _ _)
  have hC := h₀.nonneg (h.density_nonneg d n (by norm_num))
  have hrate : ∀ᵐ a ∂volume.restrict (Ioc (0 : ℝ) 2),
      pairRate (radialApprox γ j) μ (f a) (d.cap n T a) ≤
        fixedGrowth p γ j A μ n * pairing (f a) (d.cap n T a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    apply (le_abs_self _).trans
    rw [fixedGrowth, mul_assoc]
    exact (h.slice a (Ioc_subset_Icc_self ha)).cap_rate_bound μ d n hT
  have hg := gronwall (M := fun t => pairing (f t) (d.cap n T t))
    hC hB.integrable (intervalIntegrable_const (c := fixedGrowth p γ j A μ n))
    (fun _ => h.fixedGrowth_nonneg n)
    (fun a ha => (hB.eq a ha).trans_le (add_le_add hc le_rfl)) hrate ht
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hg

/-- Finiteness of the full moment at each time by Fatou applied to
the bounded tests. -/
theorem fixed_bound {C t : ℝ} (h₀ : IntegralBound (momentDensity f d n 0) C volume)
    (ht : t ∈ Icc (0 : ℝ) 2) :
    IntegralBound (momentDensity f d n t)
      (C * Real.exp (2 * fixedGrowth p γ j A μ n)) volume := by
  let F := fun (m : ℕ) (z : Vel × Vel) => d.cap n m t z.1 z.2 * f t z.1 z.2
  refine bound_of_tendsto (F := F) (fun m => ⟨(h.slice t ht).integrable_cap d n
    (Nat.cast_nonneg m), h.capped_bound d n h₀ (Nat.cast_nonneg m) ht⟩)
    (fun m z => mul_nonneg (capped_nonneg n (Nat.cast_nonneg m) _ _ _)
      ((h.slice t ht).nonneg _ _)) ?_
  exact fun z => (tendsto_cap d n t z.1 z.2).mul tendsto_const_nhds

/-- Exact integral balance for a full even moment of the regularised solution. -/
theorem balance {C : ℝ} (h₀ : IntegralBound (momentDensity f d n 0) C volume) :
    Balance (fun t => pairing (f t) (d.test n t))
      (fun t => pairRate (radialApprox γ j) μ (f t) (d.test n t)) := by
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) := (h.fixed_bound d n h₀ ht).integrable
  refine Balance.of_tendsto (fun m => h.balance_cap d n (Nat.cast_nonneg m))
    (C := fixedGrowth p γ j A μ n * (C * Real.exp (2 * fixedGrowth p γ j A μ n))) ?_
    (fun t ht => (h.slice t ht).tendsto_pairing d n (hi t ht))
    (fun t ht => (h.slice t ht).tendsto_cap_rate μ d n (hi t ht))
  intro m t ht
  apply ((h.slice t ht).cap_rate_bound μ d n (Nat.cast_nonneg m)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.capped_bound d n h₀ (Nat.cast_nonneg m) ht)
    (h.fixedGrowth_nonneg n)

end Regularised
end Boltzmann.Povzner
