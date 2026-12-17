module

public import Boltzmann.Data.Povzner.Invariant
public import Boltzmann.Data.Povzner.Limit

/-!
# Conservation of mass, momentum and kinetic energy

At fixed regularisation, §5 uses the bounded weak identity and the pre/post
exchange. Clipped continuous collision invariants converge pointwise. Energy
bounds in phase space and on ordered pairs give dominated convergence for both
sides of the balance. The same conservation laws then hold on every time slice of
the limit.

The conservation laws in Theorem 1 (`theo:main` (i)) are `Regularised.conserve`
and `Family.conservation`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Set Filter Topology

/-- The measurable energy weight, independent of position. -/
def energyWeight (_ v : Vel) : ℝ := bracket v ^ 2

/-- Measurability of the phase energy weight. -/
theorem measurable_energyWeight : Measurable (Function.uncurry energyWeight) := by
  change Measurable (fun z : Vel × Vel => bracket z.2 ^ 2)
  unfold bracket
  fun_prop

namespace Slice

variable {p γ j A t : ℝ} {f : Vel → Vel → ℝ} (h : Slice p γ j A t f)
  {ψ : Vel → ℝ} (hψ : Invariant ψ)

include h

/-- The energy weight has a uniformly bounded phase integral. -/
theorem energy_bound :
    IntegralBound (fun z : Vel × Vel => energyWeight z.1 z.2 * f z.1 z.2)
      (A * 16 * weightMass (p - 2)) volume := by
  obtain ⟨hi, hb⟩ := quadratic_moment_of_W h.p_gt h.amplitude h.time h.measurable
    (fun x v => (abs_of_nonneg (h.nonneg x v)).trans_le (h.bound x v)) measurable_energyWeight
    (fun z => by
      change |bracket z.2 ^ 2| ≤ quadraticWeight z
      rw [abs_of_nonneg (sq_nonneg _), bracket_sq]
      unfold quadraticWeight
      linarith only [sq_nonneg ‖z.1‖])
  exact ⟨hi, (integral_mono hi hi.abs (fun _ => le_abs_self _)).trans hb⟩

/-- Bound on the ordered pair majorising the clipped invariant. -/
theorem energy_pair_bound (μ : Measure ℝ) :
    IntegralBound (majorant (radialApprox γ j) μ 0 f energyWeight)
      (capConst 0 μ * (A * fixedConst p γ j * (A * 16 * weightMass (p - 2)))) volume := by
  have hd := mul_nonneg h.amplitude (fixedConst_nonneg p γ h.j_pos)
  exact (h.majorant_bound μ 0 measurable_energyWeight (fun _ _ => sq_nonneg _)
    h.energy_bound.integrable).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h.energy_bound.le hd) (capConst_nonneg _ _))

include hψ

/-- The clipped density weighted by a moment is absolutely integrable. -/
theorem integrable_clip (m : ℕ) : Integrable (fun z : Vel × Vel => clip ψ m z.2 * f z.1 z.2) := by
  refine h.energy_bound.integrable.mono'
    ((((hψ.continuous_clip m).measurable.comp measurable_snd).mul h.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (hψ.clip_bound m z.2) (h.nonneg _ _)

/-- The clipped moments converge by energy domination. -/
theorem tendsto_clip_pairing :
    Tendsto (fun m : ℕ => pairing f (fun _ => clip ψ m)) atTop (𝓝 (pairing f (fun _ => ψ))) := by
  unfold pairing
  refine tendsto_integral_of_dominated_convergence _ (fun m =>
    (h.integrable_clip hψ m).aestronglyMeasurable) h.energy_bound.integrable ?_ ?_
  · intro m
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (hψ.clip_bound m z.2) (h.nonneg _ _)
  · exact Eventually.of_forall fun z => (hψ.tendsto_clip z.2).mul tendsto_const_nhds

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

/-- Absolute bound for the clipped pair integrand. -/
theorem clip_pair_bound (m : ℕ) (z : Pair) :
    |pairSource (radialApprox γ j) μ f (fun _ => clip ψ m) z| ≤
      majorant (radialApprox γ j) μ 0 f energyWeight z +
      majorant (radialApprox γ j) μ 0 f energyWeight (flip z) := by
  rw [pairSource, abs_mul, abs_of_nonneg (h.pair_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (hψ.angularJump_clip_bound μ m _ _) (h.pair_nonneg z)).trans_eq
  rw [majorant, majorant, pairDensity_flip]
  change _ = capConst 0 μ * (pairDensity (radialApprox γ j) f z * bracket z.2.1 ^ 2) +
    capConst 0 μ * (pairDensity (radialApprox γ j) f z * bracket z.2.2 ^ 2)
  ring

/-- The bounded weak test has an absolutely convergent pair source. -/
theorem integrable_clip_pair (m : ℕ) :
    Integrable (pairSource (radialApprox γ j) μ f (fun _ => clip ψ m)) := by
  have hm := measurable_pairSource μ (ψ := fun _ => clip ψ m) (measurable_radial γ j)
    h.measurable ((hψ.continuous_clip m).measurable.comp measurable_snd)
    (fun _ => hψ.continuous_clip m)
  apply (integrable_symmetric (h.energy_pair_bound μ).integrable).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (h.clip_pair_bound hψ μ m z)

/-- At fixed kernel, the rates are bounded uniformly in the time and
the clipping level. -/
theorem clip_rate_bound (m : ℕ) :
    |pairRate (radialApprox γ j) μ f (fun _ => clip ψ m)| ≤
      capConst 0 μ * (A * fixedConst p γ j * (A * 16 * weightMass (p - 2))) := by
  have hi := h.integrable_clip_pair hψ μ m
  have hm := h.energy_pair_bound μ
  rw [pairRate, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)).trans ?_
  exact (symmetric_le hi.abs hm.integrable (h.clip_pair_bound hψ μ m)).trans hm.le

/-- The scalar collision rate of a clipped invariant tends to zero. -/
theorem tendsto_clip_rate :
    Tendsto (fun m : ℕ => pairRate (radialApprox γ j) μ f (fun _ => clip ψ m)) atTop (𝓝 0) := by
  have hh : Tendsto (fun m : ℕ => ∫ z, pairSource (radialApprox γ j) μ f
      (fun _ => clip ψ m) z) atTop (𝓝 (∫ _ : Pair, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun m =>
      (h.integrable_clip_pair hψ μ m).aestronglyMeasurable)
      (integrable_symmetric (h.energy_pair_bound μ).integrable) ?_ ?_
    · exact fun m => Eventually.of_forall fun z =>
        (Real.norm_eq_abs _).trans_le (h.clip_pair_bound hψ μ m z)
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      filter_upwards [hψ.angularJump_clip_eventually μ z.2.1 z.2.2] with m hm
      rw [pairSource, hm, mul_zero]
  simpa only [integral_zero, mul_zero, pairRate] using hh.const_mul (1 / 2 : ℝ)

end Slice

namespace Regularised

variable {p γ j A : ℝ} {f Q : Gas} {μ : Measure ℝ} [IsFiniteMeasure μ]
  (h : Regularised p γ j A μ f Q) {ψ : Vel → ℝ} (hψ : Invariant ψ)

include h hψ

/-- Exact balance for a signed clipped invariant. -/
theorem balance_clip (m : ℕ) :
    Balance (moment (clip ψ m) f)
      (fun t => pairRate (radialApprox γ j) μ (f t) (fun _ => clip ψ m)) := by
  refine balance_of_characteristic (ψ := fun _ _ => clip ψ m)
    h.characteristic h.integrable ((hψ.continuous_clip m).measurable.comp measurable_snd)
    (fun _ => clip_abs_le ψ m) (fun _ _ _ => rfl) (h.initial.integrable_clip hψ m) ?_
  intro t ht hi
  have hs := h.slice t (Ioo_subset_Icc_self ht)
  exact hs.weak_test μ (fun _ => hψ.continuous_clip m) (fun _ => clip_abs_le ψ m)
    (h.collision t ht) hi (hs.integrable_clip_pair hψ μ m)

/-- Conservation at fixed regularisation, including the singular time. -/
theorem conserve {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    moment ψ f t = moment ψ f 0 := by
  have hb : Balance (moment ψ f) (fun _ => 0) :=
    Balance.of_tendsto (h.balance_clip hψ) (fun m a ha => (h.slice a ha).clip_rate_bound hψ μ m)
      (fun a ha => (h.slice a ha).tendsto_clip_pairing hψ)
      (fun a ha => (h.slice a ha).tendsto_clip_rate hψ μ)
  simpa using hb.eq t ht

end Regularised

namespace Family

variable {p γ A ε : ℝ} {μ : Measure ℝ} {F : ℕ → Gas} {f : Gas}
  (h : Family p γ A ε μ F f)

include h

/-- The limiting gas preserves every continuous elastic invariant
dominated by the energy weight. -/
theorem conserve {ψ : Vel → ℝ} (hψ : Invariant ψ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    Boltzmann.moment ψ f t = Boltzmann.moment ψ f 0 := by
  obtain ⟨j, ν, Q, _, _, hi⟩ := h.approx 0
  refine moment_conserved_of_tendsto hi.initial.p_gt
    (mul_nonneg h.nonneg h.positive.le) ht ?_ ?_ h.pointwise hψ.quadratic ?_
  · intro i a ha
    obtain ⟨j, ν, Q, _, _, hi⟩ := h.approx i
    exact (hi.slice a ha).measurable
  · intro i a ha x v
    obtain ⟨j, ν, Q, _, _, hi⟩ := h.approx i
    have hs := hi.slice a ha
    exact (abs_of_nonneg (hs.nonneg x v)).trans_le (hs.bound x v)
  · intro i
    obtain ⟨j, ν, Q, hν, _, hi⟩ := h.approx i
    exact hi.conserve hψ ht

/-- All three conservation laws on the closed slab, as stated in
`theo:main` (i). -/
theorem conservation {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    Boltzmann.moment (fun _ => 1) f t = Boltzmann.moment (fun _ => 1) f 0 ∧
    (∀ i : Fin 3, Boltzmann.moment (fun v => v i) f t = Boltzmann.moment (fun v => v i) f 0) ∧
    Boltzmann.moment (fun v => ‖v‖ ^ 2) f t = Boltzmann.moment (fun v => ‖v‖ ^ 2) f 0 :=
  ⟨h.conserve invariant_mass ht, fun i => h.conserve (invariant_momentum i) ht,
    h.conserve invariant_energy ht⟩

end Family
end Boltzmann.Povzner
