module

public import BoltzmannBlowup.MainTheorem
public import BoltzmannBlowup.Comparison.Slab
public import BoltzmannBlowup.Sobolev.Limits

/-!
# A common witness for Theorem 1 and Remark 2

Theorem 1 (`theo:main`) and Remark 2 (`rem:sobolev`) follow with
the same universal threshold and the same solution. In addition to
`FocusingSolution`, `SolutionConclusion` gives the characteristic
identity on every line, comparison on every pre-focus slice and
the vector momentum identity. The two endpoint examples and complex
cutoffs are included in `RemarkTwo`. The theorem
`theorem_one_and_remark_two` gives the threshold numerically, while
`theorem_one` quantifies it as in the manuscript.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace BoltzmannBlowup

/-- The initial-data clauses of Theorem 1 for (1.2). -/
abbrev DataConclusion (k : Kernel) (d : ℝ) : Prop := InitialRegularity k d

/-- Theorem 1, including the pointwise conclusions on the continuation
slab and the weaker comparison hypotheses of §2.4. -/
structure SolutionConclusion (k : Kernel) (d : ℝ) (f : Gas) : Prop extends FocusingSolution k d f where
  /-- This representative satisfies the attenuated integral equation (2.5). -/
  fixed : IsMildFixedPoint k d f
  /-- The representative is jointly continuous through the focusing time. -/
  continuous : FutureContinuous f
  /-- The velocity bound holds for the chosen extension to all times. -/
  upper : ∀ t x v, f t x v ≤ 2 * d * profile k v
  /-- The momentum identity as an equality of vector integrals. -/
  momentum : ∀ t ∈ Ici (0 : ℝ),
    Integrable (fun z : Vel × Vel => f t z.1 z.2 • z.2) (volume.prod volume) ∧
    (∫ z : Vel × Vel, f t z.1 z.2 • z.2 ∂volume.prod volume) =
      ∫ z : Vel × Vel, datum k d z.1 z.2 • z.2 ∂volume.prod volume
  /-- Slice-wise uniqueness for conservative mild competitors. -/
  unique_slice : ∀ T : ℝ, T < 1 → ∀ g : Gas, ConservativeMildAEOn k d T g →
    ∀ t ∈ Icc (0 : ℝ) T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2)
  /-- For Borel representatives one conserved weight and the signed
  time integral suffice for comparison. -/
  comparison : ∀ T : ℝ, T < 1 → ∀ g : Gas, ComparisonData k d T g →
    ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2)
  /-- Both collision integrals converge also after the focus. -/
  collision_away : ∀ t ∈ Ici (0 : ℝ), t ≠ 1 → ∀ x v : Vel,
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure ∧
      Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w)
  /-- Absolute continuity and the mild equation along every free line. -/
  mild : ∀ T : ℝ, 0 ≤ T → ∀ y v : Vel, AbsolutelyContinuousOnInterval (fun t => f t (y + t • v) v) 0 T ∧
    MildCharacteristic k d T f (y, v)
  /-- The ordinary material derivative in the interior before time one. -/
  transport : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y v : Vel,
    HasDerivAt (fun s => f s (y + s • v) v) (collisionRhs k f t (y + t • v) v) t
  /-- The material derivative at every time other than one, with
  one-sided derivatives at the two boundaries. -/
  boundary_transport : ∀ T : ℝ, ∀ t ∈ Icc (0 : ℝ) T, t ≠ 1 → ∀ y v : Vel,
    HasDerivWithinAt (fun s => f s (y + s • v) v)
      (collisionRhs k f t (y + t • v) v) (Icc 0 T) t

/-- Theorem 1 with a threshold chosen before the potential. -/
def TheoremOne : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (k : Kernel) (d : ℝ), 0 < d → d ≤ ε₀ →
    DataConclusion k d ∧ ∃ f : Gas, SolutionConclusion k d f

/-- The local and global norms of Remark 2, with the precise global
window, the hard-sphere example and the constant-kernel example. -/
structure RemarkTwo (k : Kernel) (d : ℝ) (f : Gas) : Prop where
  /-- Real cutoffs, uncut norms and the condition γ > 1/8. -/
  spatial : SpatialSobolevBreakdown k f
  /-- The localised conclusion also holds for complex cutoffs. -/
  complex_cutoff : ∀ χ : Vel × Vel → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ z in 𝓝 (0 : Vel × Vel), χ z = 1) →
    ∀ s : ℝ, spatialIndex k + 3 / 2 < s → ComplexMixedBlowup f s χ
  /-- The initial H⁹ norm tends to zero with the amplitude, yet the
  uncut L² in velocity of H⁶ in space has infinite upper limit. -/
  hard_sphere : k.γ = 1 →
    IntegrablePhaseSobolev 9 (fun z => datum k d z.1 z.2) ∧
    Tendsto (fun ε => phaseSobolevNorm 9 (fun z => datum k ε z.1 z.2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ MixedBlowup f 6 (fun _ => 1)
  /-- Unbounded Hölder quotients on the nonnegative coordinate ray. -/
  constant_kernel : k.γ = 0 → ∀ δ : ℝ, 0 < δ → ∀ M : ℝ,
    ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧ ∃ x y : ℝ, 0 ≤ x ∧ x < y ∧ y < δ ∧
      M * (y - x) ^ (3 / 4 : ℝ) <
        |iteratedDeriv 2 (firstAxisTrace f t) y - iteratedDeriv 2 (firstAxisTrace f t) x|

/-- All solution clauses, including the statements on individual
characteristics, with the explicit Picard limit as witness. -/
theorem focused_solution_conclusion (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) : SolutionConclusion k d (focused k d) := by
  have hf := focused_solution k hd hs
  have hm := focused_isMildFixedPoint k hd hs
  refine ⟨hf, hm, hm.continuousOn_global hd hs, hm.le_profile,
    fun _ ht => hm.vector_momentum_global hd hs ht,
    fun T ht _ hg => unique_on_slab_ae_slice hd (hf.extension T) hm.1 hg ht, ?_,
    fun t _ hn x v => ⟨hm.1.gain_integrable t x v, hm.1.loss_integrable hn x v⟩,
    fun T hT y v => ⟨hm.absolutelyContinuous_on hT y v, hm.characteristic_global T (y, v)⟩,
    fun _ ht => hm.hasDerivAt hd hs ht, fun _ _ ht hn => hm.derivWithin_line hd hs ht hn⟩
  intro T hT g hg
  have hc := hf.extension T
  exact comparison_unique (hc.comparisonData hd) hg hm.1 hT

/-- Both endpoints and every cutoff use the same solution of (1.1). -/
theorem focused_remark_two (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    RemarkTwo k d (focused k d) := by
  have hsp := (focused_sobolev_loss k hd hs).1
  refine ⟨hsp, focused_complex_sobolev_loss k hd hs, ?_, ?_⟩
  · intro hk
    obtain ⟨hi, ht⟩ := hard_sphere_small hk
    exact ⟨hi d, ht, hard_mixed_blowup hk hsp⟩
  · intro hk
    exact constant_holder_breakdown_positive hk
      ((focused_isMildFixedPoint k hd hs).log_difference hd hs)
      (fun _ ht => phase_slice_smooth (focused_solution k hd hs).smooth ht)

/-- Theorem 1 and Remark 2 with one explicit universal amplitude bound. -/
theorem theorem_one_and_remark_two (k : Kernel) (d : ℝ) (hd : 0 < d)
    (hs : d ≤ 1 / 2 ^ 16) :
    DataConclusion k d ∧ ∃ f : Gas, SolutionConclusion k d f ∧ RemarkTwo k d f :=
  ⟨initialRegularity_holds k hd, focused k d, focused_solution_conclusion k hd hs,
    focused_remark_two k hd hs⟩

/-- Theorem 1 with the order of quantifiers of the paper. -/
theorem theorem_one : TheoremOne :=
  ⟨SmallData.threshold, SmallData.threshold_pos, fun k d hd hs =>
    ⟨initialRegularity_holds k hd, focused k d, focused_solution_conclusion k hd hs⟩⟩

end BoltzmannBlowup
