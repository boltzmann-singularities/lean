module

public import BoltzmannBlowup.Regularity.Solution
public import BoltzmannBlowup.SmallSolution

/-!
# Finite-time focusing for the Boltzmann equation

Theorem 1 (`theo:main`), Remark 2 (`rem:sobolev`) and (1.1)–(1.4).
Theorems `focusingStatement_holds` and `focusingWithSobolevLoss_holds`
give all the conclusions for one solution, the Picard limit `focused`.
The pointwise equation is also written in gradient form. The uniform
threshold is explicit, and `hard_sphere_blowup` specialises the result
to arbitrarily small H⁹ data.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup

variable {k : Kernel} {d : ℝ}

/-- The Picard limit has every solution property in Theorem 1. -/
theorem focused_solution (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    FocusingSolution k d (focused k d) := by
  have hf := focused_isMildFixedPoint k hd hs
  exact hf.focusing_of_smooth hd hs
    (Regular.regular_solution hf ((hf.continuousOn hd hs).mono fun _ h => h.1))

/-- **Theorem 1.** The analytic datum (1.2) gives a smooth conservative
solution before time one, with both limits in (1.3), the spatial
obstruction, uniqueness before the focus and global mild continuation. -/
theorem finite_time_focusing (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    InitialRegularity k d ∧ ∃ f, FocusingSolution k d f :=
  ⟨initialRegularity_holds k hd, focused k d, focused_solution k hd hs⟩

/-- The uniform amplitude threshold and all quantifiers of Theorem 1. -/
theorem focusingStatement_holds : FocusingStatement :=
  ⟨SmallData.threshold_pos, fun k _ hd hs => finite_time_focusing k hd hs⟩

/-- Equation (1.1) in gradient form. The time derivative at zero is taken
from the right. -/
theorem focused_pde (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    derivWithin (fun s => focused k d s x v) (Ico 0 1) t +
      ⟪v, gradient (fun y => focused k d t y v) x⟫ =
      gain k (focused k d) (focused k d) t x v -
        focused k d t x v * loss k (focused k d) t x v :=
  (focused_isMildFixedPoint k hd hs).pdeWithin hd hs (focused_solution k hd hs).smooth ht x v

/-- **Remark 2.** Local and global mixed-norm loss and the constant-kernel
Hölder obstruction at the very same Picard limit. -/
theorem focused_sobolev_loss (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    SpatialSobolevBreakdown k (focused k d) ∧ (k.γ = 0 → HolderBreakdown (focused k d)) := by
  have hf := focused_solution k hd hs
  have hdiff := (focused_isMildFixedPoint k hd hs).log_difference hd hs
  have hsm (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) := phase_slice_smooth hf.smooth ht
  exact ⟨spatial_sobolev_breakdown hdiff hsm hf.sobolev.1,
    fun hk => constant_holder_breakdown hk hdiff hsm⟩

/-- Theorem 1 and Remark 2 together. The quantifier over solutions is
outside the quantifiers over all cutoffs and Sobolev exponents. -/
theorem focusingWithSobolevLoss_holds : FocusingWithSobolevLoss :=
  ⟨SmallData.threshold_pos, fun k d hd hs =>
    ⟨initialRegularity_holds k hd, focused k d, focused_solution k hd hs,
      focused_sobolev_loss k hd hs⟩⟩

/-- The hard-sphere example of Remark 2, with arbitrarily small initial
H⁹ norm and unbounded L² in velocity of the spatial H⁶ norm. -/
theorem hard_sphere_blowup {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ SmallData.threshold ∧
      IntegrablePhaseSobolev 9 (fun p => datum Kernel.hard d p.1 p.2) ∧
      phaseSobolevNorm 9 (fun p => datum Kernel.hard d p.1 p.2) < ε ∧
      FocusingSolution Kernel.hard d (focused Kernel.hard d) ∧
      MixedBlowup (focused Kernel.hard d) 6 (fun _ => 1) := by
  obtain ⟨d, hd, hs, hm, he⟩ := hard_small_datum (k := Kernel.hard) rfl
    (datum_phase_sobolev Kernel.hard 1) SmallData.threshold_pos hε
  exact ⟨d, hd, hs, hm, he, focused_solution _ hd hs,
    hard_mixed_blowup rfl (focused_sobolev_loss Kernel.hard hd hs).1⟩

/-- Local Hölder loss and divergent density for the constant kernel. -/
theorem constant_kernel_blowup (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    HolderBreakdown (focused Kernel.constant d) ∧
      Tendsto (fun t => density (focused Kernel.constant d) t 0) (𝓝[<] 1) atTop :=
  ⟨(focused_sobolev_loss Kernel.constant hd hs).2 rfl,
    (focused_isMildFixedPoint Kernel.constant hd hs).density_atTop hd hs rfl⟩

end BoltzmannBlowup
