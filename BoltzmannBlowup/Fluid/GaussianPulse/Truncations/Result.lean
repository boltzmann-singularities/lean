module

public import BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Finite
public import BoltzmannBlowup.Fluid.GaussianPulse.Preparation.Main
public import BoltzmannBlowup.Fluid.TruncatedJets.Main

/-!
# Passage to the limit for actual Gaussian truncations

Section 5.2, `eq:datum` and `eq:control`. Choose the lower cutoff before
the regular background and the perturbation parameters. For any given
solutions with the specified initial traces and a common envelope, the
ordinary and moving initial estimates combine with the full-slab bounds
for each fixed upper cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Truncations

open Pulse
open BoltzmannBlowup.Fluid.Regular (parameters)

variable {ε T U B c δ d a : ℝ} {S : Packets} {N : ℕ} {u : Field}
  {G : ℝ → Gas} {F : Gas} {b : Bool}

/-- The compensated initial traces converge in the stronger weight. -/
theorem initial_limit {A : Gas} {P : ℕ → Gas} (hε : 0 < ε) (hT : 0 < T)
    (hd : d ∈ Icc (-(1:ℝ)/256) (1/128)) (hf : Mild.Initial ε T A (series ε T S d N) F)
    (hp : ∀ j, Mild.Initial ε T A (segment ε T S d N j) (P j)) :
    ∀ η > (0:ℝ), ∀ᶠ j in atTop, ∀ x v,
      |P j 0 x v - F 0 x v| ≤ η * Classical.weight ε T 0 x v := by
  intro η hη
  have hc := Real.exp_pos (T / ε^2)
  filter_upwards [segment_approx S hε hT N hd (div_pos hη hc)] with j hj x v
  rw [hp j x v,hf x v,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left (hj x v) hc.le).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.rpow_nonneg (bracket_pos _).le _)) hη.le

/-- For any solutions driven by the given cuts with a common transported
bound, all weighted derivative conclusions hold. The threshold is
independent of the background, its parameter and the common bound. -/
theorem result (S : Packets) (hε : 0 < ε) (hT : 0 < T)
    (hd : d ∈ Icc (-(1:ℝ)/256) (1/128)) :
    ∀ᶠ N in atTop, ∀ {U B δ a : ℝ} {G : ℝ → Gas} {u : Field} {F : Gas} {P : ℕ → Gas},
      T ≤ U → U ≤ T+1 → 0 < B → Regular.Background ε T U δ u G → a ∈ parameters ε →
      Mild.Initial ε T (G a) (series ε T S d N) F → Mild.Solution ε T U B F →
      (∀ j, Mild.Initial ε T (G a) (segment ε T S d N j) (P j)) →
      (∀ j, Mild.Solution ε T U B (P j)) → TruncatedJets.Result ε T U F P := by
  filter_upwards [Data.eventually_valid S,prepared_of_rapid S hε hT hd]
    with N hv hprep U B δ a G u F P hTU hU hB hg ha hi hf hj hp
  have hA := (TruncatedJets.regular_slab hg.toRegularFamily ha).rapid
    (show (0:ℝ) ∈ Icc 0 U from ⟨le_rfl,hT.le.trans hTU⟩)
  obtain ⟨R,hR,hs⟩ := hg.support
  have hD := hprep hA ⟨R,hR,hs a ha⟩ _ (Real.exp_pos _) hi
  refine TruncatedJets.result_of_data hε hT hTU hU hB hf hp
    (TruncatedJets.replace_data hD ?_) ?_ (initial_limit hε hT hd hi hj)
  · exact fun j => funext fun x => funext fun v => hj j x v
  · exact fun j => finite hε hT hTU hU hd.2 hv hg ha hB j (hj j) (hp j)

end BoltzmannBlowup.Fluid.GaussianPulse.Truncations
