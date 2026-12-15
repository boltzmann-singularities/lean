module

public import BoltzmannBlowup.Torus.Global.LocalCore

/-!
# The rescaled iteration of §5.1: common facts

For the local extension of §5.1 (`sec:global`). For `l` below a threshold
depending only on `d` and `A`, the hypotheses `LocalSolSetup` of the rescaled
iteration hold (`localRescaled_setup`, the choice made in
`local_cauchy_proof`). The Picard iterates of the rescaled slab map then lie
in the weighted ball of `localSolWeight t₀ l` and converge to
`localSolScaled l f₀` geometrically in the weighted norm
(`LocalSolSetup.localRescaled_iter_spec`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The threshold of the local problem: for `l` below it the rescaled iteration is set up,
with the constants of `localSol_density_late` and `localSol_gain_late`. -/
theorem localRescaled_setup (d A M : ℝ) (hd : 0 < d) : ∃ Cd Cg h : ℝ, 0 < h ∧ ∀ l : ℝ, 0 < l → l ≤ h →
    ∀ t₀ : ℝ, 2 ≤ t₀ → ∀ f₀ : Vel → Vel → ℝ, LocalData d A M t₀ f₀ →
      LocalSolSetup d A M Cd Cg t₀ l f₀ := by
  obtain ⟨Cd, hCd, hden⟩ := localSol_density_late
  obtain ⟨Cg, hCg, hgain⟩ := localSol_gain_late
  have hmA : 0 < max A 1 := lt_max_of_lt_right one_pos
  set l₀ := 1 / (16 * (max A 1 * d) * (2 * Cd + 2 * Cg + 1)) with hl₀
  refine ⟨Cd, Cg, l₀, by positivity, fun l hl hl0 t₀ ht₀ f₀ hf₀ => ?_⟩
  have hA := hf₀.localSol_A_pos hd
  have hsmall : 16 * (l * A * d) * (2 * Cd + 2 * Cg + 1) ≤ 1 := by
    have e : 16 * (l₀ * max A 1 * d) * (2 * Cd + 2 * Cg + 1) = 1 := by
      rw [hl₀]; field_simp
    refine le_trans ?_ e.le
    gcongr
    exact le_max_left _ _
  exact ⟨hd, ht₀, hl, hCd.le, hCg.le, hden, hgain, hf₀, hsmall⟩

namespace LocalSolSetup

variable {d A M Cd Cg t₀ l : ℝ} {f₀ : Vel → Vel → ℝ}

/-- The Picard iterates of the rescaled slab map lie in the weighted ball. -/
theorem localRescaled_iter_ball (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) :
    WBall (localSolWeight t₀ l) (2 * (l * A * d)) (picard (slabMap (localSolDatum l f₀)) n) := by
  induction n with
  | zero =>
    refine ⟨measurable_const, fun t x v => ?_⟩
    show (0 : ℝ) ∈ Icc 0 (2 * (l * A * d) * localSolWeight t₀ l t x v)
    have := hs.lineWeight.pos t x v
    have := hs.amp_pos
    exact ⟨le_rfl, by positivity⟩
  | succ n ih =>
    exact slabMap_ball hs.lineWeight (by linarith [hs.hCd]) (by linarith [hs.hCg])
      hs.localSolDatum_continuous hs.localSolDatum_bound hs.amp_pos (by have := hs.small; linarith) _ ih

/-- The Picard iterates converge to the rescaled solution, geometrically in the weighted
norm. -/
theorem localRescaled_iter_spec (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    (∀ t x v, Tendsto (fun n => picard (slabMap (localSolDatum l f₀)) n t x v) atTop
      (𝓝 (localSolScaled l f₀ t x v))) ∧
    ∀ n, WGap (localSolWeight t₀ l) (2 * (2 * (l * A * d)) * (1 / 2) ^ n)
      (picard (slabMap (localSolDatum l f₀)) n) (localSolScaled l f₀) := by
  have hsm : 16 * (l * A * d) * (2 * Cd + 2 * Cg + 1) ≤ 1 := hs.small
  obtain ⟨f, -, -, hlim, hrate⟩ := wball_iteration hs.lineWeight.pos
    (by have := hs.amp_pos; positivity : (0 : ℝ) ≤ 2 * (l * A * d))
    (slabMap (localSolDatum l f₀))
    (slabMap_ball hs.lineWeight (by linarith [hs.hCd]) (by linarith [hs.hCg])
      hs.localSolDatum_continuous hs.localSolDatum_bound hs.amp_pos (by linarith))
    (slabMap_contract hs.lineWeight (by linarith [hs.hCd]) (by linarith [hs.hCg])
      hs.localSolDatum_bound hs.amp_pos (by linarith))
  have hf : localSolScaled l f₀ = f := by
    funext t x v
    exact (hlim t x v).limUnder_eq
  rw [hf]
  exact ⟨hlim, hrate⟩

end LocalSolSetup

end BoltzmannBlowup.Torus
