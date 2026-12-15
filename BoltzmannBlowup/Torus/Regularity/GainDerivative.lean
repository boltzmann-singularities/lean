module

public import BoltzmannBlowup.Torus.Regularity.GainNear
public import BoltzmannBlowup.Torus.Regularity.DistantBound

/-!
# The derivative estimate for the truncated gain (§3.2, `eq:dergain`)

`gainDeriv_trunc_bound`: the estimate (3.2) for the truncations
`gainDerivTrunc h l n` of the bilinear gain, uniformly in the truncation:
`|∂_x^α Z^λ Q⁺_n(h,l)| ≤ C_S D(V)^{|α|} P_*(V) ∑_{i ≤ j} N_i(h) N_{j-i}(l)`,
`j = |α| + |λ|`, in the moving frame with the position directions rescaled by
`D(V)⁻¹`. The truncated gain is split smoothly at `|q|/V ∈ [8,16]`, `V` the
bracket of the evaluation point (`gainDeriv_part_split`): the near part is
`gainDeriv_near_bound`, the far part is `gainDeriv_distant_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The estimate (3.2) for the far part `|q| ≥ 8V` of the truncated
bilinear gain, the cutoff being frozen at the bracket `V` of the evaluation
point `w`, uniformly in the truncation `n` (proved as `distant_bound`).
Proof (§3.2, "On `|q| ≥ 8V`"): position derivatives are written as
`τ⁻¹(∇_v - Z)`; the outgoing velocities are swapped so that the faster one is
fixed in Carleman's representation in the rotated variables of
`Regularity.CarlemanFastRep` (`distant_part_split`, `distant_rep`); derivatives are taken under
the integral (`Regularity.DistantBound`), bounded by the rescaled jet bound `distant_jet`, and the
resulting weight is integrated by `distant_lint_bound` and the counting estimate
`distant_count` (plane estimate for `W_*`, shell masses, dyadic sums). -/
theorem gainDeriv_distant_bound : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ h l : Gas, PhaseRegular h →
    PhaseRegular l → ∀ t ∈ Icc 0 S, jetNorm h t ≠ ⊤ → jetNorm l t ≠ ⊤ →
    ∀ (n j : ℕ), j ≤ 8 → ∀ w : Vel × Vel,
      ‖(iteratedFDeriv ℝ j (gainDerivPart (fun q => 1 - gainDerivCut (bracket w.2) q) h l n t)
          w).compContinuousLinearMap (fun _ => frameScale (D w.2)⁻¹)‖ ≤
        C * Pstar w.2 * ∑ i ∈ Finset.range (j + 1),
          (volterraNorm i h t).toReal * (volterraNorm (j - i) l t).toReal :=
  distant_bound

/-- The estimate `eq:dergain` (3.2) for the truncated bilinear gain, uniformly
in the truncation `n`: the near part `gainDeriv_near_bound` and the far part
`gainDeriv_distant_bound`. -/
theorem gainDeriv_trunc_bound : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ h l : Gas, PhaseRegular h →
    PhaseRegular l → ∀ t ∈ Icc 0 S, jetNorm h t ≠ ⊤ → jetNorm l t ≠ ⊤ →
    ∀ (n j : ℕ), j ≤ 8 → ∀ w : Vel × Vel,
      ‖(iteratedFDeriv ℝ j (movingFrame (gainDerivTrunc h l n) t) w).compContinuousLinearMap
          (fun _ => frameScale (D w.2)⁻¹)‖ ≤
        C * Pstar w.2 * ∑ i ∈ Finset.range (j + 1),
          (volterraNorm i h t).toReal * (volterraNorm (j - i) l t).toReal := by
  intro S hS
  obtain ⟨C₁, hC₁, hnear⟩ := gainDeriv_near_bound S hS
  obtain ⟨C₂, hC₂, hfar⟩ := gainDeriv_distant_bound S hS
  refine ⟨C₁ + C₂, by positivity, fun h l hh hl t htS hfh hfl n j hj w => ?_⟩
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨htS.1, lt_of_le_of_lt htS.2 hS⟩
  set V := bracket w.2
  have hc₂ : Continuous (fun q : Vel => 1 - gainDerivCut V q) :=
    continuous_const.sub (gainDerivCut_continuous V)
  have hsplit : movingFrame (gainDerivTrunc h l n) t =
      gainDerivPart (gainDerivCut V) h l n t + gainDerivPart (fun q => 1 - gainDerivCut V q) h l n t := by
    funext z
    rw [gainDeriv_rep, gainDeriv_part_split hh hl ht n V z]
    rfl
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
  have hd : iteratedFDeriv ℝ j (movingFrame (gainDerivTrunc h l n) t) w =
      iteratedFDeriv ℝ j (gainDerivPart (gainDerivCut V) h l n t) w +
        iteratedFDeriv ℝ j (gainDerivPart (fun q => 1 - gainDerivCut V q) h l n t) w := by
    rw [hsplit]
    exact iteratedFDeriv_add_apply
      ((gainDeriv_part_deriv (gainDerivCut_continuous V) hh hl ht n).1.contDiffAt.of_le hj')
      ((gainDeriv_part_deriv hc₂ hh hl ht n).1.contDiffAt.of_le hj')
  have hadd := map_add (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => frameScale (D w.2)⁻¹))
    (iteratedFDeriv ℝ j (gainDerivPart (gainDerivCut V) h l n t) w)
    (iteratedFDeriv ℝ j (gainDerivPart (fun q => 1 - gainDerivCut V q) h l n t) w)
  simp only [ContinuousMultilinearMap.compContinuousLinearMapL_apply] at hadd
  rw [hd, hadd]
  refine (norm_add_le _ _).trans ?_
  have h1 := hnear h l hh hl t htS hfh hfl n j hj w
  have h2 := hfar h l hh hl t htS hfh hfl n j hj w
  calc _ ≤ C₁ * Pstar w.2 * _ + C₂ * Pstar w.2 * _ := add_le_add h1 h2
    _ = _ := by ring

end BoltzmannBlowup.Torus
