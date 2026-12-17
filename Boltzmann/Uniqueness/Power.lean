module

public import Boltzmann.Uniqueness.Criterion
public import Boltzmann.Uniqueness.Line
public import Boltzmann.Uniqueness.Bilinear

/-!
# Applying the bilinear and geometric estimates to §6

The power kernel satisfies the same coefficient bounds as the radial
regularisations. The general bilinear estimate therefore applies to both
mixed terms before passing to the angular limit.

Section 6 (`sec:consequences`). See `Uniqueness.power_bilinear` and
`Uniqueness.unique_noncutoff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open Geometry Set MeasureTheory

variable {p γ s t A : ℝ} {N : Bool} {L : AngularLaw s N} {x v : Vel} {g : Vel → ℝ}

/-- A comparison profile is the first factor in the bilinear estimate. -/
theorem Profile.velocityBound (hg : Profile p t x A g) :
    VelocityBound p 0 t x A (fun w => |g w|) :=
  ⟨hg.nonneg, fun _ => abs_nonneg _, by simpa only [pow_zero, mul_one] using hg.bound⟩

/-- The real-valued profile can equally be estimated with the norm. -/
theorem Profile.velocityNorm (hg : Profile p t x A g) :
    VelocityBound p 0 t x A (fun w => ‖g w‖) := by
  simpa only [Real.norm_eq_abs] using hg.velocityBound

/-- The noncutoff comparison profile supplies exactly the Taylor hypotheses. -/
theorem RegularProfile.velocityTaylor (hg : RegularProfile N p t x v A g) (hN : N = true) :
    VelocityTaylor p 0 t x v A g :=
  ⟨hg.toProfile.velocityNorm, (hg.derivatives hN).1,
    by simpa only [pow_zero, mul_one] using (hg.derivatives hN).2⟩

/-- The uniform estimate for hard truncations of the limiting power kernel. -/
theorem power_bilinear (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ Bilinear p γ s A C := by
  obtain ⟨K, hK, ha⟩ := power_control hp.γ_gt hp.γ_le
  obtain ⟨C, hC, hc⟩ := carlemanCost_bound (B := ℝ) hp A
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro t ht ht' x v Cg Ch g h hg hh b _
  have hW := W_pos p t x v
  have hD := zero_lt_one.trans_le (one_le_collisionWeight p γ s A t x v)
  have h₁ := hg.nonneg
  have h₂ := hh.nonneg
  apply abs_carleman_le (by positivity)
  have hcost := hc (Measure.restrict_le_self (s := Icc b 1)) ha ht (fun _ => ht')
    hg.velocityBound hh.toProfile.velocityNorm hh.continuous hh.velocityTaylor
    (Nat.zero_le (ell p γ s))
  simpa only [Nat.zero_add, pow_zero, mul_one] using hcost

variable {α : Type*} {F : α → Gas} {ε : α → ℝ} {d : α → Vel → Vel → ℝ} {η : ℝ} {D : Gas}

/-- The full uniqueness conclusion for singular angular laws, with the
amplitude threshold chosen only from the data of the constructed family. -/
theorem unique_noncutoff {L : AngularLaw s true} (hp : Parameters p γ s true)
    (hε : ∀ a, 0 < ε a) (hwords : UniformWords p η ε F D)
    (hf : ∀ a, Solves γ L.μ (d a) (F a)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a, ε a ≤ ε₀ → UniqueSolution p γ L.μ true (d a) (F a) := by
  obtain ⟨ξ, hξ, hpξ, _⟩ := hp.exists_margin
  have hq := hp.weaken hpξ
  obtain ⟨C, hC, hbil⟩ := power_bilinear hq L
  have hB : 0 < 16 / (1 - eta (p - ξ) γ s) := div_pos (by norm_num) (sub_pos.mpr hq.eta_lt_one)
  apply unique_family hp hξ hpξ hC hbil hB _ hε ⟨hwords.smooth, hwords.words⟩ hf
  rw [collisionWeight_noncutoff]
  exact line_E hq.eta_nonneg hq.eta_lt_one

end Boltzmann.Uniqueness
