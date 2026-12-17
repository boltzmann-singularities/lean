module

public import Boltzmann.Construction.Commute
public import Boltzmann.Construction.Cost
public import Boltzmann.Geometry.LargeCutoff

/-!
# Fixed-n operator theorem

Section 4 before (4.4) `eq:bilin`. The soft-potential estimate bounds all radial
orders at fixed truncation. Together with the differentiation and product measure
arguments, this verifies every hypothesis of `SmoothKernel` for the actual
Carleman operators used to construct the approximations.

Main declarations
* `fixed_carleman_bound`
* `regularQ_smooth`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set Geometry

variable {p γ n t K C D : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {a : ℝ → ℝ} {f g : Gas}

/-- The pointwise velocity bound at order zero on any controlled slice. -/
theorem velocityBound_zero (hC : 0 ≤ C) (hf : SliceBound p t C f) (x : Vel) :
    VelocityBound p 0 t x C (fun w => |f t x w|) :=
  ⟨hC, fun _ => abs_nonneg _, fun w => by simpa using hf x w⟩

/-- Absolute bilinear control at each finite regularisation, with a
constant allowed to depend on that regularisation. -/
theorem fixed_carleman_bound (hp : 5 < p) (hl : -3 < γ) (hu : γ ≤ 0)
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (ha : RadialControl a γ K) (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {t C D : ℝ} {f g : Gas}, 0 ≤ C → 0 ≤ D →
      Continuous (fun z : Vel × Vel => g t z.1 z.2) →
      SliceBound p t C f → SliceBound p t D g → ∀ x v,
      |carleman a μ (f t x) (g t x) v| ≤ B * C * D * W p t x v := by
  obtain ⟨A,hA,he⟩ := large_soft hp hl hu hμ
  refine ⟨2*K*A, by positivity, ?_⟩
  intro t C D f g hC hD hc hf hg x v
  have hW := W_pos p t x v
  have hc' : Continuous (g t x) := hc.comp (continuous_const.prodMk continuous_id)
  have hg' : VelocityBound p 0 t x D (fun w => ‖g t x w‖) := velocityBound_zero hD hg x
  have hcost := carlemanCost_cutoff ha hμ (velocityBound_zero hC hf x) hg' hc' (l := 0)
    (by norm_num) v
  apply abs_carleman_le (by positivity)
  refine hcost.trans ((mul_le_mul_right (he t x v) _).trans ?_)
  rw [← ENNReal.ofReal_mul (bilinearScale_nonneg ha.nonneg hC hD _ _ _ _ _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [bilinearScale, Nat.add_zero, pow_zero, mul_one]
  exact le_of_eq (by ring)

/-- The full smooth-kernel hypotheses for any finite angular restriction
and any positive radial cutoff. -/
theorem regularQ_smooth (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1) (hn : 0 < n)
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) : SmoothKernel p (regularQ γ μ n) := by
  have hp' : 3 < p := by linarith
  have hl : -3 < min γ 0 := lt_min hγ (by norm_num)
  have hu := min_le_right γ (0 : ℝ)
  refine ⟨fun j _ _ _ _ _ hf hg => regularQ_congr γ μ n j hf hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t _ f g h hf hg hh
    obtain ⟨_, _, ha⟩ := radialWord_control_fixed hγ hγ' j hn
    funext x v
    exact Fixed.sub_left hp' hl hu hμ ha hf hg hh x v
  · intro j t _ f g h hf hg hh
    obtain ⟨_, _, ha⟩ := radialWord_control_fixed hγ hγ' j hn
    funext x v
    exact Fixed.sub_right hp' hl hu hμ ha hf hg hh x v
  · intro j
    obtain ⟨_, hK, ha⟩ := radialWord_control_fixed hγ hγ' j hn
    obtain ⟨B,hB,h⟩ := fixed_carleman_bound hp hl hu hμ ha hK
    exact ⟨B,hB,fun _ _ _ _ _ _ hC hD _ hc hf hg => h hC hD hc hf hg⟩
  · intro j s T _ _ _ f g hf hg
    obtain ⟨_, _, ha⟩ := radialWord_control_fixed hγ hγ' j hn
    exact Fixed.continuousOn hp' hl hu hμ ha hf hg
  · intro j t _ f g hf hg
    exact Fixed.regularQ_differentiable hp' hγ hγ' hn hμ j hf hg
  · intro j t _ f g hf hg Z
    exact Fixed.regularQ_commutes hp' hγ hγ' hn hμ j hf hg Z

end Boltzmann
