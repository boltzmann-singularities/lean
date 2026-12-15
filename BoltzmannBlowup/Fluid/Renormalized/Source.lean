module

public import BoltzmannBlowup.Fluid.Renormalized.Pair
public import BoltzmannBlowup.Fluid.Renormalized.Young
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Normalised collision sources and their local production bound

In the compactness argument for Remark 4, `sec:conclude`, the
production controls the high-ratio part of the signed collision
source. Theorem `source_bound` leaves an arbitrarily small multiple
of production and an integrable error depending on the local mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {f : Vel → ℝ} {v : Vel} {C η : ℝ} {Γ γ : ℝ → ℝ}

/-- Entropy production integrated in the partner velocity and angle. -/
def partialProduction (f : Vel → ℝ) (v : Vel) :=
  ∫ p, Moments.production f (v,p) ∂collisionMeasure

/-- The scattering law has mass one. -/
theorem partner_mass (hi : Integrable f) :
    (∫ p : CollisionSpace, f p.1 ∂collisionMeasure) = Fluid.mass f := by
  change (∫ p : CollisionSpace, f p.1 ∂volume.prod scattering) = _
  rw [integral_prod _ (hi.comp_fst scattering)]
  simp [Fluid.mass]

/-- Reconstruct the signed collision integral before integrating in
the partner velocity and angle. -/
theorem collision_signed (hi : Integrable f)
    (hq : Integrable (QplusTerm f f v) collisionMeasure) :
    Q f f v = ∫ p, QplusTerm f f v p - f v * f p.1 ∂collisionMeasure := by
  rw [Mild.Q_self, integral_sub hq ((hi.comp_fst scattering).const_mul _),
    integral_const_mul,partner_mass hi]
  rfl

/-- The frequency cap is allowed to vary with time and position. -/
theorem source_bound (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ D > (0:ℝ), ∀ {f : Vel → ℝ} {v : Vel} {k g : ℝ},
      (∀ w, 0 < f w) → Integrable f →
      Integrable (QplusTerm f f v) collisionMeasure →
      Integrable (fun p => Moments.production f (v,p)) collisionMeasure →
      k ∈ Icc 0 1 → |g| ≤ C / Real.sqrt (1+f v) →
      |k*g*Q f f v| ≤ η * (k * partialProduction f v) + D * Fluid.mass f := by
  obtain ⟨D,hD,hd⟩ := uniform_pair hC hη
  refine ⟨D,hD,fun {f v k g} hf hi hq hp hk hg => ?_⟩
  have hh := hi.comp_fst scattering
  let r (p : CollisionSpace) := k*g*(QplusTerm f f v p - f v * f p.1)
  have hr : Integrable r collisionMeasure := (hq.sub (hh.const_mul _)).const_mul _
  have he : k*g*Q f f v = ∫ p, r p ∂collisionMeasure := by
    unfold r
    rw [collision_signed hi hq,integral_const_mul]
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm r).trans ?_
  refine (integral_mono hr.norm (((hp.const_mul k).const_mul η).add (hh.const_mul D))
    (fun p => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact hd (mul_pos (hf _) (hf _)) (hf _) (hf _) hk hg
  · rw [integral_add' ((hp.const_mul k).const_mul η) (hh.const_mul D),
      integral_const_mul,integral_const_mul,integral_const_mul,partner_mass hi]
    exact le_rfl

/-- The normalisation of the Maxwellian bounds it pointwise by one. -/
theorem maxwell_le_one (v : Vel) : M v ≤ 1 := by
  refine (maxwell_le v).trans ?_
  simpa [M] using (Real.rpow_le_one_of_one_le_of_nonpos
    (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
    (show -(3:ℝ)/2 ≤ 0 by norm_num))

/-- Every GSR normaliser has the decay needed for `source_bound`,
with a constant independent of the velocity. -/
theorem Normalizer.multiplier (h : Normalizer Γ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v a, 0 ≤ a → |γ (a / M v)| ≤ C / Real.sqrt (1+a) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  refine ⟨C,hC,fun v a ha => ?_⟩
  have hv := M_pos v
  have hh := hc (a / M v) (div_nonneg ha hv.le)
  refine hh.trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
  exact Real.sqrt_le_sqrt (add_le_add le_rfl
    (le_div_iff₀ hv |>.mpr (mul_le_of_le_one_right ha (maxwell_le_one v))))

end BoltzmannBlowup.Fluid.Renormalized
