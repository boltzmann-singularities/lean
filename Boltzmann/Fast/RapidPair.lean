module

public import Boltzmann.Fast.RapidAngular

/-!
# Rapid velocity decay under the collision operator

For §5 an extra three powers on the slow factor absorb the growth of
the kernel and eight further powers on the fast factor give absolute
integrability. The constants are uniform on the common neighbourhood
of the two input estimates. The translation identities then give the
same bounds for every phase derivative.

Section 5 (`sec:limit`). See `Fast.decay_pair` and `Fast.rapid_pair`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory

/-- An integrable majorant, translated in the possible local singularity only. -/
def rapidKernel (γ : ℝ) (v z : Vel) : ℝ :=
  2 * localPower γ 0 (z - v) + 16 * bracket z ^ (-(5 : ℝ))

/-- Constant coming from the finite second angular moment. -/
def rapidFactor (q C D : ℝ) (μ : Measure ℝ) : ℝ :=
  C * 8 * D * 4 ^ (q + 3) * ∫ ρ, ρ ^ 2 ∂μ

variable {p γ s q C D : ℝ} {N : Bool} {f g : Vel → ℝ}

/-- Uniform integration of the rapid kernel. -/
theorem rapidKernel_integral (hγ : -3 < γ) (v : Vel) :
    Integrable (rapidKernel γ v) ∧
      (∫ z, rapidKernel γ v z) = ∫ z, rapidKernel γ 0 z := by
  have h₀ (w : Vel) := ((integrable_localPower hγ 0).comp_sub_right w).const_mul (2 : ℝ)
  have h₁ := (integrable_bracket_rpow_neg (show 3 < (5 : ℝ) by norm_num)).const_mul (16 : ℝ)
  refine ⟨(h₀ v).add h₁, ?_⟩
  unfold rapidKernel
  rw [integral_add (h₀ v) h₁, integral_add (h₀ 0) h₁, integral_const_mul,
    integral_sub_right_eq_self, integral_const_mul 2 (fun z => localPower γ 0 (z - 0)),
    integral_sub_right_eq_self]

/-- The remaining radial convolution loses at most three powers of V. -/
theorem radial_rapid (hγ : γ ≤ 1) (v z : Vel) :
    ‖z - v‖ ^ γ * (1 + ‖z - v‖ ^ 2) * bracket z ^ (-(8 : ℝ)) ≤
      bracket v ^ 3 * rapidKernel γ v z := by
  have hz := bracket_pos z
  have hv := bracket_pos v
  have hn := localPower_nonneg γ 0 (z - v)
  unfold rapidKernel
  rcases le_total ‖z - v‖ 1 with h | h
  · have h₁ : 1 + ‖z - v‖ ^ 2 ≤ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
    have h₂ := Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket z)
      (by norm_num : -(8 : ℝ) ≤ 0)
    refine (mul_le_of_le_one_right (by positivity) h₂).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_bracket v)))
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [localPower, indicator_of_mem (mem_ball_zero_iff.mpr
      (show ‖z - v‖ < 0 + 2 by linarith)), mul_comm 2]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  · have h₁ : ‖z - v‖ ^ γ ≤ ‖z - v‖ :=
      (Real.rpow_le_rpow_of_exponent_le h hγ).trans_eq (Real.rpow_one _)
    have h₂ : 1 + ‖z - v‖ ^ 2 ≤ 2 * ‖z - v‖ ^ 2 := by linarith [one_le_pow₀ h (n := 2)]
    have h₃ : ‖z - v‖ ≤ 2 * bracket v * bracket z := by
      linarith only [Geometry.norm_sub_le_brackets z v,
        le_mul_of_one_le_left hz.le (one_le_bracket v),
        le_mul_of_one_le_right hv.le (one_le_bracket z)]
    rw [mul_add (bracket v ^ 3)]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ ‖z - v‖ * (2 * ‖z - v‖ ^ 2) * bracket z ^ (-(8 : ℝ)) := by gcongr
      _ = 2 * ‖z - v‖ ^ 3 * bracket z ^ (-(8 : ℝ)) := by ring
      _ ≤ 2 * (2 * bracket v * bracket z) ^ 3 * bracket z ^ (-(8 : ℝ)) := by gcongr
      _ = bracket v ^ 3 * (16 * bracket z ^ (-(5 : ℝ))) := by
        have he : bracket z ^ 3 * bracket z ^ (-(8 : ℝ)) = bracket z ^ (-(5 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hz]
          norm_num
        rw [← he]
        ring

/-- Algebraic allocation of the extra velocity powers. -/
theorem shift_allocation (q C D : ℝ) (v z : Vel) :
    C * bracket z ^ (-(q + 3 + 8)) * shiftedCost (q + 3) D v z =
      C * D * 4 ^ (q + 3) * bracket v ^ (-(q + 3)) * bracket z ^ (-(8 : ℝ)) := by
  have he : bracket z ^ (-(q + 3 + 8)) * bracket z ^ (q + 3) =
      bracket z ^ (-(8 : ℝ)) := by
    rw [← Real.rpow_add (bracket_pos z)]
    ring_nf
  rw [shiftedCost, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (bracket_pos z).le, ← he]
  ring

variable (L : AngularLaw s N)

/-- Pointwise bound on the velocity integrand with arbitrarily high decay. -/
theorem integrand_decay (hp : Parameters p γ s N)
    (hf : VelocityJet (q + 3 + 8) C f) (hg : VelocityJet (q + 3) D g)
    (hq : 0 ≤ q) (v z : Vel) :
    ‖integrand γ L.μ f g v z‖ ≤
      rapidFactor q C D L.μ * bracket v ^ (-q) * rapidKernel γ v z := by
  have hC := hf.nonneg
  have hD := hg.nonneg
  have hv := bracket_pos v
  have hμ : 0 ≤ ∫ ρ, ρ ^ 2 ∂L.μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [integrand, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖z - v‖ ^ γ)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hf.value z) (by positivity))
    (slow_decay hp L hg (by linarith) v z) (norm_nonneg _)
      (mul_nonneg (by positivity) ((norm_nonneg _).trans (hf.value z)))).trans ?_
  calc
    _ = 8 * (C * bracket z ^ (-(q + 3 + 8)) * shiftedCost (q + 3) D v z) *
        (∫ ρ, ρ ^ 2 ∂L.μ) * (‖z - v‖ ^ γ * (1 + ‖z - v‖ ^ 2)) := by ring
    _ = rapidFactor q C D L.μ * bracket v ^ (-(q + 3)) *
        (‖z - v‖ ^ γ * (1 + ‖z - v‖ ^ 2) * bracket z ^ (-(8 : ℝ))) := by
      rw [shift_allocation, rapidFactor]
      ring
    _ ≤ rapidFactor q C D L.μ * bracket v ^ (-(q + 3)) *
        (bracket v ^ 3 * rapidKernel γ v z) :=
      mul_le_mul_of_nonneg_left (radial_rapid hp.γ_le _ _) (by unfold rapidFactor; positivity)
    _ = _ := by
      rw [← mul_assoc, mul_assoc (rapidFactor _ _ _ _), ← Real.rpow_natCast,
        ← Real.rpow_add hv, show -(q + 3) + (↑(3 : ℕ) : ℝ) = -q by push_cast; ring]

/-- Pointwise rapid decay of the collision term. -/
theorem collision_decay (hp : Parameters p γ s N)
    (hf : VelocityJet (q + 3 + 8) C f) (hg : VelocityJet (q + 3) D g)
    (hq : 0 ≤ q) (v : Vel) :
    ‖collision γ L.μ f g v‖ ≤
      (rapidFactor q C D L.μ * (∫ z, rapidKernel γ 0 z)) * bracket v ^ (-q) := by
  obtain ⟨hi, he⟩ := rapidKernel_integral hp.γ_gt v
  rw [← integral_integrand]
  refine (norm_integral_le_of_norm_le (hi.const_mul _)
    (Eventually.of_forall (integrand_decay L hp hf hg hq v))).trans_eq ?_
  rw [integral_const_mul, he, mul_right_comm]

variable {S : Set ℝ} {F G : Gas}

/-- A collision of two rapidly decaying profiles is rapidly decaying at order zero. -/
theorem decay_pair (hp : Parameters p γ s N)
    (hf : LocalRapid S F) (hg : LocalRapid S G) (hq : 0 ≤ q) :
    Decay S q (pair γ L.μ F G) := by
  intro t ht x
  obtain ⟨C, hC⟩ := (hf (q + 3 + 8) (by linarith)).velocity ht x
  obtain ⟨D, hD⟩ := (hg (q + 3) (by linarith)).velocity ht x
  let A := rapidFactor q C D L.μ * (∫ z, rapidKernel γ 0 z)
  refine ⟨|A|, abs_nonneg _, ?_⟩
  filter_upwards [hC, hD] with y hy hy' v
  exact (collision_decay L hp hy hy' hq v).trans
    (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.rpow_nonneg (bracket_pos _).le _))

/-- Every phase derivative of the collision of two rapidly decaying inputs
again decays faster than every power in velocity, locally in (t,x). -/
theorem rapid_pair (hp : Parameters p γ s N)
    (hf : LocalRapid S F) (hg : LocalRapid S G) :
    LocalRapid S (pair γ L.μ F G) := by
  obtain ⟨h, hI⟩ := Pairs.jets L hp (A := LocalRapid S)
    (fun h => h _ (residue_pos hp).le) (fun h i q hq => (h q hq).axis i) (.one hf hg)
  intro q hq
  refine ⟨h, fun I => ?_⟩
  have hd {g} (hg : Pairs γ L.μ S (LocalRapid S) g) : Decay S q g := by
    induction hg with
    | one h k => exact decay_pair L hp h k hq
    | add _ _ ih ik => exact ih.add ik
    | congr _ he ih => exact ih.congr he
  exact hd (hI I)

end Boltzmann.Fast
