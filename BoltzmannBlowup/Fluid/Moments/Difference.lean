module

public import BoltzmannBlowup.Fluid.Moments.Collision
public import BoltzmannBlowup.Fluid.Mild.Kernel

/-!
# Global moment bounds for differences of collision sources

For `eq:integrated` in §5 a second local moment of the entire
solution need not be bounded uniformly in space. Decompose the
sum of the two inputs into a globally integrable part and a
background with bounded local moment. Their contributions are
controlled by distinct bounds on the mass of the difference.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open Energy

variable {j A B a b D d : ℝ} {f g : Vel → ℝ}

/-- A nonnegative-order moment bound controls the gain integrands
for almost every output velocity. -/
theorem gain_int_ae (hf : Integrable f) (hg : Integrable g) :
    ∀ᵐ v, Integrable (QplusTerm f g v) collisionMeasure :=
  (after_preserving.integrable_comp_of_integrable (hf.mul_prod hg)).prod_right_ae

/-- Polarize the signed collision source almost everywhere. -/
theorem difference_ae (hf : Integrable f) (hg : Integrable g) :
    ∀ᵐ v, (Q f f - Q g g) v = Q (f - g) (f + g) v := by
  filter_upwards [gain_int_ae hf hf, gain_int_ae hg hg, gain_int_ae hf hg, gain_int_ae hg hf]
    with v hff hgg hfg hgf
  have h₁ : mass (f - g) = mass f - mass g := integral_sub hf hg
  have h₂ : mass (f + g) = mass f + mass g := integral_add hf hg
  simp only [Pi.sub_apply, Q, Pi.add_apply, h₁, h₂, ← Mild.Qplus_difference hff hgg hfg hgf]
  ring

namespace VBound

/-- The local bound for a difference, splitting the estimate on the
second input into two terms of different spatial behaviour. -/
theorem difference (hf : VBound 0 f a) (hg : VBound 0 g b)
    (hL : VBound j (f - g) A) (hD : VBound 0 (f - g) d)
    (hS : VBound j (f + g) (B + D)) (hB : 0 ≤ B) (hV : 0 ≤ D)
    (h₀ : 0 ≤ j) (h₂ : j ≤ 2) :
    VBound j (Q f f - Q g g) (2 * ((a + b + D) * A + d * B)) := by
  have hd' : VBound 0 (f - g) (min d A) :=
    ⟨hD.measurable, hD.integrable, le_min hD.le (hL.lower h₀).le⟩
  have h := hL.collide hd' hS (hf.add hg) h₀ h₂
  have hq (u : Vel → ℝ) (hu : Measurable u) : Measurable (Q u u) :=
    measurable_Q (f := fun _ : Vel => u) (g := fun _ : Vel => u)
      (hu.comp measurable_snd) (hu.comp measurable_snd) measurable_id
  refine of_le ((hq f hf.measurable).sub (hq g hg.measurable)) h.integrable ?_ (h.le.trans ?_)
  · filter_upwards [difference_ae (hf.int le_rfl) (hg.int le_rfl)] with v hv
    simp only [vWeight, hv, le_refl]
  · linarith only [mul_le_mul_of_nonneg_right (min_le_left d A) hB,
      mul_le_mul_of_nonneg_right (min_le_right d A) hV]

end VBound

namespace Bound

variable {F G R V : Vel → Vel → ℝ}

/-- Global weighted difference estimate. Here `R` is integrable in
space while the background `V` has a uniform velocity moment. -/
theorem difference (hL : Bound j (F - G) A) (hR : Bound j R B)
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hf : ∀ x, VBound 0 (F x) a) (hg : ∀ x, VBound 0 (G x) b)
    (hD : ∀ x, VBound 0 ((F - G) x) d) (hV : ∀ x, VBound j (V x) D)
    (he : F + G = R + V) (h₀ : 0 ≤ j) (h₂ : j ≤ 2) :
    Bound j (collision F F - collision G G) (2 * ((a + b + D) * A + d * B)) := by
  have hi := hL.moment_int.const_mul (a + b + D)
  have hu := hR.moment_int.const_mul d
  refine of_slices ((measurable_collision hF hF).sub (measurable_collision hG hG))
    ((hi.add hu).const_mul 2) ?_ ?_
  · filter_upwards [hL.slices, hR.slices] with x hl hr
    refine (hf x).difference (hg x) hl (hD x) ?_ (moment_nonneg _ _) (hV x).nonneg h₀ h₂
    change VBound j ((F + G) x) _
    rw [he]
    exact hr.add (hV x)
  · rw [integral_const_mul, integral_add' hi hu, integral_const_mul, integral_const_mul,
      ← hL.phase_eq, ← hR.phase_eq]
    have hn := add_nonneg (add_nonneg (hf 0).nonneg (hg 0).nonneg) (hV 0).nonneg
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hL.le hn)
        (mul_le_mul_of_nonneg_left hR.le (hD 0).nonneg)) zero_le_two

/-- A signed source after subtraction of the background gas. -/
theorem perturb (hL : Bound j (F - G) A)
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    (hf : ∀ x, VBound 0 (F x) a) (hg : ∀ x, VBound j (G x) b)
    (h₀ : 0 ≤ j) (h₂ : j ≤ 2) :
    Bound j (collision F F - collision G G) (4 * (a + 2 * b) * A) := by
  have hd (x : Vel) : VBound 0 ((F - G) x) (a + b) := by
    have h := (hf x).add (((hg x).lower h₀).scale (-1))
    simp only [abs_neg, abs_one, one_mul, neg_mul] at h
    rw [Pi.sub_apply, sub_eq_add_neg]
    exact h
  have he : F + G = F - G + (G + G) := by abel
  refine (hL.difference hL hF hG hf (fun x => (hg x).lower h₀) hd
    (fun x => (hg x).add (hg x)) he h₀ h₂).widen ?_
  exact le_of_eq (by ring)

end Bound

end BoltzmannBlowup.Fluid.Moments
