module

public import BoltzmannBlowup.Fluid.UniformPerturb.LocalGain

/-!
# Finite differences in the localized collision estimate

For the derivative estimate behind `eq:control`, positivity is used
only in the slice bound. Expand the gain into two separate cross
terms, one for each velocity. For the loss, the density difference
supplies the full spatial decay of the weighted remainder.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}


namespace Fast

variable {K P L t : ℝ} {x y v : Vel}

variable {f g : Vel → ℝ}

private theorem plus_increment (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hf : Slice ε T t B x f) (hg : Slice ε T t B y g)
    (hd : ∀ u, |f u - g u| ≤ a * both ε T K t x y u)
    (hx : Bound (both ε T K t x y) (envelope ε T t x) v C)
    (hy : Bound (both ε T K t x y) (envelope ε T t y) v C)
    (hfx : Bound (envelope ε T t x) (envelope ε T t x) v D)
    (hgy : Bound (envelope ε T t y) (envelope ε T t y) v D) :
    |Qplus f f v - Qplus g g v| ≤ 2*a*B*C := by
  have hf₁ := (hfx.dom hB hB hf.bound hf.bound).integrable hf.measurable hf.measurable
  have hg₁ := (hgy.dom hB hB hg.bound hg.bound).integrable hg.measurable hg.measurable
  have hm : Measurable (f-g) := hf.measurable.sub hg.measurable
  have h₁ := hx.dom (F := f-g) ha hB hd hf.bound
  have h₂ := (hy.dom (F := f-g) ha hB hd hg.bound).swap hm hg.measurable
  have he : QplusTerm f f v - QplusTerm g g v =
      QplusTerm (f-g) f v + QplusTerm g (f-g) v := by
    ext p
    simp only [QplusTerm,Pi.sub_apply,Pi.add_apply]
    ring
  rw [Qplus,Qplus,← integral_sub' hf₁ hg₁,he,
    integral_add' (h₁.integrable hm hf.measurable) (h₂.integrable hg.measurable hm)]
  exact (abs_add_le _ _).trans ((add_le_add h₁.abs_le h₂.abs_le).trans_eq (by ring))

/-- Velocity mass comparison at two positions a unit distance apart. -/
theorem mass_increment (ha : 0 ≤ a) (hA : 0 ≤ A) (hxy : ‖x-y‖ ≤ 1)
    (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ u, |f u - g u| ≤ a * both ε T K t x y u)
    (hx : IntegralBound volume (localWeight ε T K t x) (A * bracket x ^ (-transportB)))
    (hy : IntegralBound volume (localWeight ε T K t y) (A * bracket y ^ (-transportB))) :
    |mass f - mass g| ≤ a * (3*A * bracket y ^ (-transportB)) := by
  rw [mass,mass,← integral_sub hf hg]
  refine (((hx.add hy (measurable_localWeight ..)).dom ha hd).abs_le).trans ?_
  have hs := mul_le_mul_of_nonneg_left (decay_shift transportB_pos.le transportB_lt_one.le hxy) hA
  exact mul_le_mul_of_nonneg_left (by linarith only [hs]) ha

private theorem loss_increment (ha : 0 ≤ a) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hA : 0 ≤ A) (hxy : ‖x-y‖ ≤ 1)
    (hf : Slice ε T t B x f) (hg : Slice ε T t B y g)
    (hd : ∀ u, |f u - g u| ≤ a * both ε T K t x y u)
    (hx : IntegralBound volume (localWeight ε T K t x) (A * bracket x ^ (-transportB)))
    (hy : IntegralBound volume (localWeight ε T K t y) (A * bracket y ^ (-transportB)))
    (hfx : IntegralBound volume (envelope ε T t x) C)
    (hgy : IntegralBound volume (envelope ε T t y) C) (v : Vel) :
    |f v * mass f - g v * mass g| ≤ a * B * (C+3*A) * both ε T K t x y v := by
  obtain ⟨hi,hm⟩ := hf.mass_bound hB hfx
  have hi' := (hg.mass_bound hB hgy).1
  have hd' := mass_increment ha hA hxy hi hi' hd hx hy
  have hw := both_pos (zero_le_one.trans hK) ε T t x y v
  have hz := Gain.envelope_pos ε T t y v
  rw [show f v * mass f - g v * mass g =
      (f v - g v) * mass f + g v * (mass f - mass g) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (hd v) hm (abs_nonneg _) (by positivity))
    (mul_le_mul (hg.bound v) hd' (abs_nonneg _) (by positivity))).trans ?_
  have hs := (envelope_spatial hK ε T t y v).trans (show localWeight ε T K t y v ≤
      both ε T K t x y v from le_add_of_nonneg_left
        (localWeight_pos (zero_le_one.trans hK) ..).le)
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ a*B*3*A by positivity)]

/-- The rate coefficient A/K has a numerator chosen before K. All
remaining terms are controlled by the original integrable time weight
with a constant C which is allowed to depend on K. -/
theorem collision (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1) (hB : 0 < B) :
    ∃ A > (0:ℝ), ∀ K ≥ 1, ∃ C > (0:ℝ), ∀ t ∈ regularTimes T U,
      ∀ x y : Vel, ‖x-y‖ ≤ 1 → ∀ {f g : Vel → ℝ},
        Slice ε T t B x f → Slice ε T t B y g → ∀ a ≥ 0,
        (∀ u, |f u - g u| ≤ a * both ε T K t x y u) → ∀ v,
        |(ε^2)⁻¹ * Q f f v - (ε^2)⁻¹ * Q g g v| ≤
          a * factor ε T K A C t v * both ε T K t x y v := by
  obtain ⟨A,hA,C,hC,hg⟩ := both_gain hε hT hU
  obtain ⟨D,hD,hd⟩ := mass_envelope hε hT
  obtain ⟨E,_,he⟩ := gain_envelope hε hT
  refine ⟨(ε^2)⁻¹ * (6*B*A),by positivity,fun K hK => ?_⟩
  obtain ⟨J,hJ,hj⟩ := localWeight_mass hε hT hU (zero_le_one.trans hK)
  refine ⟨(ε^2)⁻¹ * (B*(6*C+D+3*J)),by positivity,?_⟩
  intro t ht x y hxy f g hf hg' a ha hin v
  have hu := Icc_subset_Icc le_rfl hU ht.1
  have hx := hg K hK t ht y x (by rwa [norm_sub_rev]) v
  have hb : both ε T K t y x = both ε T K t x y :=
    funext fun _ => add_comm _ _
  rw [hb] at hx
  have hp := plus_increment ha hB.le hf hg' hin hx (hg K hK t ht x y hxy v)
    (he t hu ht.2 x v) (he t hu ht.2 y v)
  have hl := loss_increment ha hB.le hK (mul_nonneg hJ.le (timeWeight_nonneg ..))
    hxy hf hg' hin (hj t ht x) (hj t ht y) (hd t hu ht.2 x) (hd t hu ht.2 y) v
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (ε^2)⁻¹),Q_self,Q_self,
    sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add hp hl)) (by positivity)).trans_eq ?_
  unfold factor
  ring

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
