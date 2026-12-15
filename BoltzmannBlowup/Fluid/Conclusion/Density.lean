module

public import BoltzmannBlowup.Fluid.Conclusion.Concentration
public import BoltzmannBlowup.Fluid.Mild.Stability

/-!
# A uniform integrable velocity bound in the bounded branch

For positive d, the improved power in `eq:control` gives a velocity
majorant for the difference between the perturbed and regular gases,
uniform also in the density parameter. This is used both at the
endpoint in `eq:rho` and in the intermediate value argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Gain Mild

variable {ε T U B c δ b : ℝ} {G : ℝ → Gas} {H F : Gas}

/-- A common integrable majorant for the perturbed part, normalized by δ. -/
def differenceTail (B : ℝ) (v : Vel) := 2 * B * bracket v ^ (-(3+1/512:ℝ))

/-- Integrability of the improved tail. -/
theorem integrable_differenceTail (B : ℝ) : Integrable (differenceTail B) :=
  (integrable_bracket (by norm_num : (3:ℝ)<3+1/512)).const_mul (2*B)

/-- The majorant is uniform in the preparation parameter and time. -/
theorem bounded_difference (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hF : Perturbation ε T U B c δ true (G b) H F) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    |F t x v - G b t x v| ≤ δ * differenceTail B v := by
  have hA := (hF.improved rfl t ht x v).trans
    (mul_le_mul_of_nonneg_left (narrow_le _ _ _ _ _ _) (mul_nonneg hB hδ))
  have hR := (hF.remainder_bound t ht x v).trans
    (mul_le_mul_of_nonneg_left ((broad_le transportB_pos.le _ _ _).trans
      (decay_mono (by norm_num : (3:ℝ)+1/512 ≤ 9/2) v)) (mul_nonneg hB hδ))
  rw [show F t x v - G b t x v =
    remainder ε T (G b) H F t x v + pulse ε T H F t x v by simp [remainder]]
  exact (abs_add_le _ _).trans ((add_le_add hR hA).trans_eq (by unfold differenceTail; ring))

/-- One integrable majorant controls every perturbed gas in the family, also at T. -/
theorem bounded_majorant (hG : Regular.RegularFamily ε U G) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    ∃ g : Vel → ℝ, Integrable g ∧ ∀ b ∈ Regular.parameters ε, ∀ {H F : Gas},
      Perturbation ε T U B c δ true (G b) H F → ∀ t ∈ Icc 0 U, ∀ x v, ‖F t x v‖ ≤ g v := by
  obtain ⟨_,D,-,-,hd⟩ := hG.gaussian
  refine ⟨fun v => δ * differenceTail B v + D * sqrtM v,
    ((integrable_differenceTail B).const_mul δ).add (integrable_sqrtM.const_mul D),
    fun b hb H F hf t ht x v => ?_⟩
  rw [Real.norm_of_nonneg (hf.positive _ ht _ _).le]
  exact sub_le_iff_le_add.mp (((le_abs_self _).trans (bounded_difference hB hδ hf ht x v)).trans
    (le_refl _)) |>.trans (add_le_add_right (hd b hb t ht x v).2 _)

/-- Quantitative closeness of the two densities uniform in all solution parameters. -/
theorem bounded_density_difference (hG : Regular.RegularFamily ε U G) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hb : b ∈ Regular.parameters ε)
    (hF : Perturbation ε T U B c δ true (G b) H F) {t : ℝ} (ht : t ∈ Icc 0 U) (x : Vel) :
    |rho F t x - rho (G b) t x| ≤ δ * ∫ v, differenceTail B v := by
  obtain ⟨g,hg,hg'⟩ := bounded_majorant (T := T) (c := c) hG hB hδ
  have hi := hg.mono' (hF.toSolution.weighted.joint.measurable ht x).aestronglyMeasurable
    (.of_forall (hg' _ hb hF _ ht x))
  obtain ⟨_,D,-,-,hd⟩ := hG.gaussian
  have h : Joint (Icc 0 U) (G b) := (hG.smooth b hb).continuousOn
  have hi' := (integrable_sqrtM.const_mul D).mono' (h.measurable ht x).aestronglyMeasurable
    (.of_forall fun v => by
      rw [Real.norm_of_nonneg (hG.positive _ hb _ ht x v).le]
      exact (hd b hb t ht x v).2)
  unfold rho mass
  rw [← integral_sub hi hi',← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((integrable_differenceTail B).const_mul δ)
    (.of_forall fun v => by rw [Real.norm_eq_abs]; exact bounded_difference hB hδ hF ht x v)

/-- Joint continuity of the density on the closed slab and its uniform bound. -/
theorem density_continuous (hG : Regular.RegularFamily ε U G) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hb : b ∈ Regular.parameters ε)
    (hF : Perturbation ε T U B c δ true (G b) H F) :
    ContinuousOn (Function.uncurry (rho F)) (Icc 0 U ×ˢ univ) ∧
      ∃ C : ℝ, ∀ t ∈ Icc 0 U, ∀ x, rho F t x ≤ C := by
  obtain ⟨g,hg,hg'⟩ := bounded_majorant (T := T) (c := c) hG hB hδ
  have hm := hF.toSolution.weighted.joint
  constructor
  · refine continuousOn_of_dominated (F := fun z : ℝ × Vel => F z.1 z.2)
      (fun z hz => (hm.measurable hz.1 z.2).aestronglyMeasurable)
      (fun z hz => .of_forall (hg' _ hb hF _ hz.1 z.2)) hg ?_
    exact ae_of_all _ fun v => ContinuousOn.comp hm (f := fun z : ℝ × Vel => (z.1,z.2,v))
      (by fun_prop) (fun _ hz => ⟨hz.1,trivial⟩)
  · exact ⟨∫ v, g v, fun t ht x =>
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]
                                exact norm_integral_le_of_norm_le hg (.of_forall (hg' _ hb hF _ ht x)))⟩

end BoltzmannBlowup.Fluid
