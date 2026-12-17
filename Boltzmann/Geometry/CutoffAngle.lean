module

public import Boltzmann.Geometry.CutoffKinetic
public import Boltzmann.Geometry.CutoffPolar

/-!
# Cutoff estimates uniform in the angle

Section 3, Lemma 2 (`lem:geometry`), `eq:large`. We integrate the two
kinetic majorants in z and in the azimuth of the jump. The result
`cutoff_angle` retains no dependence on the fixed angle.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped ENNReal

/-- Integration of a sum of a kinetic weight and the scaled jump tail.
The coefficient of the latter term is independent of ρ. -/
theorem cutoff_majorant_integral {p ρ a b K : ℝ} (hp : 3 < p) (hρ : 0 < ρ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (v : Vel) {f : Vel → ℝ}
    (hf : Measurable f) (hn : ∀ z, 0 ≤ f z) (hK : 0 ≤ K)
    (hi : (∫⁻ z, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal K) :
    (∫⁻ z, ∫⁻ ω, ENNReal.ofReal
      (a * f z + b * (ρ ^ 3 * bracket (v + jump v z ρ ω) ^ (-p))) ∂azimuth (z - v)) ≤
      ENNReal.ofReal (a * K + b * tailMass p) := by
  have ht := tailMass_nonneg p
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul hb, ← jump_tail_integral hp hρ v]
  apply le_trans _ (add_le_add_left (mul_le_mul_right hi (ENNReal.ofReal a)) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (show Measurable (fun z => ENNReal.ofReal a * ENNReal.ofReal (f z))
      from measurable_const.mul hf.ennreal_ofReal)]
  refine lintegral_mono fun z => le_of_eq ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he : (∫⁻ _ : Vel, ENNReal.ofReal a * ENNReal.ofReal (f z) ∂azimuth (z - v)) =
      ENNReal.ofReal a * ENNReal.ofReal (f z) := by simp
  rw [← he, ← lintegral_add_left measurable_const]
  refine lintegral_congr fun ω => ?_
  have hx := bracket_pos (v + jump v z ρ ω)
  rw [ENNReal.ofReal_add (mul_nonneg ha (hn _)) (by positivity), ENNReal.ofReal_mul ha,
    ENNReal.ofReal_mul hb]


/-- Coefficient in the bound uniform over the angle. -/
def cutoffAngleCoeff (p γ M K : ℝ) (l : ℕ) : ℝ :=
  cutoffTimeCoeff p M *
    ((1 + (2 : ℝ) ^ p) * K + cutoffDropCoeff p γ l * 2 * tailMass p)

/-- The coefficient in the angle estimate is nonnegative. -/
theorem cutoffAngleCoeff_nonneg {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (p γ : ℝ) (l : ℕ) : 0 ≤ cutoffAngleCoeff p γ M K l := by
  have h₀ := tailMass_nonneg p
  have h₁ := cutoffDropCoeff_pos p γ l
  unfold cutoffAngleCoeff cutoffTimeCoeff
  positivity

/-- Uniform bound before integration in the angular measure. The parameter R
controls the residual velocity growth of both kinetic integrals. -/
theorem cutoff_angle {ν : Measure ℝ} {p γ M B K R ρ : ℝ} {l : ℕ} {v : Vel}
    (h : LineControl ν (m p) (bracket v) B M) (hB : 0 < B) (hM : 0 ≤ M)
    (hp : 5 < p) (ha : 3 < p - γ - (l : ℝ)) (hR : 0 < R) (hK : 0 ≤ K)
    (hg : cutoffGrowth γ B (bracket v) ≤ 2 * R)
    (hi : (∫⁻ z, ENNReal.ofReal (weightedKinetic p γ B l v z)) ≤ ENNReal.ofReal (K * R))
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (δ : ℝ) (y : Vel) :
    (∫⁻ z, ∫⁻ ω, ∫⁻ t, largeLineTerm δ p γ l y v t z ρ ω ∂ν ∂azimuth (z - v)) ≤
      ENNReal.ofReal (cutoffAngleCoeff p γ M K l * R) := by
  have ht : 0 ≤ cutoffTimeCoeff p M := by unfold cutoffTimeCoeff; positivity
  have hd := cutoffDropCoeff_pos p γ l
  have ha' : 0 ≤ cutoffTimeCoeff p M * (1 + (2 : ℝ) ^ p) := by positivity
  have hb' : 0 ≤ cutoffTimeCoeff p M * (cutoffDropCoeff p γ l * (2 * R)) := by positivity
  have hm := cutoff_majorant_integral (by linarith : 3 < p) hρ.1 ha' hb' v
    (measurable_weightedKinetic _ _ _ _ _) (weightedKinetic_nonneg hB _ _ _ _)
    (mul_nonneg hK hR.le) hi

  refine le_trans ?_ (hm.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine lintegral_mono fun z => lintegral_mono_ae ?_
    filter_upwards [ae_jump v z hρ.1.le] with ω hj
    have hp' : 0 ≤ p := by linarith
    apply (largeLineTerm_time h hB hM hp' hρ δ γ l y hj).trans
    apply ENNReal.ofReal_le_ofReal
    have hx := bracket_pos (v + jump v z ρ ω)
    have hρ' := hρ.1
    have h₁ := cutoffKinetic_le hp' hB ha hρ hj.2 hj.1
    have h₂ := h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg hd.le) (by positivity)) _)
    apply (mul_le_mul_of_nonneg_left h₂ ht).trans
    exact le_of_eq (by ring)
  · unfold cutoffAngleCoeff
    exact le_of_eq (by ring)

end Boltzmann.Geometry
