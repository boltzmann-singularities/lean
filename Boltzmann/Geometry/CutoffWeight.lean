module

public import Boltzmann.Geometry.CutoffLine
public import Boltzmann.Geometry.LargeLine

/-!
# Time integral at fixed incoming velocity and jump

Section 3, Lemma 2 (`lem:geometry`), cutoff case of `eq:large`.
The spatial quotient splits into two terms controlled by `LineControl`.
The estimate `largeLineTerm_time` exhibits the additional decay on the
region r ≥ V/2 before carrying out either velocity integration.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

/-- The characteristic bound gains the factor 2B/V at large relative speed. -/
def cutoffRate (V B r : ℝ) : ℝ := if V / 2 ≤ r then min 1 (2 * B / V) else 1

/-- Positivity of the decay factor. -/
theorem cutoffRate_pos {V B : ℝ} (hV : 0 < V) (hB : 0 < B) (r : ℝ) :
    0 < cutoffRate V B r := by
  unfold cutoffRate
  split <;> positivity

/-- The decay factor is at most one. -/
theorem cutoffRate_le_one (V B r : ℝ) : cutoffRate V B r ≤ 1 := by
  unfold cutoffRate
  split
  · exact min_le_left _ _
  · exact le_rfl

/-- Combine both time bounds using the relative speed r. -/
theorem LineControl.bound {ν : Measure ℝ} {b V B M ρ r : ℝ}
    (h : LineControl ν b V B M) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (y : Vel) {q : Vel} (hq : ‖q‖ = ρ * r) :
    lineIntegral ν b ρ y q ≤ ENNReal.ofReal (M * cutoffRate V B r) := by
  unfold cutoffRate
  split
  · rename_i hr
    have h₂ := h.decay ρ hρ y q ((mul_le_mul_of_nonneg_left hr hρ.1.le).trans_eq hq.symm)
    rcases le_total 1 (2 * B / V) with hl|hl
    · rw [min_eq_left hl, mul_one]
      exact h.uniform ρ hρ y q
    · rw [min_eq_right hl]
      exact h₂
  · rw [mul_one]
    exact h.uniform ρ hρ y q


/-- Kinetic multiplier for the loss and gain after the spatial quotient estimate. -/
def cutoffKinetic (p γ : ℝ) (l : ℕ) (v z q : Vel) : ℝ :=
  kinetic p γ l v z * (1 + (bracket v / bracket (v + q)) ^ p)

/-- Nonnegativity of the cutoff kinetic multiplier. -/
theorem cutoffKinetic_nonneg (p γ : ℝ) (l : ℕ) (v z q : Vel) :
    0 ≤ cutoffKinetic p γ l v z q := by
  have hv := bracket_pos v
  have hv' := bracket_pos (v + q)
  exact mul_nonneg (kinetic_nonneg _ _ _ _ _) (by positivity)

/-- State the spatial quotient estimate directly for the loss plus gain. -/
theorem cutoff_spatial {p ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 ≤ ρ)
    (γ : ℝ) (l : ℕ) (t : ℝ) (x : Vel) {v z q : Vel}
    (ho : ⟪z - v, q⟫ = 0) (hq : ‖q‖ = ρ * ‖z - v‖) :
    lossWeight p γ l t x v z + gainWeight p γ l t x v z q ≤
      (6 : ℝ) ^ m p * cutoffKinetic p γ l v z q *
        (H t x z ^ (-m p) + ρ ^ m p * H t x (v + q) ^ (-m p)) := by
  have hm : 0 ≤ m p := by unfold m; linarith
  have hv := bracket_pos v
  have hv' := bracket_pos (v + q)
  have hk : 0 < H t x z := bracket_pos _
  have hh : 0 < H t x (v + q) := bracket_pos _
  have hK := kinetic_nonneg p γ l v z
  have hs := spatial_quotient hm hρ ho hq t x
  let T := H t x z ^ (-m p) + ρ ^ m p * H t x (v + q) ^ (-m p)
  have h₁ : H t x z ^ (-m p) ≤ (6 : ℝ) ^ m p * T := by
    apply le_trans _ (le_mul_of_one_le_left (show 0 ≤ T by unfold T; positivity)
      (Real.one_le_rpow (by norm_num) hm))
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : H t x z ^ (-m p) * (H t x v / H t x (v + q)) ^ m p ≤
      (6 : ℝ) ^ m p * T := by
    apply hs.trans
    rw [show T = _ + _ from rfl, mul_add, ← mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by norm_num) (by norm_num) hm) (by positivity)) _
  unfold lossWeight gainWeight
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ hK)
    (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans
  unfold T cutoffKinetic
  exact le_of_eq (by ring)


/-- The partner spatial bracket is a line of relative velocity z-v. -/
theorem H_line_eq (t : ℝ) (y v z : Vel) :
    H t (y + t • v) z = bracket (y + v + (1 - t) • (z - v)) := by
  unfold H Y
  congr 1
  module

/-- Factor all velocity dependence out of the two line weights. -/
theorem largeLineTerm_le {p ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 ≤ ρ)
    (δ γ : ℝ) (l : ℕ) (y : Vel) {v z ω : Vel} (t : ℝ)
    (hj : ‖jump v z ρ ω‖ = ‖z - v‖ * ρ ∧ ⟪z - v, jump v z ρ ω⟫ = 0) :
    largeLineTerm δ p γ l y v t z ρ ω ≤
      ENNReal.ofReal ((6 : ℝ) ^ m p * cutoffKinetic p γ l v z (jump v z ρ ω)) *
        (ENNReal.ofReal (lineKernel (m p) (y + v) (z - v) t) +
          ENNReal.ofReal (ρ ^ m p) *
            ENNReal.ofReal (lineKernel (m p) (y + v) (jump v z ρ ω) t)) := by
  unfold largeLineTerm
  split
  · have hk := cutoffKinetic_nonneg p γ l v z (jump v z ρ ω)
    have h₀ : 0 ≤ lineKernel (m p) (y + v) (z - v) t :=
      Real.rpow_nonneg (bracket_pos _).le _
    have h₁ : 0 ≤ lineKernel (m p) (y + v) (jump v z ρ ω) t :=
      Real.rpow_nonneg (bracket_pos _).le _
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ρ ^ m p),
      ← ENNReal.ofReal_add h₀ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hs := cutoff_spatial hp hρ γ l t (y + t • v) hj.2 (hj.1.trans (mul_comm _ _))
    rw [gainWeight_eq, lossWeight_eq, H_line_eq, H_line_eq, add_sub_cancel_left] at hs
    rw [mul_add, mul_one]
    exact hs
  · exact zero_le


/-- Common factor contributed by the two spatial line integrals. -/
def cutoffTimeCoeff (p M : ℝ) : ℝ := (6 : ℝ) ^ m p * (2 * M)

/-- The time integral of the full integrand has a purely kinetic majorant. -/
theorem largeLineTerm_time {ν : Measure ℝ} {p B M ρ : ℝ} {v z ω : Vel}
    (h : LineControl ν (m p) (bracket v) B M) (hB : 0 < B) (hM : 0 ≤ M)
    (hp : 0 ≤ p) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (δ γ : ℝ) (l : ℕ) (y : Vel)
    (hj : ‖jump v z ρ ω‖ = ‖z - v‖ * ρ ∧ ⟪z - v, jump v z ρ ω⟫ = 0) :
    (∫⁻ t, largeLineTerm δ p γ l y v t z ρ ω ∂ν) ≤
      ENNReal.ofReal (cutoffTimeCoeff p M *
        (cutoffKinetic p γ l v z (jump v z ρ ω) * cutoffRate (bracket v) B ‖z - v‖)) := by
  apply (lintegral_mono fun t => largeLineTerm_le hp hρ.1.le δ γ l y t hj).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (measurable_lineKernel _ _ _).ennreal_ofReal,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h₁ := h.bound (show (1 : ℝ) ∈ Ioc 0 1 from ⟨one_pos, le_rfl⟩)
    (y + v) (q := z - v) (one_mul _).symm
  rw [lineIntegral, Real.one_rpow, ENNReal.ofReal_one, one_mul] at h₁
  have h₂ := h.bound hρ (y + v) (hj.1.trans (mul_comm _ _))
  apply (mul_le_mul_right (add_le_add h₁ h₂) _).trans
  have hr := cutoffRate_pos (bracket_pos v) hB ‖z - v‖
  have hk := cutoffKinetic_nonneg p γ l v z (jump v z ρ ω)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold cutoffTimeCoeff
  exact le_of_eq (by ring)

end Boltzmann.Geometry
