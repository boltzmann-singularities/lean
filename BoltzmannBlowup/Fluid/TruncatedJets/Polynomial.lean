module

public import BoltzmannBlowup.Fluid.Mild.Truncations
public import BoltzmannBlowup.Regularity.SharpWeights

/-!
# Polynomial Lipschitz estimates for the signed operator

§5.2, `eq:control`. In a single velocity slice use the full polynomial gain bound,
including the crossed terms in the difference of two signed gases.
The constants will subsequently be independent of a cutoff in position.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket bracket_le_norm)
open BoltzmannBlowup.Fluid.Gain
namespace BoltzmannBlowup.Fluid.TruncatedJets


/-- A velocity radius raised to a negative integral power. -/
def tail (m : ℕ) (v : Vel) : ℝ := (bracket v ^ m)⁻¹

/-- Conversion to the real powers used for the collision estimates. -/
theorem tail_eq (m : ℕ) (v : Vel) : tail m v = bracket v ^ (-(m : ℝ)) := by
  rw [Real.rpow_neg (bracket_pos v).le, Real.rpow_natCast, tail]

/-- Strict positivity of the polynomial velocity tail. -/
theorem tail_pos (m : ℕ) (v : Vel) : 0 < tail m v :=
  inv_pos.mpr (pow_pos (bracket_pos _) _)

/-- The velocity tail is bounded by one. -/
theorem tail_le (m : ℕ) (v : Vel) : tail m v ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_one v))

/-- The polynomial velocity bounds decrease with their order. -/
theorem tail_anti {m k : ℕ} (hm : m ≤ k) (v : Vel) : tail k v ≤ tail m v :=
  one_div_le_one_div_of_le (pow_pos (bracket_pos v) m) (pow_le_pow_right₀ (bracket_one v) hm)
    |>.trans_eq (one_div _)
    |>.trans' (one_div _).symm.le

/-- A velocity slice estimate for signed perturbations. -/
def Lip (ε B C : ℝ) (w : Vel → ℝ) : Prop :=
  ∀ {f g : Vel → ℝ} {D : ℝ}, Measurable f → Measurable g →
    (∀ v, |f v| ≤ B * w v) → (∀ v, |g v| ≤ B * w v) → 0 ≤ D →
    (∀ v, |f v - g v| ≤ D * w v) → ∀ v,
    |(ε ^ 2)⁻¹ * Q f f v - (ε ^ 2)⁻¹ * Q g g v| ≤ C * D * w v

private theorem gain_lip {w : Vel → ℝ} {B A : ℝ} (hB : 0 ≤ B)
    (ha : ∀ v, Bound w w v (A * w v)) {f g : Vel → ℝ} {D : ℝ}
    (mf : Measurable f) (mg : Measurable g) (hf : ∀ v, |f v| ≤ B * w v)
    (hg : ∀ v, |g v| ≤ B * w v) (hD : 0 ≤ D) (hd : ∀ v, |f v - g v| ≤ D * w v) (v : Vel) :
    |Qplus f f v - Qplus g g v| ≤ 2 * A * B * D * w v := by
  rw [Mild.Qplus_difference (((ha v).dom hB hB hf hf).integrable mf mf)
    (((ha v).dom hB hB hg hg).integrable mg mg)
    (((ha v).dom hB hB hf hg).integrable mf mg)
    (((ha v).dom hB hB hg hf).integrable mg mf)]
  have hfg : ∀ v, |(f - g) v| ≤ D * w v := hd
  exact ((ha v).dom hD (add_nonneg hB hB) hfg (Mild.add_control hf hg)).abs_le.trans_eq
    (by ring)

private theorem loss_lip {w : Vel → ℝ} {B A : ℝ} (hB : 0 ≤ B)
    (ha : IntegralBound volume w A) {f g : Vel → ℝ} {D : ℝ}
    (mf : Measurable f) (mg : Measurable g) (hf : ∀ v, |f v| ≤ B * w v)
    (hg : ∀ v, |g v| ≤ B * w v) (hD : 0 ≤ D) (hd : ∀ v, |f v - g v| ≤ D * w v) (v : Vel) :
    |f v * mass f - g v * mass g| ≤ 2 * A * B * D * w v := by
  have hfg : ∀ v, |(f - g) v| ≤ D * w v := hd
  have he : mass (f - g) = mass f - mass g :=
    integral_sub ((ha.dom hB hf).integrable mf) ((ha.dom hB hg).integrable mg)
  rw [show f v * mass f - g v * mass g = (f v - g v) * mass f + g v * mass (f - g) by
    rw [he]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg (hd v) (ha.dom hB hf).abs_le
      (abs_nonneg _) ((abs_nonneg _).trans (ha.dom hB hf).abs_le))
    (mul_le_mul_of_nonneg (hg v) (ha.dom hD hfg).abs_le
      (abs_nonneg _) ((abs_nonneg _).trans (ha.dom hD hfg).abs_le))).trans_eq (by ring)

/-- The same signed estimate for any nonnegative weight controlling both the
gain of the weight against itself and its mass. -/
theorem lip_of_bounds (ε : ℝ) {w : Vel → ℝ} {B A K : ℝ} (hB : 0 ≤ B)
    (hw : ∀ v, 0 ≤ w v) (ha : ∀ v, Bound w w v (A * w v)) (hk : IntegralBound volume w K) :
    Lip ε B (1 + (ε ^ 2)⁻¹ * (2 * A * B + 2 * K * B)) w := by
  intro f g D mf mg hf hg hD hd v
  rw [← mul_sub, Mild.Q_self, Mild.Q_self, sub_sub_sub_comm, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (ε ^ 2)⁻¹)]
  have h := (abs_sub _ _).trans (add_le_add (gain_lip hB ha mf mg hf hg hD hd v)
    (loss_lip hB hk mf mg hf hg hD hd v))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (ε ^ 2)⁻¹)).trans ?_
  rw [add_mul, add_mul]
  refine le_add_of_nonneg_of_le (by have := hw v; positivity) ?_
  exact le_of_eq (by ring)

/-- Lipschitz continuity with any polynomial tail of integrable order. -/
theorem polynomial_lip (ε : ℝ) {B : ℝ} (hB : 0 ≤ B) {m : ℕ} (hm : 3 < m) :
    ∃ C : ℝ, 0 < C ∧ Lip ε B C (tail m) := by
  have hm' : 3 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨A,hA,ha⟩ := polynomial_gain hm'
  obtain ⟨K,hK,hk⟩ := polynomial_mass hm'
  have e : (fun v => bracket v ^ (-(m : ℝ))) = tail m := funext fun v => (tail_eq m v).symm
  have ha' : ∀ v, Bound (tail m) (tail m) v (A * tail m v) := by rw [← e]; exact ha
  rw [e] at hk
  exact ⟨1 + (ε ^ 2)⁻¹ * (2 * A * B + 2 * K * B), by positivity,
    lip_of_bounds ε hB (fun v => (tail_pos m v).le) ha' hk⟩

end BoltzmannBlowup.Fluid.TruncatedJets
