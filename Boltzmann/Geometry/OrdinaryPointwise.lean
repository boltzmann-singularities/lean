module

public import Boltzmann.Geometry.Phi
public import Boltzmann.Geometry.Convolution
public import Boltzmann.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Pointwise majorants for the ordinary estimate

Section 3 (`eq:ordinary` (3.2)). The three regions are r < 1, 1 ≤ r ≤ 4V and
r > 4V. For the last one, `far_interpolation` replaces summation over
dyadic shells by the inequality (ur)^η ≤ 1 + (ur)³. This produces an
integrable power of r and a multiple of the translated spatial weight
with the full three-dimensional Jacobian.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Metric Filter Set

/-- Local singular part of the relative speed kernel. -/
def localKernel (γ : ℝ) : Vel → ℝ :=
  (ball (0 : Vel) 1).indicator (fun h => ‖h‖ ^ γ)

/-- The local kernel is nonnegative. -/
theorem localKernel_nonneg (γ : ℝ) (h : Vel) : 0 ≤ localKernel γ h :=
  indicator_nonneg (fun _ _ => by positivity) _

/-- Local integrability for the full physical range γ > -3. -/
theorem integrable_localKernel {γ : ℝ} (hγ : -3 < γ) : Integrable (localKernel γ) := by
  rw [localKernel, integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (by simp [Vel]) (C := 1) (α := -γ)
    (by simp [Vel]; linarith) (Eventually.of_forall fun h => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
  rw [one_mul, neg_neg, Real.norm_of_nonneg (by positivity)]

/-- The integrand on the left of `eq:ordinary`, with l the integer order ℓ. -/
def ordinary (γ σ : ℝ) (l : ℕ) (p t : ℝ) (x v z : Vel) : ℝ :=
  ‖z - v‖ ^ γ * W p t x z * (1 + ‖z - v‖ / bracket v) ^ l *
    (1 + (‖z - v‖ / L x v) ^ (2 * σ))

/-- Nonnegativity of the integrand. -/
theorem ordinary_nonneg (γ σ : ℝ) (l : ℕ) (p t : ℝ) (x v z : Vel) :
    0 ≤ ordinary γ σ l p t x v z := by
  have hv := bracket_pos v
  have hu := bracket_pos z
  have hk : 0 < H t x z := bracket_pos _
  have hL := L_pos x v
  unfold ordinary W
  positivity

/-- Measurability in the velocity of the partner. -/
theorem measurable_ordinary (γ σ : ℝ) (l : ℕ) (p t : ℝ) (x v : Vel) :
    Measurable (ordinary γ σ l p t x v) := by
  unfold ordinary W H Y bracket
  fun_prop

/-- A pointwise bound on the local part of the integral. -/
theorem ordinary_near {p γ σ : ℝ} (l : ℕ) (hp : 0 ≤ p) (hσ : 0 ≤ σ)
    (t : ℝ) (x v z : Vel) (hr : ‖z - v‖ < 1) :
    ordinary γ σ l p t x v z ≤ (2 : ℝ) ^ l * 2 * localKernel γ (z - v) := by
  have hv := bracket_pos v
  have hu := bracket_pos z
  have hk : 0 < H t x z := bracket_pos _
  have hL := L_pos x v
  have hW : W p t x z ≤ 1 := by
    unfold W
    refine (mul_le_of_le_one_right (by positivity) ?_).trans ?_
    · exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by unfold m; linarith)
    · exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith)
  have hA : (1 + ‖z - v‖ / bracket v) ^ l ≤ (2 : ℝ) ^ l :=
    pow_le_pow_left₀ (by positivity) (by
      linarith only [(div_le_one hv).mpr (hr.le.trans (one_le_bracket v))]) l
  have hB : 1 + (‖z - v‖ / L x v) ^ (2 * σ) ≤ 2 := by
    have h := Real.rpow_le_one (show 0 ≤ ‖z - v‖ / L x v by positivity)
      ((div_le_one hL).mpr (hr.le.trans (one_le_L _ _))) (show 0 ≤ 2 * σ by positivity)
    linarith
  unfold ordinary localKernel
  rw [indicator_of_mem (mem_ball_zero_iff.mpr hr)]
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity)) hA
    (by positivity) (by positivity)) hB (by positivity) (by positivity)).trans_eq (by ring)

/-- In the middle region the loss is only quadratic in the position bracket. -/
theorem ordinary_middle {p γ σ : ℝ} (l : ℕ) (hγ : γ ≤ 1) (hσ : 0 ≤ σ)
    (hσ' : σ < 1) (t : ℝ) (x v z : Vel) (hr : 1 ≤ ‖z - v‖)
    (hr' : ‖z - v‖ ≤ 4 * bracket v) :
    ordinary γ σ l p t x v z ≤
      (68 * (5 : ℝ) ^ l * bracket v * bracket x ^ 2) * W p t x z := by
  have hv := bracket_pos v
  have hx := bracket_pos x
  have hu := bracket_pos z
  have hk : 0 < H t x z := bracket_pos _
  have hL := L_pos x v
  have hW : 0 ≤ W p t x z := by unfold W; positivity
  have hγ' := ((Real.rpow_le_rpow_of_exponent_le hr hγ).trans_eq (Real.rpow_one _)).trans hr'
  have hA : (1 + ‖z - v‖ / bracket v) ^ l ≤ (5 : ℝ) ^ l :=
    pow_le_pow_left₀ (by positivity) (by linarith only [(div_le_iff₀ hv).mpr hr']) l
  have hB : 1 + (‖z - v‖ / L x v) ^ (2 * σ) ≤ 17 * bracket x ^ 2 := by
    have h₁ : ‖z - v‖ / L x v ≤ 4 * bracket x := by
      refine (div_le_div_of_nonneg_right hr' hL.le).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (V_div_L_le_X _ _) (by norm_num)
    have h₂ : (‖z - v‖ / L x v) ^ (2 * σ) ≤ (4 * bracket x) ^ 2 := by
      refine (Real.rpow_le_rpow (by positivity) h₁ (by positivity)).trans ?_
      rw [← Real.rpow_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [one_le_bracket x]) (by linarith)
    linarith only [h₂, pow_le_pow_left₀ zero_le_one (one_le_bracket x) 2]
  unfold ordinary
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hγ' hW) hA
    (by positivity) (by positivity)) hB (by positivity) (by positivity)).trans_eq (by ring)

/-- A harmless coefficient accounting for the velocity factors in the far region. -/
def farCoeff (p : ℝ) (l : ℕ) : ℝ := (2 : ℝ) ^ p * 2 ^ l * 2

/-- In the far region the only velocity power left has exponent Δ - 3. -/
theorem ordinary_far_power {p γ σ : ℝ} (l : ℕ) (hp : 0 ≤ p) (hσ : 0 ≤ σ)
    (t : ℝ) (x v z : Vel) (hr : 4 * bracket v ≤ ‖z - v‖) :
    ordinary γ σ l p t x v z ≤ farCoeff p l *
      (‖z - v‖ ^ (γ + 2 * σ + (l : ℝ) - p) * H t x z ^ (-m p)) := by
  have hv := bracket_pos v
  have hu := bracket_pos z
  have hk : 0 < H t x z := bracket_pos _
  have hL := L_pos x v
  have hr' : 1 ≤ ‖z - v‖ := by linarith [one_le_bracket v]
  have hr₀ := zero_lt_one.trans_le hr'
  have hU : bracket z ^ (-p) ≤ (2 : ℝ) ^ p * ‖z - v‖ ^ (-p) := by
    have h := Real.rpow_le_rpow hr₀.le
      (show ‖z - v‖ ≤ 2 * bracket z by linarith [norm_sub_le_brackets z v]) hp
    rw [Real.mul_rpow (by norm_num) hu.le] at h
    rw [Real.rpow_neg hu.le, Real.rpow_neg hr₀.le, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact h
  have hA : (1 + ‖z - v‖ / bracket v) ^ l ≤ (2 * ‖z - v‖) ^ l :=
    pow_le_pow_left₀ (by positivity) (by
      linarith only [hr', div_le_self (norm_nonneg (z - v)) (one_le_bracket v)]) l
  have hB : 1 + (‖z - v‖ / L x v) ^ (2 * σ) ≤ 2 * ‖z - v‖ ^ (2 * σ) := by
    have h₁ := Real.rpow_le_rpow (by positivity) (div_le_self hr₀.le (one_le_L x v))
      (show 0 ≤ 2 * σ by positivity)
    linarith only [h₁, Real.one_le_rpow hr' (show 0 ≤ 2 * σ by positivity)]
  unfold ordinary W farCoeff
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hU (Real.rpow_nonneg hk.le (-m p)))
    (Real.rpow_nonneg hr₀.le γ)) hA (by positivity) (by positivity)) hB
    (by positivity) (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg _ p, Real.rpow_add hr₀, Real.rpow_add hr₀, Real.rpow_add hr₀,
    Real.rpow_natCast, mul_pow]
  ring

/-- The elementary substitute for the geometric shell sum. -/
theorem power_le_one_add_cube {η a : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (ha : 0 ≤ a) :
    a ^ η ≤ 1 + a ^ 3 := by
  rcases le_total a 1 with h|h
  · exact (Real.rpow_le_one ha h hη₀).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le zero_le_one ?_
  simpa using Real.rpow_le_rpow_of_exponent_le h (show η ≤ 3 by linarith)

/-- In the far region, trade the excess exponent η for an integrable
time power, with two integrable velocity majorants. -/
theorem far_interpolation {η a u r K b : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (ha : 3 < a)
    (hu : 0 ≤ u) (hu' : u = 0 → η = 0) (hr : 1 ≤ r) (hK : 1 ≤ K) (hb : 0 ≤ b) :
    r ^ (η - a) * K ^ (-b) ≤
      u ^ (-η) * (r ^ (-a) + u ^ 3 * K ^ (-b)) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hK₀ := zero_lt_one.trans_le hK
  have hK' : K ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith)
  have hr' : r ^ 3 * r ^ (-a) ≤ 1 := by
    rw [← Real.rpow_ofNat, ← Real.rpow_add hr₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  have he : u ^ (-η) * u ^ η = 1 := by
    rcases hu.eq_or_lt with h|h
    · simp [hu' h.symm]
    · rw [← Real.rpow_add h, neg_add_cancel, Real.rpow_zero]
  calc
    _ = u ^ (-η) * ((u * r) ^ η * (r ^ (-a) * K ^ (-b))) := by
      rw [Real.mul_rpow hu hr₀.le, sub_eq_add_neg, Real.rpow_add hr₀]
      rw [← mul_assoc (u ^ (-η)), ← mul_assoc (u ^ (-η)), he, one_mul]
      ring
    _ ≤ u ^ (-η) * ((1 + (u * r) ^ 3) * (r ^ (-a) * K ^ (-b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (power_le_one_add_cube hη₀ hη (by positivity)) (by positivity)) (by positivity)
    _ = u ^ (-η) * (r ^ (-a) * K ^ (-b) + u ^ 3 * K ^ (-b) * (r ^ 3 * r ^ (-a))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_right (by positivity) hK') (mul_le_of_le_one_right (by positivity) hr'))
      (by positivity)

/-- Replace an integrable inverse power outside the unit ball by a bracket tail. -/
theorem inverse_power_le_bracket {a : ℝ} (ha : 0 ≤ a) {w : Vel} (hw : 1 ≤ ‖w‖) :
    ‖w‖ ^ (-a) ≤ (2 : ℝ) ^ a * bracket w ^ (-a) := by
  have hw' := zero_lt_one.trans_le hw
  have h := Real.rpow_le_rpow (bracket_pos w).le
    (show bracket w ≤ 2 * ‖w‖ by
      exact (sqrt_one_add_norm_sq_le w).trans (by linarith)) ha
  rw [Real.mul_rpow (by norm_num) hw'.le] at h
  rw [Real.rpow_neg hw'.le, Real.rpow_neg (bracket_pos w).le, ← div_eq_mul_inv,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (bracket_pos w) a),
    one_mul]
  exact h

/-- The integrable velocity power used for the outer region. -/
def farIndex (p γ σ η : ℝ) (l : ℕ) : ℝ := p - γ - 2 * σ - (l : ℝ) + η

/-- Pointwise majorant for the far region, including the borderline case. -/
theorem ordinary_far {p γ σ η t : ℝ} {l : ℕ} (hp : 0 ≤ p) (hσ : 0 ≤ σ)
    (hη₀ : 0 ≤ η) (hη : η < 1) (ha : 3 < farIndex p γ σ η l)
    (ht : t = 1 → η = 0) (x v z : Vel) (hr : 4 * bracket v ≤ ‖z - v‖) :
    ordinary γ σ l p t x v z ≤ farCoeff p l * |1 - t| ^ (-η) *
      ((2 : ℝ) ^ farIndex p γ σ η l * bracket (z - v) ^ (-farIndex p γ σ η l) +
        |1 - t| ^ 3 * H t x z ^ (-m p)) := by
  have hr' : 1 ≤ ‖z - v‖ := by linarith [one_le_bracket v]
  have he : γ + 2 * σ + (l : ℝ) - p = η - farIndex p γ σ η l := by unfold farIndex; ring
  have hu : |1 - t| = 0 → η = 0 :=
    fun h => ht (sub_eq_zero.mp (abs_eq_zero.mp h)).symm
  refine (ordinary_far_power l hp hσ t x v z hr).trans ?_
  rw [he, mul_assoc (farCoeff p l)]
  apply mul_le_mul_of_nonneg_left _ (by unfold farCoeff; positivity)
  refine (far_interpolation hη₀ hη ha (abs_nonneg _) hu hr'
    (one_le_bracket (Y t x z)) (show 0 ≤ m p by unfold m; linarith)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (inverse_power_le_bracket (by linarith) hr')
    le_rfl) (by positivity)

/-- A single integrable majorant, with the three parts separated. -/
def ordinaryMajorant (γ σ η : ℝ) (l : ℕ) (p t : ℝ) (x v z : Vel) : ℝ :=
  (2 : ℝ) ^ l * 2 * localKernel γ (z - v) +
  (68 * (5 : ℝ) ^ l * bracket v * bracket x ^ 2) * W p t x z +
  farCoeff p l * |1 - t| ^ (-η) *
    ((2 : ℝ) ^ farIndex p γ σ η l * bracket (z - v) ^ (-farIndex p γ σ η l) +
      |1 - t| ^ 3 * H t x z ^ (-m p))

/-- Pointwise comparison by the sum of the three region bounds. -/
theorem ordinary_le_majorant {p γ σ η t : ℝ} {l : ℕ} (hp : 0 ≤ p) (hγ : γ ≤ 1)
    (hσ : 0 ≤ σ) (hσ' : σ < 1) (hη₀ : 0 ≤ η) (hη : η < 1)
    (ha : 3 < farIndex p γ σ η l) (ht : t = 1 → η = 0) (x v z : Vel) :
    ordinary γ σ l p t x v z ≤ ordinaryMajorant γ σ η l p t x v z := by
  have hK : 0 < H t x z := bracket_pos _
  have hB := bracket_pos (z - v)
  have hu := bracket_pos z
  have hv := bracket_pos v
  have hW : 0 ≤ W p t x z := by unfold W; positivity
  have hl := localKernel_nonneg γ (z - v)
  have hc : 0 ≤ farCoeff p l := by unfold farCoeff; positivity
  unfold ordinaryMajorant
  rcases le_or_gt (4 * bracket v) ‖z - v‖ with h | h
  · exact le_add_of_nonneg_of_le (by positivity) (ordinary_far hp hσ hη₀ hη ha ht x v z h)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rcases lt_or_ge ‖z - v‖ 1 with hr|hr
  · exact le_add_of_le_of_nonneg (ordinary_near l hp hσ t x v z hr) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (ordinary_middle l hγ hσ hσ' t x v z hr h.le)

end Boltzmann.Geometry
