module

public import Boltzmann.Geometry.CutoffWeight
public import Boltzmann.Geometry.VelocityWeight
public import Boltzmann.Geometry.Kinetic

/-!
# Two kinetic estimates in the cutoff case

Section 3, Lemma 2 (`lem:geometry`), cutoff case of `eq:large`. The
velocity drop forces the relative speed to be at least V/(2ρ). The
negative radial degree then pays exactly the factor ρ³ needed for the
Jacobian. Away from the velocity drop use `kinetic_estimate`.

See `Geometry.cutoffKinetic_drop` and `Geometry.cutoffKinetic_le`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

/-- Kinetic weight with the relative-speed compensation from time integration. -/
def weightedKinetic (p γ B : ℝ) (l : ℕ) (v z : Vel) : ℝ :=
  kinetic p γ l v z * cutoffRate (bracket v) B ‖z - v‖

/-- The compensated kinetic weight is measurable. -/
theorem measurable_weightedKinetic (p γ B : ℝ) (l : ℕ) (v : Vel) :
    Measurable (weightedKinetic p γ B l v) := by
  unfold weightedKinetic kinetic cutoffRate bracket
  exact Measurable.mul (by fun_prop)
    (Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const)

/-- The compensated weight is nonnegative. -/
theorem weightedKinetic_nonneg {B : ℝ} (hB : 0 < B) (p γ : ℝ) (l : ℕ) (v z : Vel) :
    0 ≤ weightedKinetic p γ B l v z :=
  mul_nonneg (kinetic_nonneg _ _ _ _ _) (cutoffRate_pos (bracket_pos v) hB _).le

/-- Outside a velocity drop the uncompensated loss dominates. -/
theorem weightedKinetic_le (p γ B : ℝ) (l : ℕ) (v z : Vel) :
    weightedKinetic p γ B l v z ≤ kinetic p γ l v z :=
  mul_le_of_le_one_right (kinetic_nonneg _ _ _ _ _) (cutoffRate_le_one _ _ _)


/-- Gain of a factor 1/V when the partner velocity is small. -/
theorem cutoffRate_weight {B : ℝ} (hB : 0 < B) (v z : Vel) :
    cutoffRate (bracket v) B ‖z - v‖ ≤ (16 * B + 2 * bracket z) / bracket v := by
  have hv := bracket_pos v
  have hu := bracket_pos z
  unfold cutoffRate
  split
  · exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith) hv.le)
  · rename_i hr
    have h := bracket_add z (v - z)
    rw [add_sub_cancel, norm_sub_rev] at h
    exact (one_le_div hv).mpr (by linarith)

/-- Integration in z before adding the gain from a velocity drop. -/
theorem weightedKinetic_bound {p γ B : ℝ} {l : ℕ} (hp : 5 < p) (hγ : -3 < γ)
    (hγ' : γ ≤ 1) (ha : 3 < p - γ - (l : ℝ)) (hB : 1 ≤ B) (v : Vel) :
    (∫⁻ z, ENNReal.ofReal (weightedKinetic p γ B l v z)) ≤
      ENNReal.ofReal (kineticCoeff p γ l * B) := by
  rw [← one_mul (kineticCoeff _ _ _ * B)]
  refine kinetic_estimate (v := v) hp hγ hγ' ha hB zero_le_one ?_ ?_
  · intro z
    rw [one_mul]
    exact ENNReal.ofReal_le_ofReal (weightedKinetic_le _ _ _ _ _ _)
  · intro z
    rw [one_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (cutoffRate_weight (zero_lt_one.trans_le hB) v z) (kinetic_nonneg _ _ _ _ _))


/-- The mass for a soft kinetic exponent and zero polynomial correction. -/
def softCoeff (p γ : ℝ) : ℝ := (∫ w, localKernel γ w) + tailMass p

/-- A soft kinetic exponent yields a uniform bound even before line integration. -/
theorem weightedKinetic_soft {p γ : ℝ} (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 0)
    (B : ℝ) (v : Vel) :
    (∫⁻ z, ENNReal.ofReal (weightedKinetic p γ B 0 v z)) ≤ ENNReal.ofReal (softCoeff p γ) := by
  have hw : IntegralBound (fun z : Vel => bracket z ^ (-p)) (tailMass p) volume :=
    ⟨integrable_bracket_rpow_neg (by linarith), le_rfl⟩
  apply le_trans _ (((local_bound hγ v).add hw).lintegral fun z =>
    add_nonneg (localKernel_nonneg _ _) (Real.rpow_nonneg (bracket_pos z).le _))
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  apply (weightedKinetic_le _ _ _ _ _ _).trans
  rw [kinetic, pow_zero, mul_one]
  have hu := bracket_pos z
  rcases lt_or_ge ‖z - v‖ 1 with hr|hr
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [localKernel, indicator_of_mem (by simpa using hr)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith))
  · apply le_add_of_nonneg_of_le (localKernel_nonneg _ _)
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hr hγ')

/-- The three powers of ρ that pay for the dilation of the jump. -/
theorem cutoff_power {V r ρ d : ℝ} (hv : 0 < V) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hr : V / 2 ≤ r * ρ) (hd : 3 < d) :
    (r / V) ^ (-d) ≤ (2 : ℝ) ^ d * ρ ^ 3 := by
  have hr' : 0 < r := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hr) hρ.1.le
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  calc
    _ ≤ (2 * ρ) ^ d := Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ hr').mpr (by linarith)) (by linarith)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) hρ.1.le]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge hρ.1 hρ.2 hd.le)
        |>.trans_eq (by norm_num)) (by positivity)


/-- Fixed-angle coefficient when the outgoing velocity bracket drops. -/
def cutoffDropCoeff (p γ : ℝ) (l : ℕ) : ℝ :=
  kineticDropCoeff p l * (2 : ℝ) ^ (p - γ - (l : ℝ))

/-- The coefficient is strictly positive. -/
theorem cutoffDropCoeff_pos (p γ : ℝ) (l : ℕ) : 0 < cutoffDropCoeff p γ l := by
  unfold cutoffDropCoeff kineticDropCoeff
  positivity

/-- Residual speed growth after time integration. -/
def cutoffGrowth (γ B V : ℝ) : ℝ := V ^ γ * (2 * B / V)

/-- Nonnegativity of the residual factor. -/
theorem cutoffGrowth_nonneg {B V : ℝ} (hB : 0 < B) (hv : 0 < V) (γ : ℝ) :
    0 ≤ cutoffGrowth γ B V := by unfold cutoffGrowth; positivity

/-- At most order B for the admissible kinetic exponents. -/
theorem cutoffGrowth_le {γ B V : ℝ} (hγ : γ ≤ 1) (hB : 0 < B) (hv : 1 ≤ V) :
    cutoffGrowth γ B V ≤ 2 * B := by
  have hv' := zero_lt_one.trans_le hv
  unfold cutoffGrowth
  exact (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hv hγ).trans_eq (Real.rpow_one _))
    (by positivity)).trans_eq (mul_div_cancel₀ _ hv'.ne')

/-- The speed growth is uniformly bounded for soft exponents at B = V. -/
theorem cutoffGrowth_soft {γ V : ℝ} (hγ : γ ≤ 0) (hv : 1 ≤ V) :
    cutoffGrowth γ V V ≤ 2 := by
  rw [cutoffGrowth, mul_div_cancel_right₀ _ (zero_lt_one.trans_le hv).ne']
  exact mul_le_of_le_one_left (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hv hγ)


/-- Pointwise estimate for the angular gain on V' < V/2 at fixed ρ. -/
theorem cutoffKinetic_drop {p γ B ρ : ℝ} {l : ℕ} {v z q : Vel} (hp : 0 ≤ p) (hB : 0 < B)
    (ha : 3 < p - γ - (l : ℝ)) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (ho : ⟪z - v, q⟫ = 0) (hq : ‖q‖ = ‖z - v‖ * ρ)
    (hd : bracket (v + q) < bracket v / 2) :
    kinetic p γ l v z * (bracket v / bracket (v + q)) ^ p * cutoffRate (bracket v) B ‖z - v‖ ≤
      cutoffDropCoeff p γ l * cutoffGrowth γ B (bracket v) *
        (ρ ^ 3 * bracket (v + q) ^ (-p)) := by
  have hv := bracket_pos v
  have hv' := bracket_pos (v + q)
  have hq' := (velocity_drop ho hd).1
  have hr : ‖q‖ ≤ ‖z - v‖ := hq.le.trans (mul_le_of_le_one_right (norm_nonneg _) hρ.2)
  have hk := kinetic_velocity_drop hp γ l ho hd hr
  rw [show γ + (l : ℝ) - p = -(p - γ - (l : ℝ)) by ring] at hk
  have hK : 0 < kineticDropCoeff p l := by unfold kineticDropCoeff; positivity
  have hs := hk.trans (mul_le_mul_of_nonneg_left (cutoff_power hv hρ (hq'.trans_eq hq) ha)
    (mul_pos hK (velocityFactor_pos p γ v q)).le)
  have hr' : cutoffRate (bracket v) B ‖z - v‖ ≤ 2 * B / bracket v := by
    rw [cutoffRate, ite_eq_left (hq'.trans hr)]
    exact min_le_right _ _
  have hu := kinetic_nonneg p γ l v z
  apply (mul_le_mul hs hr' (cutoffRate_pos hv hB _).le
    (le_trans (by positivity) hs)).trans
  unfold cutoffDropCoeff cutoffGrowth velocityFactor
  exact le_of_eq (by ring)


/-- Full kinetic estimate at fixed angle, separating the term integrated by
the dilation formula from the ordinary kinetic integral. -/
theorem cutoffKinetic_le {p γ B ρ : ℝ} {l : ℕ} {v z q : Vel} (hp : 0 ≤ p) (hB : 0 < B)
    (ha : 3 < p - γ - (l : ℝ)) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (ho : ⟪z - v, q⟫ = 0) (hq : ‖q‖ = ‖z - v‖ * ρ) :
    cutoffKinetic p γ l v z q * cutoffRate (bracket v) B ‖z - v‖ ≤
      (1 + (2 : ℝ) ^ p) * weightedKinetic p γ B l v z +
        cutoffDropCoeff p γ l * cutoffGrowth γ B (bracket v) *
          (ρ ^ 3 * bracket (v + q) ^ (-p)) := by
  have hv := bracket_pos v
  have hv' := bracket_pos (v + q)
  have hk := kinetic_nonneg p γ l v z
  have hr := cutoffRate_pos hv hB ‖z - v‖
  rcases lt_or_ge (bracket (v + q)) (bracket v / 2) with hd|hd
  · rw [cutoffKinetic, mul_add, mul_one, add_mul]
    exact add_le_add
      (le_mul_of_one_le_left (weightedKinetic_nonneg hB p γ l v z)
        (le_add_of_nonneg_right (by positivity)))
      (cutoffKinetic_drop hp hB ha hρ ho hq hd)
  · have hc := cutoffDropCoeff_pos p γ l
    have hg := cutoffGrowth_nonneg hB hv γ
    have hρ' := hρ.1
    apply le_add_of_le_of_nonneg _ (by positivity)
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ bracket v / bracket (v + q))
      ((div_le_iff₀ hv').mpr (by linarith : bracket v ≤ 2 * bracket (v + q))) hp
    rw [cutoffKinetic, weightedKinetic, mul_comm (kinetic _ _ _ _ _), mul_assoc]
    exact mul_le_mul_of_nonneg_right (add_le_add_right h _) (by positivity)

end Boltzmann.Geometry
