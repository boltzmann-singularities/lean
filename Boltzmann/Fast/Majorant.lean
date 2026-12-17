module

public import Boltzmann.Fast.Weights
public import Boltzmann.Parameters
public import Boltzmann.Radial.Space

/-!
# Pointwise majorants for the differentiated collision integrals

In §2 (`eq:slow` (2.2)–`eq:radial` (2.4)) derivatives may fall on either factor.
We keep the indices i on J and j on the fast particle separate.
`joint_near` retains the relative-velocity singularity on bounded sets.
`joint_tail` gives one radial majorant that includes the gain in the
power when i is positive. This also treats intermediate orders i + j < k.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

/-- Velocity weight for j derivatives of the fast factor in `eq:approx`. -/
def fastBound (p : ℝ) (j : ℕ) (t : ℝ) (x z : Vel) : ℝ :=
  bracket z ^ j * W p t x z

/-- Weight in `eq:slow` for i derivatives on the angular integral. -/
def slowBound (p s : ℝ) (N : Bool) (i : ℕ) (r : ℝ) : ℝ :=
  slowWeight s N r * Real.sqrt (1 + r ^ 2) ^ (max ((i : ℝ) - p) 0)

/-- Product envelope without the amplitudes. -/
def joint (p γ s : ℝ) (N : Bool) (i j : ℕ) (t : ℝ) (x v z : Vel) : ℝ :=
  (‖z - v‖ ^ γ * slowBound p s N i ‖z - v‖) * fastBound p j t x z

/-- The slow weight is positive. -/
theorem slowBound_pos (p s : ℝ) (N : Bool) (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 < slowBound p s N i r :=
  mul_pos (slowWeight_pos _ _ hr) (Real.rpow_pos_of_pos (by positivity) _)

/-- At order zero the additional power disappears. -/
theorem slowBound_zero {p : ℝ} (hp : 0 ≤ p) (s : ℝ) (N : Bool) (r : ℝ) :
    slowBound p s N 0 r = slowWeight s N r := by
  simp [slowBound, max_eq_right (neg_nonpos.mpr hp)]

/-- The joint majorant is nonnegative even at zero relative velocity. -/
theorem joint_nonneg (p γ s : ℝ) (N : Bool) (i j : ℕ) (t : ℝ) (x v z : Vel) :
    0 ≤ joint p γ s N i j t x v z :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (slowBound_pos _ _ _ _ (norm_nonneg _)).le) (phase_weight_nonneg _ _ _ _ _)

/-- Uniform coefficient for velocities at most R. -/
def nearCoeff (p γ s : ℝ) (N : Bool) (R : ℝ) : ℝ :=
  (R + 2) ^ (2 * s) * Real.log (R + 3) ^ nu N s * (R + 2) ^ k p γ s

/-- Positivity of the local coefficient. -/
theorem nearCoeff_pos (p γ s : ℝ) (N : Bool) {R : ℝ} (hR : 0 ≤ R) :
    0 < nearCoeff p γ s N R := by
  have h := Real.log_pos (by linarith : 1 < R + 3)
  unfold nearCoeff
  positivity

/-- Uniform coefficient for the tail. -/
def tailCoeff (p γ s : ℝ) (N : Bool) : ℝ :=
  8 * dyadicCoeff (d γ s) (nu N s) * 3 ^ k p γ s * (2 ^ k p γ s * 3 ^ m p)

/-- Positivity of the tail coefficient. -/
theorem tailCoeff_pos (p γ s : ℝ) (N : Bool) : 0 < tailCoeff p γ s N := by
  have := dyadicCoeff_pos (d γ s) (nu N s)
  unfold tailCoeff
  positivity

variable {p γ s u R : ℝ} {N : Bool} {i j : ℕ} {x v z : Vel}

/-- Uniform estimate for the bounded part, retaining the local singularity. -/
theorem joint_near (hp : Parameters p γ s N) (hij : i + j ≤ k p γ s)
    (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ R) (t : ℝ) (x : Vel) :
    joint p γ s N i j t x v z ≤ nearCoeff p γ s N R * ‖z - v‖ ^ γ := by
  have hp' : 0 ≤ p := by linarith [hp.p_gt]
  have hR := (norm_nonneg _).trans hz
  have hl := Real.log_pos (show 1 < R + 3 by linarith)
  have hslow := slow_bounded hp' hp.s_nonneg N (norm_nonneg (z - v))
    (by linarith [norm_sub_le z v] : ‖z - v‖ ≤ R + 1) i
  have hfast : fastBound p j t x z ≤ (R + 2) ^ j :=
    (mul_le_of_le_one_right (pow_nonneg (bracket_pos z).le j) (weight_le_one hp' t x z)).trans
      (pow_le_pow_left₀ (bracket_pos z).le (by linarith [bracket_le z]) j)
  have hγ := Real.rpow_nonneg (norm_nonneg (z - v)) γ
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hslow hγ) hfast
    (phase_weight_nonneg p t x z j) (by positivity)).trans ?_
  unfold nearCoeff
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ R + 2) hij)
      (by positivity)) hγ)
  rw [pow_add]
  exact le_of_eq (by ring)

/-- Each time derivative on the slow factor improves the radial exponent by
one until all p powers of decay have been used up. -/
theorem tail_exponent_le (hij : i + j ≤ k p γ s) :
    d γ s + max ((i : ℝ) - p) 0 + ((j : ℝ) - p) ≤
      alpha p γ s - 3 - min (i : ℝ) p := by
  have hn : (i : ℝ) + j ≤ k p γ s := by exact_mod_cast hij
  unfold alpha
  rcases le_total (i : ℝ) p with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    linarith
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    linarith

/-- The radial majorant with the extra decay from the slow derivatives. -/
def tailProfile (p γ s : ℝ) (N : Bool) (i : ℕ) (u R : ℝ) : ℝ :=
  R ^ (alpha p γ s - 3 - min (i : ℝ) p) * Real.log R ^ nu N s *
    Real.sqrt (1 + (u * R) ^ 2) ^ (-m p)

/-- Pointwise nonnegativity of the radial majorant. -/
theorem tailProfile_nonneg (p γ s : ℝ) (N : Bool) (i : ℕ) (u : ℝ) (hR : 1 ≤ R) :
    0 ≤ tailProfile p γ s N i u R :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hR) _)
    (pow_nonneg (Real.log_nonneg hR) _)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/-- At i = 0 the majorant is exactly the radial kernel without its Jacobian. -/
theorem tailProfile_zero (hp : 0 ≤ p) (γ s : ℝ) (N : Bool) (u R : ℝ) :
    tailProfile p γ s N 0 u R =
      radialKernel (alpha p γ s - 2) (nu N s) (m p) u R := by
  unfold tailProfile radialKernel radialWeight
  rw [Nat.cast_zero, min_eq_left hp, sub_zero, show alpha p γ s - 3 =
    alpha p γ s - 2 - 1 by ring]

/-- The pointwise estimate giving both the principal term and all lower-order
terms of the differentiated integral. -/
theorem joint_tail (hp : Parameters p γ s N) (hij : i + j ≤ k p γ s)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hz : 4 ≤ ‖z‖) (u : ℝ) :
    joint p γ s N i j (1 - u) x v z ≤ tailCoeff p γ s N * tailProfile p γ s N i u ‖z‖ := by
  have hp' : 0 ≤ p := by linarith [hp.p_gt]
  have hz' : 1 ≤ ‖z‖ := by linarith
  have hz0 := zero_lt_one.trans_le hz'
  have hlog := Real.log_nonneg hz'
  have hD := dyadicCoeff_pos (d γ s) (nu N s)
  have hi : i ≤ k p γ s := by omega
  have hj : j ≤ k p γ s := by omega
  have hB := (kernel_comparison γ hp.s_nonneg hp.s_lt N hv hz).2
  have hV := (slow_power_le hp' i hv hz).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hi)
      (by positivity))
  have hF := (phase_weight_radial_le hp' hx u hz' j).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
        (by positivity)) (by positivity)) (by positivity))
  unfold joint slowBound
  rw [← mul_assoc (‖z - v‖ ^ γ)]
  refine (mul_le_mul (mul_le_mul hB hV (by positivity) (by positivity)) hF
    (phase_weight_nonneg p (1 - u) x z j) (by positivity)).trans ?_
  unfold tailProfile
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hz'
      (tail_exponent_le hij)) (by positivity)) (by positivity)) (tailCoeff_pos p γ s N).le)
  rw [Real.rpow_add hz0, Real.rpow_add hz0]
  unfold tailCoeff
  exact le_of_eq (by ring)

/-- Time-independent power majorant for positive slow derivative order. -/
theorem tailProfile_le_power (hp : 0 ≤ p) (γ s : ℝ) (N : Bool) (i : ℕ)
    (u : ℝ) (hR : 1 ≤ R) : tailProfile p γ s N i u R ≤
      R ^ (alpha p γ s - 3 - min (i : ℝ) p) * Real.log R ^ nu N s := by
  have hm : 0 ≤ m p := by unfold m; linarith
  have hc := Real.rpow_le_one_of_one_le_of_nonpos (slow_sqrt_lower (u * R)).1
    (neg_nonpos.mpr hm)
  exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hR) _)
    (pow_nonneg (Real.log_nonneg hR) _)) hc

/-- One integrable damped majorant works on an entire time neighbourhood
before the focus, independent of the split of the derivatives. -/
theorem tailProfile_le_kernel (hp : 0 ≤ p) (γ s : ℝ) (N : Bool) (i : ℕ)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (hu : u₀ ≤ u) (hR : 1 ≤ R) :
    tailProfile p γ s N i u R ≤ radialKernel (alpha p γ s - 2) (nu N s) (m p) u₀ R := by
  have hm : 0 ≤ m p := by unfold m; linarith
  have hlog := Real.log_nonneg hR
  have hR0 := zero_lt_one.trans_le hR
  unfold radialKernel radialWeight tailProfile
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_
    (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le hR
      (by linarith [le_min (Nat.cast_nonneg i) hp])
  · apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hm)
    exact Real.sqrt_le_sqrt (by
      gcongr)

end Boltzmann.Fast
