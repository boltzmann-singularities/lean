module

public import BoltzmannBlowup.Torus.Fourier.Variables

/-!
# Phases `e^{-iξ·v}` and `e^{-2πik·x}` (§4.1, `sec:trace`)

The velocity and spatial phases of the Fourier variables of §4.1 and their
elementary identities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Phases -/

/-- The velocity phase `e^{-iξ·v}`. -/
def fourierBobylevE (ξ v : Vel) : ℂ := Complex.exp (-((⟪ξ, v⟫ : ℝ) : ℂ) * Complex.I)

/-- The spatial phase `e^{-2πik·x}`. -/
def fourierBobylevX (k : Lattice) (x : Vel) : ℂ :=
  Complex.exp (-((2 * Real.pi * ⟪lat k, x⟫ : ℝ) : ℂ) * Complex.I)

/-- The phase coefficient in terms of the two phases. -/
theorem fourierBobylev_phi_eq (f : Vel → Vel → ℝ) (k : Lattice) (η : Vel) :
    phi f k η = ∫ v, fourierBobylevE η v * ∫ x in cell, fourierBobylevX k x * f x v := rfl

/-- Phases multiply by adding frequencies. -/
theorem fourierBobylevE_add (a b v : Vel) : fourierBobylevE a v * fourierBobylevE b v = fourierBobylevE (a + b) v := by
  unfold fourierBobylevE
  rw [← Complex.exp_add, inner_add_left]
  push_cast; ring_nf

/-- The spatial phase of a translate. -/
theorem fourierBobylevX_add (k : Lattice) (x y : Vel) : fourierBobylevX k (x + y) = fourierBobylevX k x * fourierBobylevE (Kf k) y := by
  unfold fourierBobylevX fourierBobylevE Kf
  rw [← Complex.exp_add, inner_add_right, real_inner_smul_left]
  push_cast; ring_nf

/-- The spatial phase is `ℤ³`-periodic. -/
theorem fourierBobylevX_lat (k j : Lattice) (x : Vel) : fourierBobylevX k (x + lat j) = fourierBobylevX k x := by
  unfold fourierBobylevX
  have hint : ⟪lat k, lat j⟫ = ((∑ i, k i * j i : ℤ) : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [lat, dotProduct, mul_comm]
  rw [inner_add_right, hint, mul_add]
  push_cast
  rw [show -(2 * (Real.pi : ℂ) * ⟪lat k, x⟫ + 2 * Real.pi * ∑ i, (k i : ℂ) * (j i : ℂ)) *
      Complex.I = -(2 * Real.pi * ⟪lat k, x⟫) * Complex.I +
        (-(∑ i, k i * j i : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The velocity phase has modulus one. -/
theorem norm_fourierBobylevE (ξ v : Vel) : ‖fourierBobylevE ξ v‖ = 1 := by
  unfold fourierBobylevE; rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

/-- The spatial phase has modulus one. -/
theorem norm_fourierBobylevX (k : Lattice) (x : Vel) : ‖fourierBobylevX k x‖ = 1 := by
  unfold fourierBobylevX; rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

/-- The extended norm of a real number as a complex number. -/
theorem fourierBobylev_enorm_ofReal (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-- Multiplying by the spatial phase preserves the extended norm. -/
theorem fourierBobylevX_mul_enorm (k : Lattice) (x : Vel) (r : ℝ) : ‖fourierBobylevX k x * (r : ℂ)‖ₑ = ‖r‖ₑ := by
  rw [eNorm_mul, fourierBobylev_enorm_ofReal, ← ofReal_norm, norm_fourierBobylevX, ENNReal.ofReal_one, one_mul]

/-- Multiplying by the velocity phase preserves the extended norm. -/
theorem fourierBobylevE_mul_enorm (ξ v : Vel) (z : ℂ) : ‖fourierBobylevE ξ v * z‖ₑ = ‖z‖ₑ := by
  rw [eNorm_mul, ← ofReal_norm, norm_fourierBobylevE, ENNReal.ofReal_one, one_mul]

/-- Multiplying by the spatial phase preserves the extended norm. -/
theorem fourierBobylevX_mul_enorm' (k : Lattice) (x : Vel) (z : ℂ) : ‖fourierBobylevX k x * z‖ₑ = ‖z‖ₑ := by
  rw [eNorm_mul, ← ofReal_norm, norm_fourierBobylevX, ENNReal.ofReal_one, one_mul]

/-- The phase of zero frequency is one. -/
theorem fourierBobylevE_zero (v : Vel) : fourierBobylevE 0 v = 1 := by
  simp [fourierBobylevE]

/-- Joint continuity of the velocity phase. -/
private theorem fourierBobylevE_continuous : Continuous (fun p : Vel × Vel => fourierBobylevE p.1 p.2) := by
  unfold fourierBobylevE; fun_prop

/-- Continuity of the spatial phase. -/
private theorem fourierBobylevX_continuous (k : Lattice) : Continuous (fun x : Vel => fourierBobylevX k x) := by
  unfold fourierBobylevX; fun_prop

/-- Measurability of the velocity phase along measurable maps. -/
theorem fourierBobylevE_measurable_comp {α : Type*} [MeasurableSpace α] {a b : α → Vel}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun x => fourierBobylevE (a x) (b x)) :=
  fourierBobylevE_continuous.measurable.comp (ha.prodMk hb)

/-- Measurability of the spatial phase along a measurable map. -/
theorem fourierBobylevX_measurable_comp {α : Type*} [MeasurableSpace α] (k : Lattice) {a : α → Vel}
    (ha : Measurable a) : Measurable (fun x => fourierBobylevX k (a x)) :=
  (fourierBobylevX_continuous k).measurable.comp ha

/-- The unit cell is measurable. -/
theorem fourierBobylev_cell_measurable : MeasurableSet cell := by
  have : cell = ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Ico 0 1 := by ext x; simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

/-- The unit cell lies in the ball of radius two. -/
private theorem fourierBobylev_cell_subset : cell ⊆ Metric.closedBall (0 : Vel) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have h : ∀ i, ‖x i‖ ^ 2 ≤ 1 := fun i => by
    have := hx i
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [this.1, this.2]
  rw [Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

/-- The unit cell has finite volume. -/
theorem fourierBobylev_volume_cell_lt_top : volume cell < ∞ :=
  lt_of_le_of_lt (measure_mono fourierBobylev_cell_subset) measure_closedBall_lt_top

/-- Volume restricted to the unit cell is finite. -/
instance fourierBobylev_cell_finite : IsFiniteMeasure (volume.restrict cell) :=
  isFiniteMeasure_restrict.mpr fourierBobylev_volume_cell_lt_top.ne

end BoltzmannBlowup.Torus
