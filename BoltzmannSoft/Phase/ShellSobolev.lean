module

public import BoltzmannSoft.Phase.ShellGaussian
public import BoltzmannSoft.Phase.Adjacent
public import BoltzmannSoft.Parameters

/-!
# The critical sum of squared norms of the velocity pieces

§2.4 of Theorem 1 (`theo:main`) after (2.8), `eq:product`.
Integration by parts gives `field_integer`. Interpolation gives
`field_fractional` at all orders s ≥ 0, and cancellation at the
critical exponent yields `field_critical`. Thus the squared H^s*
norms, each taken at its own supremum over the slab, form a
summable sequence by `field_summable`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open BoltzmannSoft.Regular BoltzmannSoft.LineEstimate BoltzmannSoft.Helmholtz
open scoped ContDiff

namespace BoltzmannSoft.VelocityPartition

variable {k : Kernel} {d S t : ℝ} {f : Gas}

/-- The same L¹ estimate holds for h_R in Euclidean phase coordinates. -/
theorem field_mass (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) (n : ℕ) :
    (∫ z, ‖field f n t z‖) ≤ 4 / R n ^ 2 * mass f S n := by
  have he := (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Vel Vel).integral_comp'
    (fun z => ‖localized f n t z‖)
  simp only [field, Complex.norm_real]
  exact he.le.trans (localized_mass hf hd hs hS hT ht n).2

/-- A uniform estimate for every derivative up to the indicated order,
with only the highest power of D(R) on the right. -/
theorem field_derivatives (hf : PreFocus k d f) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 S, ∀ z, ∀ i ≤ j,
      ‖iteratedFDeriv ℝ i (field f n t) z‖ ≤
        C * (scalarProfile k (R n) * radialWidth k (R n) ^ j) := by
  choose B hB hb using localized_derivative hf hT
  let M := ∑ i ∈ Finset.range (j+1), B i
  refine ⟨|M|+1,by positivity,fun n t ht z i hi => ?_⟩
  have hC : B i ≤ |M|+1 := by
    have h : B i ≤ M := Finset.single_le_sum (f := B) (fun i _ => (hB i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))
    exact (h.trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)
  have hp := scalarProfile_pos k (R_pos n)
  have hw := radial_pos k (R_pos n)
  exact ((field_derivative_le hf hT ht n i z).trans (hb i n t ht _)).trans
    (mul_le_mul hC (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (radial_one k (R_one n)) hi) hp.le) (by positivity) (by positivity))

/-- Each velocity piece is square integrable. -/
theorem field_memLp (hf : PreFocus k d f) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) (n : ℕ) : MemLp (field f n t) 2 := by
  obtain ⟨C,_,h⟩ := field_derivatives hf hT 0
  refine memLp_two (M := C * (scalarProfile k (R n) * radialWidth k (R n) ^ 0))
    (field_regular hf hT ht n).integrable fun x => ?_
  simpa only [norm_iteratedFDeriv_zero] using h n t ht x 0 le_rfl

/-- The sup bound on the differential iterate in the integration by
parts estimate, uniform on the pre-focus slab. -/
theorem field_power (hf : PreFocus k d f) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 S, ∀ z,
      ‖power (stdOrthonormalBasis ℝ EuclideanPhase) j (field f n t) z‖ ≤
        C * (scalarProfile k (R n) * radialWidth k (R n) ^ (2*j)) := by
  obtain ⟨A,hA,h⟩ := field_derivatives hf hT (2*j)
  have hc := factor_pos
  refine ⟨(1 + Helmholtz.factor * (Module.finrank ℝ EuclideanPhase : ℝ)) ^ j * A,by positivity,
    fun n t ht z => ?_⟩
  rw [mul_assoc]
  exact power_bound _ (field_smooth hf hT ht n) j z (h n t ht z)

/-- The integer H^j estimate A_R R⁻² B(R) D(R)^(2j), obtained from the
L¹ and differential bounds through the integration-by-parts identity. -/
theorem field_integer (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 S,
      Integrable (energy j (field f n t)) ∧
      (∫ ξ, energy j (field f n t) ξ) ≤
        C * (mass f S n / R n ^ 2 * scalarProfile k (R n)) * radialWidth k (R n) ^ (2*j) := by
  have hpre := preFocus hf hd hs
  obtain ⟨A,hA,h⟩ := field_power hpre hT j
  refine ⟨4*A,by positivity,fun n t ht => ?_⟩
  rw [energy_nat]
  obtain ⟨hi,hb⟩ := integer_bound _ (field_regular hpre hT ht n) j
    (field_memLp hpre hT ht n) (h n t ht)
  have hp := scalarProfile_pos k (R_pos n)
  have hw := radial_pos k (R_pos n)
  exact ⟨hi,hb.trans ((mul_le_mul_of_nonneg_right (field_mass hf hd hs hS hT ht n)
    (by positivity)).trans_eq (by ring))⟩

/-- Interpolation of adjacent integers with the exact frequency exponent. -/
theorem field_fractional (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1)
    {s : ℝ} (hs₀ : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 S,
      Integrable (energy s (field f n t)) ∧
      (∫ ξ, energy s (field f n t) ξ) ≤
        C * (mass f S n / R n ^ 2 * scalarProfile k (R n)) * radialWidth k (R n) ^ (2*s) := by
  let j := ⌊s⌋₊
  have hl : (j : ℝ) ≤ s := Nat.floor_le hs₀
  have hu : s ≤ (j+1 : ℕ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one s).le
  obtain ⟨A,hA,ha⟩ := field_integer hf hd hs hS hT j
  obtain ⟨B,hB,hb⟩ := field_integer hf hd hs hS hT (j+1)
  refine ⟨A+B,by positivity,fun n t ht => ?_⟩
  exact adjacent_bound hl hu (radial_pos k (R_pos n))
    (field_regular (preFocus hf hd hs) hT ht n).integrable (ha n t ht) (hb n t ht)

/-- The exact cancellation of velocity powers at s*, with the remaining
logarithmic ratio bounded by one. -/
theorem critical_factor (k : Kernel) {r : ℝ} (hr : 0 < r) :
    scalarProfile k r * radialWidth k r ^ (2 * sobolevIndex k) ≤ r ^ 2 := by
  have hL : 1 ≤ Real.log (Real.exp 1 + r) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hr.le)
  have hL' := zero_lt_one.trans_le hL
  have hp : widthExponent k * (2 * sobolevIndex k) = degree k + 2 := by
    linarith only [sobolev_critical k]
  have hq : (1/24) * (2 * sobolevIndex k) ≤ 9/10 := by
    linarith only [sobolev_log_decay k]
  have hl := Real.rpow_le_rpow_of_exponent_le hL hq
  unfold scalarProfile radialWidth
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le,
    ← Real.rpow_mul hL'.le, hp, Real.rpow_add hr, Real.rpow_ofNat,
    one_div, inv_mul_le_iff₀ (by positivity), mul_right_comm _ (r ^ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) (sq_nonneg _)

/-- Each critical squared norm is bounded by the corresponding A_R
times a constant independent of R and t. -/
theorem field_critical (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 S,
      Integrable (energy (sobolevIndex k) (field f n t)) ∧
      (∫ ξ, energy (sobolevIndex k) (field f n t) ξ) ≤ C * mass f S n := by
  have hw : 0 ≤ sobolevIndex k := by linarith only [(sobolev_index_bounds k).1]
  obtain ⟨C,hC,h⟩ := field_fractional hf hd hs hS hT hw
  refine ⟨C,hC,fun n t ht => ⟨(h n t ht).1,(h n t ht).2.trans ?_⟩⟩
  have hr := R_pos n
  have ha := mass_nonneg hf hS n
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact (mul_le_mul_of_nonneg_left (critical_factor k hr) (div_nonneg ha (sq_nonneg _))).trans_eq
    (div_mul_cancel₀ _ (by positivity))

/-- The supremum of each squared H^s* norm is summable over dyadic radii. -/
theorem field_summable (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    Summable (fun n => ⨆ t : Icc (0:ℝ) S, ∫ ξ, energy (sobolevIndex k) (field f n t) ξ) := by
  obtain ⟨C,_,h⟩ := field_critical hf hd hs hS hT
  have : Nonempty (Icc (0:ℝ) S) := ⟨⟨0,le_rfl,hS⟩⟩
  have hb (n : ℕ) (t : Icc (0:ℝ) S) :
      (∫ ξ, energy (sobolevIndex k) (field f n t) ξ) ≤ C * mass f S n :=
    (h n t t.property).2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ciSup_le (hb n))
    ((mass_summable hf hd hs hS hT).mul_left C)
  have hbd : BddAbove (range (fun t : Icc (0:ℝ) S =>
      ∫ ξ, energy (sobolevIndex k) (field f n t) ξ)) :=
    ⟨C * mass f S n,forall_mem_range.mpr (hb n)⟩
  exact (integral_nonneg (energy_nonneg _ _)).trans (le_ciSup hbd ⟨0,le_rfl,hS⟩)

end BoltzmannSoft.VelocityPartition
