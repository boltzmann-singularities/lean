module

public import BoltzmannBlowup.Fluid.Classical.Coordinates

/-!
# Uniform bounds for the chart parameters

Section 5, `eq:control`. Rescaling the exterior position to unit length
makes the auxiliary parameters range over a compact set. Every positive
order derivative then has at least one inverse length factor, absorbing
the extra length in the velocity translation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

namespace Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Data → Phase → E} {K : Set Data} {N R : ℝ}

private theorem inverse_power (hN : 1 ≤ N) (hR : 0 < R) (hr : R⁻¹ ≤ N)
    {i m : ℕ} (hi : i ≤ m) : (R⁻¹)^i ≤ N^m :=
  (pow_le_pow_left₀ (inv_nonneg.mpr hR.le) hr i).trans (pow_le_pow_right₀ hN hi)

private theorem scaled (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hK : IsCompact K)
    (hN : 1 ≤ N) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ K, ∀ R > (0 : ℝ), R⁻¹ ≤ N → ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun p => f z (R⁻¹ • p)) 0‖ ≤ B := by
  obtain ⟨C,hC,hc⟩ := compact_partial hf hK (isCompact_singleton (x := (0 : Phase))) m
  refine ⟨N^m * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hC,
    fun z hz R hR hr i hi => ?_⟩
  rw [iteratedFDeriv_comp_const_smul _ ((fixed hf z).of_le (by simp))]
  simp only [smul_zero]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (inverse_power hN hR hr hi) (hc i hi z hz 0 rfl) (norm_nonneg _)
    (zero_le_one.trans (one_le_pow₀ hN))

private theorem scaled_offset (hK : IsCompact K) (hN : 1 ≤ N) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ K, ∀ R > (0 : ℝ), R⁻¹ ≤ N → ∀ i, 1 ≤ i → i ≤ m →
      ‖iteratedFDeriv ℝ i (fun p => R • offset z (R⁻¹ • p)) 0‖ ≤ B := by
  obtain ⟨C,hC,hc⟩ := compact_partial offset_smooth hK
    (isCompact_singleton (x := (0 : Phase))) m
  refine ⟨N^m * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hC,
    fun z hz R hR hr i hi him => ?_⟩
  have hs : ContDiff ℝ ∞ (fun p : Phase => offset z (R⁻¹ • p)) :=
    (fixed offset_smooth z).comp (contDiff_id.const_smul R⁻¹)
  rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by simp)).contDiffAt,
    iteratedFDeriv_comp_const_smul _ ((fixed offset_smooth z).of_le (by simp))]
  simp only [smul_zero]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (by positivity),
    ← mul_assoc]
  have he : R * (R⁻¹) ^ i = (R⁻¹) ^ (i-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [pow_succ',← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul,Nat.succ_sub_one]
  rw [he]
  exact mul_le_mul (inverse_power hN hR hr (by omega : i-1 ≤ m)) (hc i him z hz 0 rfl)
    (norm_nonneg _) (zero_le_one.trans (one_le_pow₀ hN))

/-- Uniform control of the similarity parameters, including the inverse
of the Jacobian used to return to ordinary derivatives. -/
theorem uniform (hK : IsCompact K) (hN : 1 ≤ N) (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ K, ∀ (he : ‖z.1‖ = 1), ∀ R > (0 : ℝ), R⁻¹ ≤ N →
      (family z he R).Tame m M ∧
      ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun p => ((family z he R).r p ^ 3)⁻¹) 0‖ ≤ M := by
  let f (z : Data) (p : Phase) := linear z p - ContinuousLinearMap.id ℝ Vel
  let g (z : Data) (p : Phase) := radius z p ^ 3
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    linear_smooth.sub (contDiff_const (c := ContinuousLinearMap.id ℝ Vel))
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := radius_smooth.pow 3
  have hj : ContDiff ℝ ∞ (Function.uncurry (fun z p => (g z p)⁻¹)) :=
    hg.inv fun p => pow_ne_zero _ (size_pos _ _).ne'
  obtain ⟨A,hA,ha⟩ := scaled hf hK hN m
  obtain ⟨B,_,hb⟩ := scaled_offset hK hN m
  obtain ⟨C,_,hc⟩ := scaled hg hK hN m
  obtain ⟨D,_,hd⟩ := scaled hj hK hN m
  refine ⟨max (max A B) (max C D),hA.trans ((le_max_left ..).trans (le_max_left ..)),
    fun z hz he R hR hr => ⟨⟨?_,?_⟩,?_⟩⟩
  · intro i hi him
    let a := family z he R
    have hs : ContDiff ℝ ∞ (fun p => a.A p - ContinuousLinearMap.id ℝ Vel) :=
      a.smoothA.sub (contDiff_const (c := ContinuousLinearMap.id ℝ Vel))
    change ‖iteratedFDeriv ℝ i (fun p => (a.A p - ContinuousLinearMap.id ℝ Vel, a.b p)) 0‖ ≤ _
    rw [iteratedFDeriv_prodMk hs.contDiffAt a.smoothb.contDiffAt (by simp),
      ContinuousMultilinearMap.opNorm_prod]
    exact (max_le_max (ha z hz R hR hr i him) (hb z hz R hR hr i hi him)).trans (le_max_left ..)
  · intro i hi
    exact (hc z hz R hR hr i hi).trans ((le_max_left ..).trans (le_max_right ..))
  · intro i hi
    exact (hd z hz R hR hr i hi).trans ((le_max_right ..).trans (le_max_right ..))

end Chart
end BoltzmannBlowup.Fluid.Classical
