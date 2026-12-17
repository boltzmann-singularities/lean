module

public import Landau.Construction.Cutoff

/-!
# Unit cutoff bounds above a finite approximation index

Each positive-order derivative of a dilated bump gains at least one
inverse power of the index. Thus the order-two estimate for (3.3)
can use a numerical bound without estimating any derivatives of the
chosen smooth bump. We give the same argument for any finite order.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff

namespace Landau.Numeric

/-- For sufficiently large indices the derivatives have at most unit size. -/
theorem mixed_dilation_bound {b : Phase → ℝ} (hb : HasCompactSupport b)
    (hd : ContDiff ℝ ∞ b) (h₀ : ∀ p, |b p| ≤ 1) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {l : ℕ}, l ≤ k → ∀ (I : Word l) (s : ℝ),
      s ∈ Icc 0 1 → ∀ q, |mixed I s (fun p => b ((n : ℝ)⁻¹ • p)) q| ≤ 1 := by
  obtain ⟨C, _, hC⟩ := hb.exists_bound_iteratedFDeriv hd k
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop C)] with n hn hCn
  intro l hl I s hs q
  rcases Nat.eq_zero_or_pos l with rfl | hl'
  · exact h₀ _
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  refine (mixed_le_norm hs I _ q).trans ?_
  rw [iteratedFDeriv_comp_const_smul _ (hd.of_le (m := l) (by simp)),
    norm_smul, norm_pow, Real.norm_of_nonneg (by positivity)]
  have hp : (n : ℝ)⁻¹ ^ l ≤ (n : ℝ)⁻¹ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr hn₀.le)
      (inv_le_one_of_one_le₀ hn') (show 1 ≤ l from hl')
  exact (mul_le_mul hp ((hC _ hl _).trans hCn) (norm_nonneg _) (by positivity)).trans_eq
    (inv_mul_cancel₀ hn₀.ne')

/-- The cutoff and its square satisfy simultaneous unit bounds up to order k. -/
theorem cutoff_mixed_bound (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {l : ℕ}, l ≤ k → ∀ (I : Word l) (s : ℝ),
      s ∈ Icc 0 1 → ∀ q, |mixed I s (cutoff m) q| ≤ 1 ∧
        |mixed I s (fun p => cutoff m p ^ 2) q| ≤ 1 := by
  let b : Phase → ℝ := unitBump (E := Phase)
  have hb : HasCompactSupport b := (unitBump (E := Phase)).hasCompactSupport
  have hd : ContDiff ℝ ∞ b := (unitBump (E := Phase)).contDiff
  have hsq : HasCompactSupport (fun p => b p ^ 2) := by
    simp only [sq]
    exact hb.mul_right
  have h₀ (p : Phase) : |b p| ≤ 1 := by
    have h : b p ∈ Icc (0 : ℝ) 1 :=
      ⟨(unitBump (E := Phase)).nonneg, (unitBump (E := Phase)).le_one⟩
    exact (abs_of_nonneg h.1).trans_le h.2
  have h₂ (p : Phase) : |b p ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h₀ _)
  filter_upwards [mixed_dilation_bound hb hd h₀ k,
    mixed_dilation_bound hsq (hd.pow 2) h₂ k] with m hm hm'
  exact fun hl I s hs q => ⟨hm hl I s hs q, hm' hl I s hs q⟩

end Landau.Numeric
