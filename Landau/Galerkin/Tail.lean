module

public import Landau.Galerkin.Power
public import Landau.Galerkin.Completeness

/-!
# One derivative controls the Fourier tail in §3.1

Each omitted frequency has squared length greater than N². The
weighted finite-sum estimate therefore controls every finite tail
by N⁻² times the integrated first-order energy. Passing to the limit
by Fourier completeness proves the same bound for the full residual.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Landau.Galerkin.Cube

variable (c : Cube)

/-- The cost of omitting a finite annulus of Fourier coefficients. -/
theorem finite_tail {N M : ℕ} (hNM : N ≤ M) (u : Phase → ℝ) :
    (N : ℝ) ^ 2 * ((∑ k ∈ frequencies M, c.power k u) -
      (∑ k ∈ frequencies N, c.power k u)) ≤
      ∑ k ∈ frequencies M, (lengthSq k : ℝ) * c.power k u := by
  rw [← Finset.sum_sdiff_eq_sub (frequencies_mono hNM), Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.sdiff_subset (s := frequencies M) (t := frequencies N))
    (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (c.power_nonneg k u)))
  refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (c.power_nonneg k u)
  have h : N ^ 2 < lengthSq k := lt_of_not_ge (fun h =>
    (Finset.mem_sdiff.mp hk).2 (mem_frequencies.mpr h))
  exact_mod_cast h.le

/-- The residual has mass at most C/N² times the integrated order-one
energy, uniformly in all smooth inputs supported inside the cube. -/
theorem fourier_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ (u : Phase → ℝ), ContDiff ℝ ∞ u →
      tsupport u ⊆ interior c.region →
      (∫ x in c.region, ((c.fourier N).apply u x - u x) ^ 2) ≤
        C / (N : ℝ) ^ 2 * energySq c.region 1 u := by
  obtain ⟨C, hC, hp⟩ := c.weighted_power_bound
  refine ⟨C, hC, fun N hN u hu hs => ?_⟩
  let A := C / (N : ℝ) ^ 2 * energySq c.region 1 u
  have hlim := (projection_tendsto c u hu.continuous).const_add A
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with M hNM
  have htail : (∑ k ∈ frequencies M, c.power k u) -
      (∑ k ∈ frequencies N, c.power k u) ≤ A := by
    unfold A
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact (c.finite_tail hNM u).trans (hp M u hu hs)
  have he (m : ℕ) := (c.fourier_spectral m).pythagoras c.compact hu.continuous
  simp_rw [integral_sq_fourier c _ hu.continuous] at he
  linarith only [he N, he M, htail]

end Landau.Galerkin.Cube
