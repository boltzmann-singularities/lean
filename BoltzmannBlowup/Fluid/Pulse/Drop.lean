module

public import BoltzmannBlowup.Fluid.Pulse.SpatialError
public import BoltzmannBlowup.Fluid.Pulse.MomentSums

/-!
# Summing the spatial density difference

The main terms of the one-sided difference in `eq:diff` all have
the same sign. Keeping one and summing both errors gives a bound
uniform over long truncations. Local stabilisation then supplies
the same lower bound for the full pulse.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T t : ℝ} {S : Packets} {N n : ℕ}

/-- The one-sided difference of the density of a gas. -/
def dropAt (H : Gas) (t : ℝ) (x : Vel) := rho H t 0 - rho H t x

/-- The frozen drop controls the actual drop up to the spatial modulus error. -/
theorem cell_drop : ∃ C : ℝ, 0 < C ∧ ∀ {S : Packets} {n}, Ready S n →
    ∀ {ε}, 0 < ε → ∀ T t x, mainDrop T (densityPower true) x t n ≤
      dropAt (cell ε T S (densityPower true) n) t x + C * modulus ‖x‖ * freezeRate n := by
  obtain ⟨A,hA,ha⟩ := frozen_error
  obtain ⟨B,hB,hb⟩ := signed_error
  refine ⟨A+B,by positivity,fun {S n} hn {ε} hε T t x => ?_⟩
  let L := displacement T t n
  have he : average (frozen n L) 0 = average (mask n L) 0 := by
    rw [average,average]
    simp_rw [frozen_zero]
  have h₁ := (mul_le_mul_of_nonneg_left (le_abs_self _) (sc_nonneg n (-(densityPower true)))).trans
    (ha n L x)
  have h₂ := (neg_le_abs _).trans (hb hn L x)
  rw [dropAt,rho_cell hε,rho_cell hε,smul_zero,hn.combined_density,hn.combined_density,mainDrop]
  unfold L at he h₁ h₂
  rw [he]
  linarith only [h₁,h₂]

private theorem freezeRate_partial (N J : ℕ) :
    ∑ k ∈ Finset.range J, freezeRate (N+k) ≤ ∑' k, freezeRate (k+N) := by
  simpa only [Nat.add_comm N] using
    ((summable_nat_add_iff N).mpr freezeRate_sum).sum_le_tsum (Finset.range J)
      (fun k _ => (freezeRate_pos _).le)

private theorem drop_cut (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) (J : ℕ)
    (t : ℝ) (x : Vel) :
    dropAt (cut ε T S (densityPower true) N J) t x =
      ∑ k ∈ Finset.range J, dropAt (cell ε T S (densityPower true) (N+k)) t x := by
  unfold dropAt
  rw [hN.rho_cut hε,hN.rho_cut hε,Finset.sum_sub_distrib]

/-- Lower bound from any individual frozen term after summing and
incurring one common modulus error. -/
theorem ReadyFrom.pulse_drop (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ N, ∀ t < T, ∀ x,
      mainDrop T (densityPower true) x t n ≤
        dropAt (pulse ε T S (densityPower true) N) t x + C * modulus ‖x‖ := by
  obtain ⟨A,hA,h⟩ := cell_drop
  have hh : 0 ≤ ∑' k, freezeRate (k+N) := tsum_nonneg fun _ => (freezeRate_pos _).le
  refine ⟨A * ∑' k, freezeRate (k+N),mul_nonneg hA.le hh,fun n hn t ht x => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  let d := densityPower true
  obtain ⟨J,hJ,h₁,h₂⟩ := ((eventually_gt_atTop k).and
    ((eventually_rho_cut hε ht S d N 0).and (eventually_rho_cut hε ht S d N x))).exists
  have he : dropAt (pulse ε T S d N) t x = dropAt (cut ε T S d N J) t x := by
    rw [dropAt,dropAt,h₁.eq_of_nhds,h₂.eq_of_nhds]
  rw [he,drop_cut hN hε]
  have hu := Finset.single_le_sum (f := fun k => mainDrop T d x t (N+k))
    (fun j _ => mainDrop_nonneg _ _ _ _ _) (Finset.mem_range.mpr hJ)
  refine hu.trans ((Finset.sum_le_sum fun j _ => h (hN.add j) hε T t x).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_right_comm A (∑' k, freezeRate (k+N))]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (freezeRate_partial N J)
    (mul_nonneg hA.le (modulus_nonneg (norm_nonneg x)))) _

/-- Positive drop on both sides for all sufficiently large target shells,
uniformly for all steps beyond the transverse width, up to an error
of order 1/120 in the physical step. -/
theorem ReadyFrom.diff_estimate (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ n ≥ N, ∀ t < T, T-t ≤ focusWindow n →
      ∀ r ≥ testStep n, 2*c * sc n (-(densityPower true)) - 2*C * modulus r ≤
        diff r (rho (pulse ε T S (densityPower true) N) t) := by
  obtain ⟨C,hC,h⟩ := hN.pulse_drop hε T
  obtain ⟨c,hc,hm⟩ := mainDrop_lower
  refine ⟨c,C,hc,hC,fun n hn t ht hτ r hr => ?_⟩
  obtain ⟨hp,hm'⟩ := separated_of_testStep_le hr
  have h₁ := (hm hp ht hτ (densityPower true)).trans (h n hn t ht _)
  have h₂ := (hm hm' ht hτ (densityPower true)).trans (h n hn t ht _)
  have hs : 0 < r := lt_of_lt_of_le (mul_pos (by norm_num : 0 < (4:ℝ)) (sc_pos n (γ-1))) hr
  rw [norm_neg] at h₂
  rw [norm_smul_of_nonneg hs.le,axis_norm,mul_one,dropAt] at h₁ h₂
  rw [diff]
  linarith only [h₁,h₂]

end BoltzmannBlowup.Fluid.Pulse
