module

public import BoltzmannBlowup.Fluid.Pulse.Scale

/-!
# A geometric splitting lemma at the critical scale

§6.2, `eq:diff`. To show sharpness of the density gap, sum a low-frequency bound
of order $r 2^{(a-d)n}$ and a high-frequency bound of order $2^{-dn}$
on opposite sides of $r=2^{-an}$. The resulting $r^{d/a}$ estimate holds
uniformly in the first shell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Gap

open Pulse

private theorem increasing_sum {a : ℝ} (ha : 0 < a) :
    ∃ C > (0:ℝ), ∀ N m : ℕ, (∑ i ∈ Finset.range m, sc (N+i) a) ≤ C * sc (N+m) a := by
  have hp : 1 < sc 1 a := by
    rw [sc, pow_one]
    exact Real.one_lt_rpow (by norm_num) ha
  let C := (sc 1 a - 1)⁻¹
  have hc : 0 < C := inv_pos.mpr (sub_pos.mpr hp)
  have he : C + 1 = C * sc 1 a := by
    have ht : C * (sc 1 a - 1) = 1 := inv_mul_cancel₀ (sub_pos.mpr hp).ne'
    linarith only [ht]
  refine ⟨C,hc,fun N m => ?_⟩
  induction m with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using
      (mul_nonneg hc.le (sc_nonneg (N+0) a))
  | succ m ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc, sc_add (N+m)]
    refine (add_le_add_left ih _).trans_eq ?_
    rw [← add_one_mul,he]
    ring

private theorem locate {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (N : ℕ) :
    ∃ m : ℕ, sc (N+m+1) (-a) < r ∧ (m = 0 ∨ r ≤ sc (N+m) (-a)) := by
  have ht : Tendsto (fun m : ℕ => N+m+1) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_add_left i N).trans (Nat.le_succ _)) tendsto_id
  have hs := (tendsto_sc_zero (neg_lt_zero.mpr ha)).comp ht
  have h : ∃ m : ℕ, sc (N+m+1) (-a) < r := (hs.eventually_lt_const hr).exists
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases hm : Nat.find h with
  | zero => exact Or.inl rfl
  | succ m =>
    right
    rw [← Nat.add_assoc]
    exact le_of_not_gt (Nat.find_min h (by omega))

private theorem power {a d r : ℝ} (ha : 0 < a) (hd : 0 < d)
    {n : ℕ} (h : sc (n+1) (-a) < r) : sc n (-d) ≤ sc 1 d * r^(d/a) := by
  have hu := Real.rpow_le_rpow (sc_nonneg _ _) h.le (div_pos hd ha).le
  rw [sc_rpow, show -a * (d/a) = -d by field_simp, sc_add, ← sc_inv 1] at hu
  rw [← div_eq_mul_inv, div_le_iff₀ (sc_pos _ _), mul_comm] at hu
  exact hu

/-- Endpoint summation of two geometric shell estimates. -/
theorem geometric {a d A B : ℝ} (hd : 0 < d) (ha : d < a) (hA : 0 < A) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ (N : ℕ) {r s : ℝ} {f : ℕ → ℝ}, 0 < r → HasSum f s →
      (∀ i, |f i| ≤ A * r * sc (N+i) (a-d)) →
      (∀ i, |f i| ≤ B * sc (N+i) (-d)) → |s| ≤ C * r^(d/a) := by
  obtain ⟨L,hL,h⟩ := increasing_sum (sub_pos.mpr ha)
  let H := ∑' j, sc j (-d)
  have hH : 0 ≤ H := tsum_nonneg fun _ => sc_nonneg _ _
  have h₀ := hd.trans ha
  have h₁ := sc_pos 1 d
  refine ⟨(A*L+B*H) * sc 1 d,by positivity,?_⟩
  intro N r s f hr hs hlow hhigh
  obtain ⟨m,hm,hb⟩ := locate h₀ hr N
  have h₂ := sc_pos (N+m) (-d)
  have hl : |∑ i ∈ Finset.range m, f i| ≤ A * L * sc (N+m) (-d) := by
    rcases hb with rfl | hb
    · rw [Finset.range_zero,Finset.sum_empty,abs_zero]
      positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hlow i).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hb hA.le) (h N m)
      (Finset.sum_nonneg fun _ _ => sc_nonneg _ _) (mul_nonneg hA.le (sc_nonneg _ _))).trans_eq ?_
    rw [mul_mul_mul_comm, sc_mul, show -a + (a-d) = -d by ring]
  have hu : |∑' j, f (j+m)| ≤ B * H * sc (N+m) (-d) := by
    rw [← Real.norm_eq_abs, mul_right_comm]
    refine ((summable_nat_add_iff m).mpr hs.summable).hasSum.norm_le_of_bounded
      ((summable_sc (neg_lt_zero.mpr hd)).hasSum.mul_left _) (fun j => ?_)
    rw [Real.norm_eq_abs]
    refine (hhigh _).trans_eq ?_
    rw [Nat.add_comm j m, ← Nat.add_assoc, sc_add (N+m), mul_assoc]
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m]
  refine (abs_add_le _ _).trans ((add_le_add hl hu).trans ?_)
  rw [← add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (power h₀ hd hm) (by positivity)

end BoltzmannBlowup.Fluid.GaussianPulse.Gap
