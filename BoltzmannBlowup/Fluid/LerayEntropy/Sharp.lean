module

public import BoltzmannBlowup.Fluid.LerayEntropy.Root

/-!
# A sharp entropy inequality for square-root tests

For the sharp lower bound in Remark 4, `sec:conclude`, the square
of the fluctuation must occur with its full second-order coefficient.
`sharp_test` controls the error against any test bounded by a fixed
multiple of √M, without an upper or lower pointwise bound on F.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

variable {x y a r B ε : ℝ}

private def gap (x y : ℝ) := x^2 * (2*(Real.log x - Real.log y)) - x^2 + y^2

private theorem gap_eq (v : Vel) (ha : 0 ≤ a) :
    gap (Real.sqrt a) (sqrtM v) = entropyTerm v a := by
  rcases ha.eq_or_lt with he | he
  · simp [← he,gap,entropyTerm,sqrtM_sq]
  rw [gap, Real.sq_sqrt ha,sqrtM_sq,Real.log_sqrt ha,
    show Real.log (sqrtM v) = _ from Real.log_sqrt (M_pos v).le,
    entropyTerm,Real.log_div he.ne' (M_pos v).ne']
  ring

private theorem above (hy : 0 < y) (h : y ≤ x) : 2 * (x-y)^2 ≤ gap x y := by
  have hh := mul_le_mul_of_nonneg_left (mean_log hy h) (sq_nonneg x)
  apply le_of_mul_le_mul_right _ (add_pos (hy.trans_le h) hy)
  unfold gap
  linarith only [hh,pow_nonneg (sub_nonneg.mpr h) 3]

private theorem tangent (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) :
    (x-y)^2 ≤ 2*y * (x*(Real.log x - Real.log y) - x + y) := by
  let g (u : ℝ) := 2*y * (u*(Real.log u - Real.log y) - u + y) - (u-y)^2
  let d (u : ℝ) := 2*y * (Real.log u - Real.log y) - 2*(u-y)
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt g (d u) u := by
    have h₀ := hasDerivAt_id' u
    have h₁ := h₀.mul ((Real.hasDerivAt_log hu.ne').sub_const (Real.log y))
    have h₂ := (((h₁.sub h₀).add_const y).const_mul (2*y)).sub ((h₀.sub_const y).pow 2)
    simpa only [one_mul,mul_inv_cancel₀ hu.ne',g,d,add_sub_cancel_right,
      mul_one,Nat.cast_ofNat,Nat.reduceSub,pow_one] using! h₂
  have hn (u : ℝ) (hu : 0 < u) : d u ≤ 0 := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hy)) hy.le
    rw [Real.log_div hu.ne' hy.ne',mul_sub y (u/y),mul_div_cancel₀ _ hy.ne'] at hh
    unfold d
    linarith only [hh]
  have hm : AntitoneOn g (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ioi _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => hn u (interior_subset hu))
  have hh := hm hx hy h
  simpa [g,sub_nonneg] using hh

/-- The exact second-order lower estimate, with a cubic remainder
only when the density drops below equilibrium. -/
theorem entropy_cubic (v : Vel) (ha : 0 ≤ a) :
    let d := Real.sqrt a - sqrtM v
    2*d^2 * sqrtM v ≤ entropyTerm v a * sqrtM v + |d| * d^2 := by
  intro d
  have hy := sqrtM_pos v
  rw [← gap_eq v ha]
  rcases le_total (sqrtM v) (Real.sqrt a) with h | h
  · exact (mul_le_mul_of_nonneg_right (above hy h) hy.le).trans
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  · have hx := Real.sqrt_nonneg a
    unfold d
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases hx.eq_or_lt with he | he
    · rw [← he]
      unfold gap
      exact le_of_eq (by ring)
    · have hh := mul_le_mul_of_nonneg_left (tangent he hy h) he.le
      unfold gap
      linarith only [hh]

private theorem test_aux (v : Vel) (ha : 0 ≤ a) (hr : |r| ≤ B * sqrtM v) :
    let d := Real.sqrt a - sqrtM v
    4*d*r - 2*r^2 ≤ entropyTerm v a + 4*B*d^2 := by
  intro d
  rcases le_total |d| (4*|r|) with h | h
  · have hh : |d| * d^2 ≤ 4*(B*sqrtM v) * d^2 :=
      mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
        (sq_nonneg _)
    have hc : 2*d^2 * sqrtM v ≤ entropyTerm v a * sqrtM v + |d| * d^2 :=
      entropy_cubic v ha
    apply le_of_mul_le_mul_right _ (sqrtM_pos v)
    linarith only [hh,hc,
      mul_nonneg (sq_nonneg (d-r)) (sqrtM_pos v).le]
  · have hh := mul_le_mul_of_nonneg_left h (abs_nonneg d)
    rw [← sq, sq_abs] at hh
    have he : d^2 ≤ entropyTerm v a := sqrt_entropy v ha
    have hB := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hr) (sqrtM_pos v)
    have hw := le_abs_self (d*r)
    rw [abs_mul] at hw
    linarith only [he,hw,hh,sq_nonneg r,mul_nonneg hB (sq_nonneg d)]

/-- A linear test lower bound for the scaled entropy. The first constant
is sharp, and the error only costs ε times a fixed multiple of the L² norm. -/
theorem sharp_test (hε : 0 < ε) (v : Vel) (ha : 0 ≤ a)
    (hr : |r| ≤ B * sqrtM v) :
    let u := (Real.sqrt a - sqrtM v) / ε
    4*u*r - 2*r^2 ≤ entropyTerm v a / ε^2 + 4*ε*B*u^2 := by
  have hb : |ε*r| ≤ ε*B * sqrtM v := by
    rw [abs_mul,abs_of_pos hε,mul_assoc]
    exact mul_le_mul_of_nonneg_left hr hε.le
  have hh := test_aux v ha hb
  dsimp only at hh ⊢
  field_simp
  linarith only [hh]

end BoltzmannBlowup.Fluid.LerayEntropy
