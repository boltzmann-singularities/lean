module

public import BoltzmannBlowup.Fluid.Regular.PhaseRegularity

/-!
# Interpolation of rapid decay and phase smoothness

For `sec:regular`, rapid decay of the value and bounded mixed differences
of all orders imply rapid decay of all derivatives. We apply a quantitative
line quotient estimate with increment inversely proportional to the
desired weight. The argument applies to both velocity and full phase
weights. Uniform boundedness then controls the operator norms.
-/

@[expose] public section
noncomputable section

open Set
open BoltzmannBlowup.Regular (derivative_of_increments)

namespace BoltzmannBlowup.Fluid.Regular

/-- Polynomial weights that are comparable at distance at most one. -/
structure Weight (w : Phase → ℝ) : Prop where
  /-- Unit lower bound. -/
  one : ∀ z, 1 ≤ w z
  /-- Comparison at short increments. -/
  step : ∀ z h, ‖h‖ ≤ 1 → w z ≤ 2 * w (z+h)

/-- The weight of the full phase norm. -/
theorem phase_weight : Weight (fun z : Phase => 1+‖z‖) := by
  refine ⟨fun _ => le_add_of_nonneg_right (norm_nonneg _),fun z h hh => ?_⟩
  have hb := norm_sub_le (z+h) h
  rw [add_sub_cancel_right] at hb
  linarith [norm_nonneg (z+h)]

/-- The weight of the velocity norm. -/
theorem velocity_weight : Weight (fun z : Phase => 1+‖z.2‖) := by
  refine ⟨fun _ => le_add_of_nonneg_right (norm_nonneg _),fun z h hh => ?_⟩
  simp only [Prod.snd_add]
  have hb := norm_sub_le (z.2+h.2) h.2
  rw [add_sub_cancel_right] at hb
  linarith [norm_nonneg (z.2+h.2),norm_snd_le h]

/-- Uniform polynomial decay of the values of a family of functions. -/
def Rapid {ι : Type*} (w : Phase → ℝ) (S : ℝ) (F : ι → Material) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, t ∈ Icc 0 S → ∀ z, w z ^ k * |F i t z| ≤ C

variable {ι : Type*} {w : Phase → ℝ} {S : ℝ} {F : ι → Material}

/-- Every nonnegative integer power of the weight is positive. -/
theorem Weight.pos (hw : Weight w) (z : Phase) (k : ℕ) : 0 < w z ^ k :=
  pow_pos (zero_lt_one.trans_le (hw.one z)) _

private theorem Weight.quotient {k : ℕ} {A : ℝ} {f : Phase → ℝ}
    (hw : Weight w) (hf : ∀ z, w z ^ (k+k) * |f z| ≤ A)
    (z h : Phase) (hr : ‖((w z ^ k * (1+‖h‖))⁻¹ : ℝ) • h‖ ≤ 1) :
    w z ^ k * |BoltzmannBlowup.Regular.quotient f z h (w z ^ k * (1+‖h‖))⁻¹| ≤
      (1+‖h‖) * (2^(k+k)*A+A) := by
  let y := z + (w z ^ k * (1+‖h‖))⁻¹ • h
  have hp := hw.pos z k
  have h₁ : w z ^ (k+k) * |f y| ≤ 2^(k+k) * A := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans (hw.one z)) (hw.step z _ hr) (k+k)) (abs_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf y) (by positivity)
  have h₂ : w z ^ (k+k) * |f y - f z| ≤ 2^(k+k)*A+A := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (hw.pos z _).le).trans ?_
    rw [mul_add]
    exact add_le_add h₁ (hf z)
  rw [BoltzmannBlowup.Regular.quotient,inv_inv,abs_mul,abs_of_pos (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+‖h‖))
  unfold y
  rw [pow_add]
  exact le_of_eq (by ring)

/-- A rapidly decaying regular family retains rapid decay upon taking
any phase line derivative. -/
theorem Rapid.line (hr : Rapid w S F) (hw : Weight w) (hf : SmoothBounds S F) (h : Phase) :
    Rapid w S (fun i t z => lineDeriv ℝ (F i t) z h) := by
  intro k
  obtain ⟨A,hA,ha⟩ := hr (k+k)
  obtain ⟨_,_,h₁⟩ := hf.first
  obtain ⟨B,hB,h₂⟩ := hf.second
  refine ⟨B * ‖h‖^2 / 2 + (1+‖h‖) * (2^(k+k)*A+A),by positivity,fun i t ht z => ?_⟩
  let r := (w z ^ k * (1+‖h‖))⁻¹
  have hp := hw.pos z k
  have hr₀ : 0 < r := by unfold r; positivity
  have hstep : ‖r • h‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg hr₀.le]
    unfold r
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact (le_add_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (hw.one z)))
  have hsmall : w z ^ k * |r| ≤ 1 := by
    rw [abs_of_pos hr₀]
    unfold r
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact le_mul_of_one_le_right hp.le (le_add_of_nonneg_right (norm_nonneg _))
  have hb := (derivative_of_increments (h₁ i t ht z) (h₂ i t ht z)).2 h r hr₀.ne' hstep
  rw [Real.dist_eq] at hb
  let q := BoltzmannBlowup.Regular.quotient (F i t) z h r
  let d := lineDeriv ℝ (F i t) z h
  have hd : |d| ≤ B * |r| * ‖h‖^2 / 2 + |q| :=
    (by simpa only [sub_add_cancel] using abs_add_le (d-q) q :
      |d| ≤ |d-q| + |q|).trans (add_le_add_left hb _)
  refine (mul_le_mul_of_nonneg_left hd hp.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (hw.quotient (ha i t ht) z h hstep)
  calc
    _ = (w z ^ k * |r|) * (B * ‖h‖^2 / 2) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hsmall

/-- Rapid decay of every fixed mixed phase derivative. -/
theorem Rapid.mixed (hr : Rapid w S F) (hw : Weight w) (hf : SmoothBounds S F)
    (l : List Phase) : Rapid w S (fun i t => InitialChain.mixed (F i t) l) := by
  induction l with
  | nil => exact hr
  | cons h l ih => exact ih.line hw (hf.mixed l) h

/-- Rapid decay in the operator norm of each iterated phase derivative. -/
theorem Rapid.iterated (hr : Rapid w S F) (hw : Weight w) (hf : SmoothBounds S F)
    (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, t ∈ Icc 0 S → ∀ z,
      w z ^ k * ‖iteratedFDeriv ℝ n (F i t) z‖ ≤ C := by
  let T := fun p : ι × Icc 0 S × Phase =>
    w p.2.2 ^ k • iteratedFDeriv ℝ n (F p.1 p.2.1) p.2.2
  have h (u : Fin n → Phase) : ∃ C : ℝ, ∀ p, ‖T p u‖ ≤ C := by
    obtain ⟨l,he⟩ := iterated_eq_mixed u
    obtain ⟨A,_,ha⟩ := hr.mixed hw hf l k
    refine ⟨A,fun ⟨i,t,z⟩ => ?_⟩
    change ‖w z ^ k • (iteratedFDeriv ℝ n (F i t) z u)‖ ≤ A
    rw [norm_smul,Real.norm_of_nonneg (hw.pos z k).le,Real.norm_eq_abs,
      congrFun (he _ (hf.smooth i t.property)) z]
    exact ha i t t.property z
  obtain ⟨C,hc⟩ := InitialChain.uniform_norm_family (A := Phase) T h
  refine ⟨max C 0,le_max_right ..,fun i t ht z => ?_⟩
  have hb := hc (i,⟨t,ht⟩,z)
  change ‖w z ^ k • iteratedFDeriv ℝ n (F i t) z‖ ≤ C at hb
  rw [norm_smul,Real.norm_of_nonneg (hw.pos z k).le] at hb
  exact hb.trans (le_max_left ..)

end BoltzmannBlowup.Fluid.Regular
