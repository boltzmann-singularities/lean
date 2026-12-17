module

public import BoltzmannSoft.Regularity.Bilinear
public import BoltzmannSoft.Regularity.Product
public import BoltzmannSoft.Regularity.PhaseSmooth

/-!
# Product estimate in physical coordinates

Equation `eq:product` (2.8), §2.4. The weight `paperWeight` includes both
the exact logarithmic width and the Gaussian at rate one half.
`integrable_paper_product` gives absolute convergence of both physical
integrals. In `paper_product_uniform`, for fixed γ, the constant works
simultaneously for all normalised angular cutoffs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannSoft.Regular

variable {T t : ℝ}

/-- The transported order-j weight of §2.4. -/
def paperWeight (k : Kernel) (j : ℕ) : Gas :=
  fun t x v => Z k j (1/2) (x - t • v, v)

/-- In the notation of (2.8) this is B(V)D(V + |Y|)ʲ exp(−|Y|²/2). -/
theorem paperWeight_eq (k : Kernel) (j : ℕ) (t : ℝ) (x v : Vel) :
    paperWeight k j t x v =
      profile k v * radialWidth k (bracket v + ‖focusY t x v‖) ^ j *
        Real.exp (-(‖focusY t x v‖ ^ 2) / 2) := by
  have he : Y (x - t • v,v) = focusY t x v := by unfold Y focusY; dsimp; module
  simp only [paperWeight,Z,orderWeight,paperRadius,he]
  congr 2
  ring

/-- The order weight is constant on each free line. -/
theorem moving_paperWeight (k : Kernel) (j : ℕ) (t : ℝ) (z : Phase) :
    moving (paperWeight k j) t z = Z k j (1/2) z := by
  simp only [moving,paperWeight,add_sub_cancel_right,Prod.mk.eta]

/-- A common majorant for the two integrands of (2.8) in relative velocity. -/
theorem paper_majorant (i j : ℕ) (hT : T < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : Kernel, ∀ S : Split, ∀ t ≤ T, ∀ z p,
      |multiplier k p * pair S (moving (paperWeight k i)) (moving (paperWeight k j)) t z p| ≤
        A * Z k (i+j) (1/2) z * (multiplier k p * partnerGaussian t z p) := by
  obtain ⟨A,hA,ha⟩ := product_bound (i+j) hT (le_refl (1/2 : ℝ))
  refine ⟨A,hA,fun k S t ht z p => ?_⟩
  simp only [pair,moving_paperWeight]
  rw [abs_of_nonneg (mul_nonneg (multiplier_nonneg ..)
    (mul_nonneg (Z_pos ..).le (Z_pos ..).le))]
  exact (mul_le_mul_of_nonneg_left (ha k i j rfl S t ht z p) (multiplier_nonneg ..)).trans_eq
    (by ring)

/-- Absolute integrability in relative velocity and scattering direction. -/
theorem integrable_relative_product (k : Kernel) (i j : ℕ) (S : Split) (ht : t < 1) (z : Phase) :
    Integrable (fun p => multiplier k p *
      pair S (moving (paperWeight k i)) (moving (paperWeight k j)) t z p) collisionMeasure := by
  obtain ⟨A,_,ha⟩ := paper_majorant i j ht
  obtain ⟨_,_,hi⟩ := partner_integral k ht
  have hc (b : CollisionSpace → Vel) (hb : Continuous b) :
      Continuous (fun p => shift t z (b p)) := by unfold shift; fun_prop
  refine ((hi t le_rfl z).1.const_mul (A * Z k (i+j) (1/2) z)).mono' ?_ ?_
  · simp only [pair,moving_paperWeight]
    exact ((measurable_multiplier k).mul
      (((continuous_Z k i _).comp (hc _ S.left_cont)).mul
       ((continuous_Z k j _).comp (hc _ S.right_cont))).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact ha k S t le_rfl z p

/-- The gain integrand and the frequency integrand in (2.8) are absolutely
integrable, including for −3 < γ ≤ −2 and arbitrary integrable cutoffs. -/
theorem integrable_paper_product (k : Kernel) (i j : ℕ) (ht : t < 1) (x v : Vel) :
    Integrable (gainTerm k (paperWeight k i t x) (paperWeight k j t x) v) collisionMeasure ∧
    Integrable (fun w => ‖v - w‖ ^ k.γ * paperWeight k j t x w) := by
  let z : Phase := (x - t • v,v)
  have hp : moving (paperWeight k i) t z ≠ 0 := by
    rw [moving_paperWeight]
    exact (Z_pos ..).ne'
  have h₁ := outgoing_integrable k _ _ t z (integrable_relative_product k i j outgoing ht z)
  have h₂ := incoming_integrable k _ _ t z hp (integrable_relative_product k i j incoming ht z)
  simpa only [z,sub_add_cancel] using And.intro h₁ h₂

/-- Product bound (2.8) with one constant for every angular law at the
specified exponent. No regularity or supremum bound on the angular kernel
is required. -/
theorem paper_product_uniform (k₀ : Kernel) (i j : ℕ) (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → ∀ t ≤ T, ∀ x v,
      gain k (paperWeight k i) (paperWeight k j) t x v +
      paperWeight k i t x v * loss k (paperWeight k j) t x v ≤
        C * paperWeight k (i+j) t x v := by
  obtain ⟨A,hA,ha⟩ := paper_majorant i j hT
  obtain ⟨B,hB,hb⟩ := partner_integral_uniform k₀ hT
  refine ⟨2*A*B,by positivity,fun k hk t ht x v => ?_⟩
  let z : Phase := (x - t • v,v)
  obtain ⟨hi,h⟩ := hb k hk t ht z
  have hz := Z_pos k (i+j) (1/2) z
  have h₁ (S : Split) :
      bilinear S (multiplier k) (moving (paperWeight k i)) (moving (paperWeight k j)) t z ≤
        A * Z k (i+j) (1/2) z * B := by
    unfold bilinear
    refine (integral_mono (integrable_relative_product k i j S (ht.trans_lt hT) z)
      (hi.const_mul (A * Z k (i+j) (1/2) z))
      (fun p => (le_abs_self _).trans (ha k S _ ht z p))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h₂ := (add_le_add (h₁ outgoing) (h₁ incoming)).trans_eq
    (show _ = 2*A*B * Z k (i+j) (1/2) z by ring)
  rw [outgoing_eq, incoming_eq k _ _ t z
    (integrable_relative_product k i j incoming (ht.trans_lt hT) z)] at h₂
  simpa only [moving,z,sub_add_cancel,paperWeight] using h₂

/-- Equation (2.8) for a fixed soft potential. -/
theorem paper_product (k : Kernel) (i j : ℕ) (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ T, ∀ x v,
      gain k (paperWeight k i) (paperWeight k j) t x v +
      paperWeight k i t x v * loss k (paperWeight k j) t x v ≤
        C * paperWeight k (i+j) t x v := by
  obtain ⟨C,hC,h⟩ := paper_product_uniform k i j hT
  exact ⟨C,hC,h k rfl⟩

end BoltzmannSoft.Regular
