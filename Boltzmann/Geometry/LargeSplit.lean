module

public import Boltzmann.Geometry.LargeDefs

/-!
# Splitting the large jumps

Section 3, `eq:large` (3.3). The inequalities `gain_no_drop` and
`gain_spatial_drop` control the gain when the velocity bracket stays
large. `large_split` leaves only the velocity-drop term in need of the
perpendicular change of variables.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

/-- When neither bracket halves, the gain is a bounded multiple of the loss. -/
theorem gain_no_drop {p γ : ℝ} {l : ℕ} {t : ℝ} {x v z q : Vel} (hp : 0 ≤ p)
    (hv : bracket v / 2 ≤ bracket (v + q)) (hh : H t x v / 2 ≤ H t x (v + q)) :
    lossWeight p γ l t x v z + gainWeight p γ l t x v z q ≤
      broadCoeff p * lossWeight p γ l t x v z := by
  have hV := bracket_pos v
  have hV' := bracket_pos (v + q)
  have hH : 0 < H t x v := bracket_pos _
  have hH' : 0 < H t x (v + q) := bracket_pos _
  have hK : 0 < H t x z := bracket_pos _
  have hM : 0 ≤ m p := by unfold m; linarith
  have hA := Real.rpow_le_rpow (by positivity : 0 ≤ bracket v / bracket (v + q))
    ((div_le_iff₀ hV').mpr (show bracket v ≤ 2 * bracket (v + q) by linarith)) hp
  have hB := Real.rpow_le_rpow (by positivity : 0 ≤ H t x v / H t x (v + q))
    ((div_le_iff₀ hH').mpr (show H t x v ≤ 2 * H t x (v + q) by linarith)) hM
  have hC := kinetic_nonneg p γ l v z
  unfold broadCoeff lossWeight gainWeight
  rw [add_mul, one_mul]
  apply add_le_add le_rfl
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hA hC)
    (mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hK.le (-m p)))
    (by positivity) (by positivity)).trans_eq (by ring)

/-- If H decreases, the incoming bracket H is controlled by ρK.
This is used even after exchanging the perpendicular variables. -/
theorem H_le_rho_K {t ρ : ℝ} {x v z q : Vel} (hρ : 0 ≤ ρ)
    (ho : ⟪z - v, q⟫ = 0) (hq : ‖q‖ = ‖z - v‖ * ρ)
    (hh : H t x (v + q) < H t x v / 2) :
    H t x v ≤ 6 * ρ * H t x z := by
  have ⟨h₁, _, h₃⟩ := spatial_drop ho hh
  rw [hq, ← mul_assoc] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right h₃ hρ]

/-- A spatial drop forces the velocity scale or the spatial displacement
to be large enough for the remaining velocity integral. -/
theorem spatial_drop_support {t : ℝ} {x v z q : Vel} (ho : ⟪z - v, q⟫ = 0)
    (hq : ‖q‖ ≤ ‖z - v‖) (hh : H t x (v + q) < H t x v / 2) :
    bracket x ≤ 4 * (|1 - t| * ‖z - v‖) ∨ bracket v ≤ 2 * bracket z := by
  by_cases hv : bracket v ≤ 2 * bracket z
  · exact Or.inr hv
  have hv' : bracket v ≤ 2 * ‖z - v‖ := by
    have h := bracket_sub v (z - v)
    rw [add_sub_cancel] at h
    linarith only [hv, h]
  have hu := abs_nonneg (1 - t)
  exact Or.inl (by linarith only [X_le_H_add_uV t x v, (spatial_drop ho hh).1,
    mul_le_mul_of_nonneg_left hv' hu, mul_le_mul_of_nonneg_left hq hu])

/-- The quotient bound when H drops uses the m-th power of ρ. -/
theorem spatial_drop_power {b H₀ H₁ K a : ℝ} (hb : 0 ≤ b) (hH : 0 < H₀)
    (hH' : 0 < H₁) (hK : 0 < K) (ha : 0 ≤ a) (h : H₀ ≤ a * K) :
    K ^ (-b) * (H₀ / H₁) ^ b ≤ a ^ b * H₁ ^ (-b) := by
  have h' := Real.rpow_le_rpow hH.le h hb
  rw [Real.mul_rpow ha hK.le] at h'
  rw [Real.rpow_neg hK.le, Real.div_rpow hH.le hH'.le, Real.rpow_neg hH'.le]
  field_simp
  simpa [mul_comm] using h'

/-- A large decrease in H without a large decrease in V. -/
theorem gain_spatial_drop {p γ : ℝ} {l : ℕ} {t ρ : ℝ} {x v z q : Vel} (hp : 0 ≤ p)
    (hv : bracket v / 2 ≤ bracket (v + q)) (hρ : 0 ≤ ρ)
    (ho : ⟪z - v, q⟫ = 0) (hq : ‖q‖ = ‖z - v‖ * ρ)
    (hh : H t x (v + q) < H t x v / 2) :
    gainWeight p γ l t x v z q ≤ spatialCoeff p * kinetic p γ l v z *
      (ρ ^ m p * H t x (v + q) ^ (-m p)) := by
  have hV := bracket_pos v
  have hV' := bracket_pos (v + q)
  have hH : 0 < H t x v := bracket_pos _
  have hH' : 0 < H t x (v + q) := bracket_pos _
  have hK : 0 < H t x z := bracket_pos _
  have hA := Real.rpow_le_rpow (by positivity : 0 ≤ bracket v / bracket (v + q))
    ((div_le_iff₀ hV').mpr (show bracket v ≤ 2 * bracket (v + q) by linarith)) hp
  have hB := spatial_drop_power (show 0 ≤ m p by unfold m; linarith)
    hH hH' hK (by positivity) (H_le_rho_K hρ ho hq hh)
  rw [Real.mul_rpow (by norm_num) hρ] at hB
  have hC := kinetic_nonneg p γ l v z
  unfold gainWeight spatialCoeff
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hA hC) hB
    (by positivity) (by positivity)).trans_eq (by ring)

/-- The complete pointwise decomposition of the two terms of `eq:large`. -/
theorem large_pointwise {p γ δ ρ t : ℝ} {l : ℕ} {x v z ω : Vel} (hp : 0 ≤ p)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hj : ‖jump v z ρ ω‖ = ‖z - v‖ * ρ ∧ ⟪z - v, jump v z ρ ω⟫ = 0) :
    (if δ * L x v < ‖z - v‖ * ρ then ENNReal.ofReal
      (‖z - v‖ ^ γ * W p t x z * (1 + ‖z - v‖ / bracket v) ^ l *
        (1 + W p t x (v + jump v z ρ ω) / W p t x v)) else 0) ≤
      broadTerm δ p γ l t x v z ρ ω +
        (spatialTerm p γ l t x v z ρ ω + velocityJump p γ l t x v z ρ ω) := by
  split
  case isFalse => exact bot_le
  rename_i hδ
  rw [← lossWeight_eq, mul_add, mul_one, ← gainWeight_eq, broadTerm, ite_eq_left hδ]
  have hq : ‖jump v z ρ ω‖ ≤ ‖z - v‖ :=
    hj.1.trans_le (mul_le_of_le_one_right (norm_nonneg _) hρ.2)
  have hL : lossWeight p γ l t x v z ≤ broadCoeff p * lossWeight p γ l t x v z :=
    le_mul_of_one_le_left (lossWeight_nonneg _ _ _ _ _ _ _) (by unfold broadCoeff; exact le_add_of_nonneg_right (by positivity))
  rcases lt_or_ge (bracket (v + jump v z ρ ω)) (bracket v / 2) with hv|hv
  · refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal hL) ?_)
    rw [velocityJump, velocityTerm, ite_eq_left ⟨hv, hq, hj.2⟩]
    exact le_add_self
  rcases lt_or_ge (H t x (v + jump v z ρ ω)) (H t x v / 2) with hh|hh
  · refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal hL) ?_)
    rw [spatialTerm, ite_eq_left (spatial_drop_support hj.2 hq hh)]
    exact (ENNReal.ofReal_le_ofReal (gain_spatial_drop hp hv hρ.1.le hj.2 hj.1 hh)).trans
      le_self_add
  · exact (ENNReal.ofReal_le_ofReal (gain_no_drop hp hv hh)).trans le_self_add

/-- Three-region estimate for the complete nonnegative integral. -/
theorem large_split {p s : ℝ} {N : Bool} (hp : 0 ≤ p) (A : AngularLaw s N)
    (δ γ : ℝ) (l : ℕ) (t : ℝ) (x v : Vel) :
    large A.μ δ p γ l t x v ≤
      jumpIntegral A.μ v (broadTerm δ p γ l t x v) +
        (jumpIntegral A.μ v (spatialTerm p γ l t x v) +
          jumpIntegral A.μ v (velocityJump p γ l t x v)) := by
  have : SFinite A.μ := by rw [A.μ_eq]; infer_instance
  have h₁ := jumpIntegral_add A.μ v (F := broadTerm δ p γ l t x v)
    (measurable_broadTerm δ p γ l t x v)
    (fun z ρ ω => spatialTerm p γ l t x v z ρ ω + velocityJump p γ l t x v z ρ ω)
  have h₂ := jumpIntegral_add A.μ v (F := spatialTerm p γ l t x v)
    (measurable_spatialTerm p γ l t x v) (velocityJump p γ l t x v)
  refine le_trans ?_ (h₁.trans (congrArg (jumpIntegral A.μ v
    (broadTerm δ p γ l t x v) + ·) h₂)).le
  refine lintegral_mono fun z => lintegral_mono_ae ?_
  filter_upwards [A.ae_mem] with ρ hρ
  exact lintegral_mono_ae ((ae_jump v z hρ.1.le).mono fun _ hj =>
    large_pointwise hp hρ hj)

end Boltzmann.Geometry
