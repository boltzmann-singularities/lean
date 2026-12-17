module

public import Boltzmann.Geometry.OrdinaryPointwise
public import Boltzmann.Geometry.IntegralBound

/-!
# Ordinary weighted collision estimate

Section 3, `eq:ordinary` (3.2) in `lem:geometry`. The bound
`ordinary_estimate` is uniform up to and across t = 1 when k ≥ 1.
Together with `E_line_integral_le` it gives the characteristic bound in
both kernel regimes. See `far_interpolation` for the treatment of the
outer region without dyadic summation.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Filter Set

/-- The position term of E. -/
theorem spatial_le_E (η t : ℝ) (x v : Vel) :
    bracket v * bracket x ^ (η - 2) ≤ E η t x v := by
  have hv := bracket_pos v
  unfold E
  linarith only [P_nonneg η (abs_nonneg (1 - t)),
    mul_nonneg hv.le (P_nonneg η (show 0 ≤ |1 - t| * bracket v by positivity))]

/-- The time singularity is controlled by the characteristic weight on the slab. -/
theorem time_le_E {η t : ℝ} (hη : η < 1) (ht : |1 - t| ≤ 1) (x v : Vel) :
    |1 - t| ^ (-η) ≤ 4 * E η t x v := by
  have hv := bracket_pos v
  have hx := bracket_pos x
  refine (singular_power_le_P hη (abs_nonneg _) ht).trans ?_
  unfold E
  linarith only [mul_nonneg hv.le (P_nonneg η (show 0 ≤ |1 - t| * bracket v by positivity)),
    mul_nonneg hv.le (Real.rpow_nonneg hx.le (η - 2))]

/-- The scaled velocity term is controlled by E. -/
theorem velocity_le_E (η t : ℝ) (x v : Vel) :
    bracket v * P η (|1 - t| * bracket v) ≤ E η t x v := by
  have hv := bracket_pos v
  have hx := bracket_pos x
  unfold E
  linarith only [P_nonneg η (abs_nonneg (1 - t)),
    mul_nonneg hv.le (Real.rpow_nonneg hx.le (η - 2))]

/-- Integral of the local singularity after translation. -/
theorem local_bound {γ : ℝ} (hγ : -3 < γ) (v : Vel) :
    IntegralBound (fun z : Vel => localKernel γ (z - v)) (∫ w, localKernel γ w) volume :=
  ⟨(integrable_localKernel hγ).comp_sub_right v, (integral_sub_right_eq_self _ _).le⟩

/-- Integral of the translated velocity tail. -/
theorem bracket_tail_bound {a : ℝ} (ha : 3 < a) (v : Vel) :
    IntegralBound (fun z : Vel => bracket (z - v) ^ (-a)) (tailMass a) volume :=
  ⟨(integrable_bracket_rpow_neg ha).comp_sub_right v,
    (integral_sub_right_eq_self (fun w : Vel => bracket w ^ (-a)) v).le⟩

/-- Integral of a translated spatial tail with the three-dimensional Jacobian. -/
theorem scaled_tail_bound {b : ℝ} (hb : 3 < b) (t : ℝ) (x : Vel) :
    IntegralBound (fun z : Vel => |1 - t| ^ 3 * H t x z ^ (-b)) (tailMass b) volume :=
  ⟨integrable_scaled_tail hb t x, integral_scaled_tail_le b t x⟩

/-- Numerical coefficient for the convolution estimate. -/
def convCoeff (p : ℝ) : ℝ := (2 : ℝ) ^ p * (tailMass p + tailMass p)

/-- The convolution coefficient is nonnegative. -/
theorem convCoeff_nonneg (p : ℝ) : 0 ≤ convCoeff p := by
  have h := tailMass_nonneg p
  unfold convCoeff
  positivity

/-- Integral form of the convolution estimate for the envelope. -/
theorem W_bound {p t : ℝ} (hp : 3 < p) (ht : |1 - t| ≤ 1) (x : Vel) :
    IntegralBound (W p t x) (convCoeff p * bracket x ^ (-p)) volume :=
  ⟨integrable_weight hp (show 0 ≤ m p by unfold m; linarith) t x, integral_W_le hp ht x⟩

/-- The integrated middle majorant is controlled by the spatial term of E. -/
theorem ordinary_middle_bound {p η t : ℝ} (hp : 5 < p) (hη : 0 ≤ η)
    (ht : |1 - t| ≤ 1) (l : ℕ) (x v : Vel) :
    IntegralBound
      (fun z => 68 * (5 : ℝ) ^ l * bracket v * bracket x ^ 2 * W p t x z)
      (68 * (5 : ℝ) ^ l * convCoeff p * E η t x v) volume := by
  have hv := bracket_pos v
  have hC := convCoeff_nonneg p
  have h := (W_bound (show 3 < p by linarith) ht x).const_mul
    (show 0 ≤ 68 * (5 : ℝ) ^ l * bracket v * bracket x ^ 2 by positivity)
  refine h.trans ?_
  have hX : bracket x ^ 2 * bracket x ^ (-p) ≤ bracket x ^ (η - 2) := by
    rw [← Real.rpow_ofNat, ← Real.rpow_add (bracket_pos _)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by linarith)
  calc
    _ = 68 * (5 : ℝ) ^ l * convCoeff p * (bracket v * (bracket x ^ 2 * bracket x ^ (-p))) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hX hv.le).trans
      (spatial_le_E η t x v)) (by positivity)

/-- The integrated far majorant is controlled by the time singularity. -/
theorem ordinary_far_bound {p a η t : ℝ} (hp : 5 < p) (ha : 3 < a) (hη : η < 1)
    (ht : |1 - t| ≤ 1) (l : ℕ) (x v : Vel) :
    IntegralBound
      (fun z => farCoeff p l * |1 - t| ^ (-η) *
        ((2 : ℝ) ^ a * bracket (z - v) ^ (-a) + |1 - t| ^ 3 * H t x z ^ (-m p)))
      (4 * farCoeff p l * ((2 : ℝ) ^ a * tailMass a + tailMass (m p)) * E η t x v)
      volume := by
  have hc : 0 ≤ farCoeff p l := by unfold farCoeff; positivity
  have hg := ((bracket_tail_bound ha v).const_mul (show 0 ≤ (2 : ℝ) ^ a by positivity)).add
    (scaled_tail_bound (show 3 < m p by unfold m; linarith) t x)
  refine (hg.const_mul (show 0 ≤ farCoeff p l * |1 - t| ^ (-η) by positivity)).trans ?_
  have h₁ := tailMass_nonneg a
  have h₂ := tailMass_nonneg (m p)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (time_le_E hη ht x v) hc)
    (show 0 ≤ (2 : ℝ) ^ a * tailMass a + tailMass (m p) by positivity)).trans_eq (by ring)

/-- Explicit constant in the ordinary collision bound. -/
def ordinaryCoeff (p γ σ η : ℝ) (l : ℕ) : ℝ :=
  (2 : ℝ) ^ l * 2 * (∫ w, localKernel γ w) + 68 * (5 : ℝ) ^ l * convCoeff p +
    4 * farCoeff p l * ((2 : ℝ) ^ farIndex p γ σ η l * tailMass (farIndex p γ σ η l) +
      tailMass (m p))

/-- Nonnegativity of the ordinary collision constant. -/
theorem ordinaryCoeff_nonneg (p γ σ η : ℝ) (l : ℕ) : 0 ≤ ordinaryCoeff p γ σ η l := by
  have h₀ : 0 ≤ ∫ w, localKernel γ w := integral_nonneg (localKernel_nonneg γ)
  have h₁ := convCoeff_nonneg p
  have h₂ := tailMass_nonneg (farIndex p γ σ η l)
  have h₃ := tailMass_nonneg (m p)
  unfold ordinaryCoeff farCoeff
  positivity

/-- The ordinary estimate with a freely chosen integrability margin. -/
theorem ordinary_bound {p γ σ η t : ℝ} {l : ℕ} (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (hσ : 0 ≤ σ) (hσ' : σ < 1) (hη₀ : 0 ≤ η) (hη : η < 1)
    (ha : 3 < farIndex p γ σ η l) (ht : |1 - t| ≤ 1) (ht' : t = 1 → η = 0) (x v : Vel) :
    IntegralBound (ordinary γ σ l p t x v)
      (ordinaryCoeff p γ σ η l * E η t x v) volume := by
  have h₀ := (local_bound hγ v).const_mul (show 0 ≤ (2 : ℝ) ^ l * 2 by positivity)
  have hp₀ : 0 ≤ p := by linarith
  have h₁ := h₀.trans (le_mul_of_one_le_right
    (h₀.nonneg fun z => mul_nonneg (by positivity) (localKernel_nonneg _ _)) (one_le_E η t x v))
  have h₂ := ordinary_middle_bound hp hη₀ ht l x v
  have h₃ := ordinary_far_bound hp ha hη ht l x v
  have h : IntegralBound (ordinaryMajorant γ σ η l p t x v)
      (ordinaryCoeff p γ σ η l * E η t x v) volume := by
    unfold ordinaryCoeff
    rw [add_mul, add_mul]
    exact (h₁.add h₂).add h₃
  exact h.mono (measurable_ordinary _ _ _ _ _ _ _) (ordinary_nonneg _ _ _ _ _ _ _)
    (ordinary_le_majorant hp₀ hγ' hσ hσ' hη₀ hη ha ht' x v)

/-- Section 3, `eq:ordinary` under the manuscript assumptions, including
the singularity time exactly when the first time derivative is regular there. -/
theorem ordinary_estimate {p γ s t : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : k p γ s = 0 → t ≠ 1) (x v : Vel) :
    IntegralBound (ordinary γ (sigma p γ s N) (ell p γ s) p t x v)
      (ordinaryCoeff p γ (sigma p γ s N) (eta p γ s) (ell p γ s) * E (eta p γ s) t x v)
      volume := by
  refine ordinary_bound hp.p_gt hp.γ_gt hp.γ_le hp.sigma_nonneg hp.sigma_lt_one
    hp.eta_nonneg hp.eta_lt_one ?_ ?_ ?_ x v
  · have h := hp.delta_lt_eta
    unfold delta at h
    unfold farIndex
    linarith
  · exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · intro ht1
    exact ite_eq_right (fun hk => ht' hk ht1)

end Boltzmann.Geometry
