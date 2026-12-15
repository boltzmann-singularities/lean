module

public import BoltzmannBlowup.Torus.Regularity.CarlemanIntegrand

/-!
# Pointwise jet bound of the integrand of the distant gain (§3.2, `eq:dergain`)

`carlemanPhi` is the integrand `carlemanPhiF` restricted to `|ũ| > λ₀` and to the
full-measure set `⟪â, e₃⟫ > -1`, as a function of the phase point `z` and
of `ω = (ũ, s) ∈ ℝ³ × E₀`. Its phase derivatives vanish off the closed region
`‖z‖ ≤ r₁`, `|σ|² ≤ 3|E|²`, `n + 1 ≤ |ũ| g₁` (`carlemanPhiF_iteratedFDeriv_eq_zero`),
and on that region they are bounded by
`A M² |ũ|⁻² W_*(fast) W_*(slow) (2D(slow)+1)⁸` (`carleman_phi_bound`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The rotated plane variable `y₀ = R(e₃, â) s`. -/
def carlemanY0 (ω : Vel × carlemanE0) : Vel := carlemanRot carlemanE3 (carlemanN ω.1) ω.2

/-- The condition on `ũ` under which the integrand is the smooth formula. -/
def carlemanCond (lam0 : ℝ) (u : Vel) : Prop := lam0 < ‖u‖ ∧ -1 < ⟪carlemanN u, carlemanE3⟫

open scoped Classical in
/-- The integrand of the truncated gain difference in the variables `ω = (ũ, s)`. -/
def carlemanPhi (g : Gas) (t : ℝ) (n m : ℕ) (η : Vel × Vel → ℝ) (lam0 : ℝ) (z : Vel × Vel)
    (ω : Vel × carlemanE0) : ℝ :=
  if carlemanCond lam0 ω.1 then carlemanPhiF g t n m η ω.1 (carlemanY0 ω) z else 0

/-- The closed region of phase points where the derivatives may not vanish. -/
def carlemanRegion (t : ℝ) (n : ℕ) (r₁ : ℝ) (u y0 : Vel) (z : Vel × Vel) : Prop :=
  ‖z‖ ≤ r₁ ∧ ‖‖u‖⁻¹ • y0‖ ^ 2 ≤ 3 * ‖carlemanEv (carlemanLp (τ t) u z + carlemanP0 u y0)‖ ^ 2 ∧
    (n : ℝ) + 1 ≤ ‖u‖ * carlemanG1 (carlemanLp (τ t) u z + carlemanP0 u y0)

private theorem carleman_cont_E (t : ℝ) (u y0 : Vel) :
    Continuous (fun z => ‖carlemanEv (carlemanLp (τ t) u z + carlemanP0 u y0)‖ ^ 2) :=
  ((carlemanEv_contDiff.continuous.comp ((carlemanLp (τ t) u).continuous.add continuous_const)).norm).pow 2

/-- `g₁` is continuous. -/
theorem carlemanG1_continuous : Continuous carlemanG1 := by
  unfold carlemanG1
  exact Real.continuous_sqrt.comp ((carlemanEv_contDiff.continuous.norm.pow 2).add
    ((continuous_fst.comp continuous_snd).norm.pow 2))

private theorem carleman_cont_g1 (t : ℝ) (u y0 : Vel) :
    Continuous (fun z => ‖u‖ * carlemanG1 (carlemanLp (τ t) u z + carlemanP0 u y0)) :=
  continuous_const.mul (carlemanG1_continuous.comp ((carlemanLp (τ t) u).continuous.add continuous_const))

/-- Off the region the integrand vanishes near `z`, so do its derivatives. -/
theorem carlemanPhiF_iteratedFDeriv_eq_zero {g : Gas} {t : ℝ} {n m : ℕ} (hnm : n ≤ m)
    {η : Vel × Vel → ℝ} {r₁ : ℝ} (hη : ∀ z, r₁ < ‖z‖ → η z = 0) (u y0 : Vel) (z : Vel × Vel)
    (hz : ¬ carlemanRegion t n r₁ u y0 z) (j : ℕ) :
    iteratedFDeriv ℝ j (carlemanPhiF g t n m η u y0) z = 0 := by
  suffices h : carlemanPhiF g t n m η u y0 =ᶠ[𝓝 z] fun _ => 0 by
    rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · ext; simp
    · rw [iteratedFDeriv_const_of_ne hj.ne']; rfl
  unfold carlemanRegion at hz
  simp only [not_and_or, not_le] at hz
  rcases hz with h | h | h
  · refine eventually_of_mem (isOpen_lt continuous_const continuous_norm |>.mem_nhds h)
      fun z' hz' => ?_
    simp [carlemanPhiF, hη z' hz']
  · refine eventually_of_mem ((isOpen_lt (continuous_const.mul (carleman_cont_E t u y0))
      continuous_const).mem_nhds h) fun z' hz' => ?_
    have hz'' : 3 * ‖carlemanEv (carlemanLp (τ t) u z' + carlemanP0 u y0)‖ ^ 2 < ‖‖u‖⁻¹ • y0‖ ^ 2 := hz'
    have h3 : carlemanG3 (carlemanLp (τ t) u z' + carlemanP0 u y0) = 0 := by
      unfold carlemanG3
      apply carlemanTheta_eq_zero
      have hσ : (carlemanLp (τ t) u z' + carlemanP0 u y0).2.1 = ‖u‖⁻¹ • y0 := by simp [carlemanLp_apply]
      rw [hσ]
      set a := ‖carlemanEv (carlemanLp (τ t) u z' + carlemanP0 u y0)‖ ^ 2
      set b := ‖‖u‖⁻¹ • y0‖ ^ 2
      have ha : 0 ≤ a := by positivity
      have hb : 0 < a + b := by nlinarith
      rw [div_le_iff₀ hb]
      nlinarith
    simp [carlemanPhiF, h3]
  · refine eventually_of_mem ((isOpen_lt (carleman_cont_g1 t u y0) continuous_const).mem_nhds h)
      fun z' hz' => ?_
    have hz'' : ‖u‖ * carlemanG1 (carlemanLp (τ t) u z' + carlemanP0 u y0) < (n : ℝ) + 1 := hz'
    set G := carlemanG1 (carlemanLp (τ t) u z' + carlemanP0 u y0)
    have hG0 : 0 ≤ ‖u‖ * G := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    have e1 : Real.smoothTransition (2 - ‖u‖ / ((m : ℝ) + 1) * G) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have : ‖u‖ / ((m : ℝ) + 1) * G ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
      linarith
    have e2 : Real.smoothTransition (2 - ‖u‖ / ((n : ℝ) + 1) * G) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have : ‖u‖ / ((n : ℝ) + 1) * G ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hn]; linarith
      linarith
    simp only [carlemanPhiF]
    rw [show carlemanG1 (carlemanLp (τ t) u z' + carlemanP0 u y0) = G from rfl, e1, e2]
    simp

/-- The bound function of the integrand. -/
def carlemanBnd (t : ℝ) (n : ℕ) (r₁ lam0 : ℝ) (z : Vel × Vel) (ω : Vel × carlemanE0) : ℝ :=
  open scoped Classical in
  if carlemanCond lam0 ω.1 ∧ carlemanRegion t n r₁ ω.1 (carlemanY0 ω) z then
    (‖ω.1‖ ^ 2)⁻¹ * Wstar t z.1 (ω.1 - (τ t)⁻¹ • z.1) *
      Wstar t (carlemanSlow t ω.1 (carlemanY0 ω) z).1 (carlemanSlow t ω.1 (carlemanY0 ω) z).2 *
      (2 * D (carlemanSlow t ω.1 (carlemanY0 ω) z).2 + 1) ^ 8
  else 0

/-- The bound function is nonnegative. -/
theorem carlemanBnd_nonneg (t : ℝ) (n : ℕ) (r₁ lam0 : ℝ) (z : Vel × Vel) (ω : Vel × carlemanE0) :
    0 ≤ carlemanBnd t n r₁ lam0 z ω := by
  unfold carlemanBnd
  split_ifs
  · have := Wstar_pos t z.1 (ω.1 - (τ t)⁻¹ • z.1)
    have := Wstar_pos t (carlemanSlow t ω.1 (carlemanY0 ω) z).1 (carlemanSlow t ω.1 (carlemanY0 ω) z).2
    have := one_le_D (carlemanSlow t ω.1 (carlemanY0 ω) z).2
    positivity
  · exact le_rfl

/-- On the region the scaled variables lie in the compact set `carlemanK`. -/
theorem carleman_region_K {S : ℝ} (hS : S < 1) {t : ℝ} (ht : t ∈ Icc 0 S) {n : ℕ} {r₁ lam0 : ℝ}
    (hr₁ : 0 ≤ r₁) (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 1 ≤ lam0) {u y0 : Vel}
    (hu : lam0 < ‖u‖) {z : Vel × Vel} (hz : carlemanRegion t n r₁ u y0 z) :
    carlemanLp (τ t) u z + carlemanP0 u y0 ∈ carlemanK ∧
      carlemanEv (carlemanLp (τ t) u z + carlemanP0 u y0) = ‖u‖⁻¹ • (u - ((τ t)⁻¹ • z.1 + z.2)) := by
  obtain ⟨hz1, hz2, -⟩ := hz
  have hτ0 : 1 - S ≤ τ t := by unfold τ; linarith [ht.2]
  have hS0 : 0 < 1 - S := by linarith
  have hτp : 0 < τ t := lt_of_lt_of_le hS0 hτ0
  have hu0 : 0 < ‖u‖ := by
    have : 0 ≤ 8 * (r₁ * ((1 - S)⁻¹ + 1)) := by positivity
    linarith
  have huu : u ≠ 0 := norm_pos_iff.mp hu0
  set c := (τ t)⁻¹ • z.1 + z.2 with hc
  have hcn : ‖c‖ ≤ r₁ * ((1 - S)⁻¹ + 1) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτp]
    have h1 : ‖z.1‖ ≤ r₁ := (norm_fst_le z).trans hz1
    have h2 : ‖z.2‖ ≤ r₁ := (norm_snd_le z).trans hz1
    have h3 : (τ t)⁻¹ ≤ (1 - S)⁻¹ := inv_anti₀ hS0 hτ0
    have : (τ t)⁻¹ * ‖z.1‖ ≤ (1 - S)⁻¹ * r₁ :=
      mul_le_mul h3 h1 (norm_nonneg _) (by positivity)
    nlinarith
  have hw : ‖‖u‖⁻¹ • c‖ ≤ 1 / 8 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hu0]
    linarith
  have hE : carlemanEv (carlemanLp (τ t) u z + carlemanP0 u y0) = ‖u‖⁻¹ • (u - c) := by
    rw [carlemanLp_apply]
    unfold carlemanEv
    simp only
    rw [carlemanClamp_eq hw, carlemanN, smul_sub]
  refine ⟨?_, hE⟩
  rw [carlemanLp_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp [carlemanN_norm huu]
  · rw [hE] at hz2
    have hEn : ‖‖u‖⁻¹ • (u - c)‖ ≤ 9 / 8 := by
      rw [smul_sub, show ‖u‖⁻¹ • u = carlemanN u from rfl]
      refine (norm_sub_le _ _).trans ?_
      rw [carlemanN_norm huu]; linarith
    have : ‖‖u‖⁻¹ • y0‖ ^ 2 ≤ 3 ^ 2 := by nlinarith [norm_nonneg (‖u‖⁻¹ • (u - c))]
    show ‖u‖⁻¹ • y0 ∈ Metric.closedBall (0 : Vel) 3
    rw [mem_closedBall_zero_iff]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp this
  · show ‖u‖⁻¹ • ((τ t)⁻¹ • z.1 + z.2) ∈ Metric.closedBall (0 : Vel) (1 / 8)
    rw [mem_closedBall_zero_iff]
    exact hw

/-- The pointwise bound of the phase derivatives of the integrand. -/
theorem carleman_phi_bound {S : ℝ} (hS : S < 1) {r₁ lam0 : ℝ} (hr₁ : 0 ≤ r₁)
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 1 ≤ lam0) {η : Vel × Vel → ℝ} (hη : ContDiff ℝ 8 η)
    {Cη : ℝ} (hCη : 0 ≤ Cη) (hηj : ∀ z, carlemanJet η z Cη 1) (hη0 : ∀ z, r₁ < ‖z‖ → η z = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : Gas) (t M : ℝ) (n m : ℕ), n ≤ m → t ∈ Icc 0 S →
      jetNorm g t ≤ ENNReal.ofReal M → 0 ≤ M →
      ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2) → ∀ (ω : Vel × carlemanE0) (z : Vel × Vel),
      ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun z => carlemanPhi g t n m η lam0 z ω) z‖ ≤
        A * M ^ 2 * carlemanBnd t n r₁ lam0 z ω := by
  have hS0 : 0 < 1 - S := by linarith
  obtain ⟨A, hA, hjet⟩ := carleman_phiF_jet hS0 hη hCη hηj
  refine ⟨A, hA, fun g t M n m hnm ht hM hM0 hc ω z j hj => ?_⟩
  have hτ0 : 1 - S ≤ τ t := by unfold τ; linarith [ht.2]
  have hτ1 : τ t ≤ 1 := by unfold τ; linarith [ht.1]
  unfold carlemanPhi
  by_cases hcond : carlemanCond lam0 ω.1
  · simp only [hcond, ite_true]
    by_cases hreg : carlemanRegion t n r₁ ω.1 (carlemanY0 ω) z
    · have hK := (carleman_region_K hS ht hr₁ hlam0 hcond.1 hreg).1
      have hu1 : 1 ≤ ‖ω.1‖ := by
        have : 0 ≤ 8 * (r₁ * ((1 - S)⁻¹ + 1)) := by positivity
        linarith [hcond.1]
      refine (hjet g t M n m ω.1 (carlemanY0 ω) z hτ0 hτ1 hM hM0 hc hu1 hK j hj).trans
        (le_of_eq ?_)
      unfold carlemanBnd
      rw [ite_eq_left (show carlemanCond lam0 ω.1 ∧ carlemanRegion t n r₁ ω.1 (carlemanY0 ω) z from ⟨hcond, hreg⟩)]
      ring
    · rw [carlemanPhiF_iteratedFDeriv_eq_zero hnm hη0 _ _ z hreg j, norm_zero]
      exact mul_nonneg (by positivity) (carlemanBnd_nonneg _ _ _ _ _ _)
  · simp only [hcond, ite_false]
    rw [show (fun _ : Vel × Vel => (0 : ℝ)) = fun _ => 0 from rfl]
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simp only [norm_iteratedFDeriv_zero, norm_zero]
      exact mul_nonneg (by positivity) (carlemanBnd_nonneg _ _ _ _ _ _)
    · rw [iteratedFDeriv_const_of_ne hjp.ne', Pi.zero_apply, norm_zero]
      exact mul_nonneg (by positivity) (carlemanBnd_nonneg _ _ _ _ _ _)

end BoltzmannBlowup.Torus
