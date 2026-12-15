module

public import BoltzmannBlowup.Torus.Regularity.CarlemanDyadic

/-!
# The truncated gain difference in Carleman's frame (§3.2, `eq:carl`)

`carlemanTrunc` is the smoothly truncated gain `gainRegTrunc` of
`Regularity.DistantGain` (same formula). For `n` large and `‖z‖ ≤ r₁`,
`carlemanTrunc g m t z - carlemanTrunc g n t z = ∫ carlemanPhi g t n m η λ₀ z` whenever
`η z = 1` (`carleman_trunc_rep`): the cutoff difference is split by the smooth
partition `Θ` between the two outgoing velocities, the two halves are equal
by the symmetry `σ ↦ -σ`, and the faster half is written in Carleman's frame
(`carleman_integral_rep`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The smooth truncation `χ(|q|/(n+1))` (as `gainRegCut`). -/
def carlemanCut (n : ℕ) (q : Vel) : ℝ := Real.smoothTransition (2 - ‖q‖ / ((n : ℝ) + 1))

/-- The truncated gain (as `gainRegTrunc`). -/
def carlemanTrunc (g : Gas) (n : ℕ) (t : ℝ) (z : Vel × Vel) : ℝ :=
  ∫ p, carlemanCut n (p.1 - z.2) * gainTerm κ (g t z.1) (g t z.1) z.2 p ∂collisionMeasure

/-- The truncated product of two values. -/
def carlemanFk (f : Vel → ℝ) (k : ℕ) (a b : Vel) : ℝ :=
  Real.smoothTransition (2 - ‖a - b‖ / ((k : ℝ) + 1)) * f a * f b

/-- The faster half of the truncated difference. -/
def carlemanG (f : Vel → ℝ) (v : Vel) (n m : ℕ) (a b : Vel) : ℝ :=
  (Real.smoothTransition (2 - ‖a - b‖ / ((m : ℝ) + 1)) -
    Real.smoothTransition (2 - ‖a - b‖ / ((n : ℝ) + 1))) * f a * f b *
    carlemanTheta ((‖a - v‖ ^ 2 - ‖b - v‖ ^ 2) / (‖a - v‖ ^ 2 + ‖b - v‖ ^ 2))

/-- `|v′ - w′| = |w - v|`. -/
private theorem carleman_post_sub (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    ‖postV v w σ - postW v w σ‖ = ‖w - v‖ := by
  have : postV v w σ - postW v w σ = ‖v - w‖ • σ := by unfold postV postW; module
  rw [this, norm_smul, hσ, mul_one, norm_norm, norm_sub_rev]

/-- `|v′ - v| ≤ |w - v|`. -/
theorem carleman_postV_near (v w σ : Vel) (hσ : ‖σ‖ = 1) : ‖postV v w σ - v‖ ≤ ‖w - v‖ := by
  have : postV v w σ - v = (1 / 2 : ℝ) • ((w - v) + ‖v - w‖ • σ) := by unfold postV; module
  rw [this, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
  rw [norm_smul, hσ, mul_one, norm_norm, norm_sub_rev v w, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- `|w′ - v| ≤ |w - v|`. -/
theorem carleman_postW_near (v w σ : Vel) (hσ : ‖σ‖ = 1) : ‖postW v w σ - v‖ ≤ ‖w - v‖ := by
  have : postW v w σ - v = (1 / 2 : ℝ) • ((w - v) - ‖v - w‖ • σ) := by unfold postW; module
  rw [this, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans ?_
  rw [norm_smul, hσ, mul_one, norm_norm, norm_sub_rev v w, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- Continuity of the post-collisional velocities. -/
theorem carleman_post_continuous (v : Vel) :
    Continuous (fun p : CollisionSpace => (postV v p.1 p.2.val, postW v p.1 p.2.val)) := by
  unfold postV postW; fun_prop

/-- The truncated gain through `carlemanFk`. -/
private theorem carlemanTrunc_eq (g : Gas) (k : ℕ) (t : ℝ) (z : Vel × Vel) :
    carlemanTrunc g k t z = ∫ p, carlemanFk (fun u => g t z.1 u) k (postV z.2 p.1 p.2.val)
      (postW z.2 p.1 p.2.val) ∂collisionMeasure := by
  unfold carlemanTrunc
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [carlemanCut, carlemanFk, gainTerm_kappa]
  rw [carleman_post_sub _ _ _ (by simp)]
  ring

/-- The truncated products are integrable. -/
private theorem carlemanFk_integrable {f : Vel → ℝ} (hf : Continuous f) (k : ℕ) (v : Vel) :
    Integrable (fun p : CollisionSpace => carlemanFk f k (postV v p.1 p.2.val) (postW v p.1 p.2.val))
      collisionMeasure := by
  set R := ‖v‖ + 2 * ((k : ℝ) + 1)
  obtain ⟨Cf, hCf⟩ := (isCompact_closedBall (0 : Vel) R).exists_bound_of_continuousOn
    hf.continuousOn
  set s : Set CollisionSpace := Metric.closedBall v (2 * ((k : ℝ) + 1)) ×ˢ univ
  have hs : MeasurableSet s := measurableSet_closedBall.prod MeasurableSet.univ
  have hμ : collisionMeasure s ≠ ⊤ := by
    change ((volume : Measure Vel).prod scattering) s ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _)
  have hcont : Continuous (fun p : CollisionSpace =>
      carlemanFk f k (postV v p.1 p.2.val) (postW v p.1 p.2.val)) := by
    unfold carlemanFk
    have h := carleman_post_continuous v
    exact ((Real.smoothTransition.continuous.comp (continuous_const.sub
      (((h.fst.sub h.snd).norm).div_const _))).mul (hf.comp h.fst)).mul (hf.comp h.snd)
  refine Integrable.mono' ((integrableOn_const (C := Cf * Cf) hμ).integrable_indicator hs)
    hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have hσ : ‖(p.2 : Vel)‖ = 1 := by simp
  by_cases hp : p ∈ s
  · rw [indicator_of_mem hp]
    have hq : ‖p.1 - v‖ ≤ 2 * ((k : ℝ) + 1) := by
      have := hp.1; rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have hb : ∀ a : Vel, ‖a - v‖ ≤ ‖p.1 - v‖ → ‖f a‖ ≤ Cf := fun a ha => hCf a (by
      rw [mem_closedBall_zero_iff]
      have := norm_le_insert' a v
      have h2 : ‖a‖ ≤ ‖v‖ + ‖a - v‖ := by
        calc ‖a‖ = ‖v + (a - v)‖ := by rw [add_sub_cancel]
          _ ≤ ‖v‖ + ‖a - v‖ := norm_add_le _ _
      linarith)
    have h1 := hb _ (carleman_postV_near v p.1 p.2 hσ)
    have h2 := hb _ (carleman_postW_near v p.1 p.2 hσ)
    unfold carlemanFk
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have hC0 : 0 ≤ Cf := (norm_nonneg _).trans h1
    calc _ ≤ 1 * ‖f (postV v p.1 p.2.val)‖ * ‖f (postW v p.1 p.2.val)‖ := by
          gcongr; exact Real.smoothTransition.le_one _
      _ ≤ 1 * Cf * Cf := by gcongr
      _ = Cf * Cf := by ring
  · rw [indicator_of_notMem hp, norm_le_zero_iff]
    have hq : 2 * ((k : ℝ) + 1) < ‖p.1 - v‖ := by
      by_contra h
      exact hp ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; linarith, mem_univ _⟩
    unfold carlemanFk
    rw [carleman_post_sub _ _ _ hσ, Real.smoothTransition.zero_of_nonpos]
    · ring
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have : 2 ≤ ‖p.1 - v‖ / ((k : ℝ) + 1) := by rw [le_div_iff₀ hk]; linarith
      linarith

/-- The symmetry `σ ↦ -σ` exchanges the outgoing velocities. -/
private theorem carleman_swap (v : Vel) (F : Vel → Vel → ℝ) :
    ∫ p, F (postW v p.1 p.2.val) (postV v p.1 p.2.val) ∂collisionMeasure =
      ∫ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure := by
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  refine (hp.integral_comp (MeasurableEmbedding.id.prodMap measurableEmbedding_neg)
    (fun p : CollisionSpace => F (postW v p.1 p.2.val) (postV v p.1 p.2.val))).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change F (postW v p.1 (-p.2).val) (postV v p.1 (-p.2).val) = _
  simp only [coe_neg_sphere, postV, postW, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Measurability of the truncated gain integrand. -/
private theorem carlemanG_measurable {f : Vel → ℝ} (hf : Continuous f) (v : Vel) (n m : ℕ) :
    Measurable (Function.uncurry (carlemanG f v n m)) := by
  have hst := Real.smoothTransition.continuous
  have hΘ : Continuous carlemanTheta := carlemanTheta_contDiff.continuous
  have h1 : Continuous (fun p : Vel × Vel =>
      (Real.smoothTransition (2 - ‖p.1 - p.2‖ / ((m : ℝ) + 1)) -
        Real.smoothTransition (2 - ‖p.1 - p.2‖ / ((n : ℝ) + 1))) * f p.1 * f p.2) := by
    exact (((hst.comp (by fun_prop)).sub (hst.comp (by fun_prop))).mul
      (hf.comp continuous_fst)).mul (hf.comp continuous_snd)
  have h2 : Measurable (fun p : Vel × Vel =>
      (‖p.1 - v‖ ^ 2 - ‖p.2 - v‖ ^ 2) / (‖p.1 - v‖ ^ 2 + ‖p.2 - v‖ ^ 2)) := by fun_prop
  exact h1.measurable.mul (hΘ.measurable.comp h2)

/-- The partition of the truncated difference. -/
private theorem carlemanFk_sub (f : Vel → ℝ) (v : Vel) (n m : ℕ) (a b : Vel) :
    carlemanFk f m a b - carlemanFk f n a b = carlemanG f v n m a b + carlemanG f v n m b a := by
  unfold carlemanFk carlemanG
  have hr : (‖b - v‖ ^ 2 - ‖a - v‖ ^ 2) / (‖b - v‖ ^ 2 + ‖a - v‖ ^ 2) =
      -((‖a - v‖ ^ 2 - ‖b - v‖ ^ 2) / (‖a - v‖ ^ 2 + ‖b - v‖ ^ 2)) := by
    rw [← neg_div, neg_sub, add_comm]
  have hab : ‖b - a‖ = ‖a - b‖ := norm_sub_rev _ _
  rw [hr, hab]
  have := carlemanTheta_add_neg ((‖a - v‖ ^ 2 - ‖b - v‖ ^ 2) / (‖a - v‖ ^ 2 + ‖b - v‖ ^ 2))
  linear_combination (-1 : ℝ) * (Real.smoothTransition (2 - ‖a - b‖ / ((m : ℝ) + 1)) -
    Real.smoothTransition (2 - ‖a - b‖ / ((n : ℝ) + 1))) * f a * f b * this

/-- Orthogonality in Carleman's frame: `|(ũ - c) - Y| = √(ρ² + |s|²)`. -/
private theorem carleman_frame_dist {c u : Vel} (h : u ∈ carlemanGood c) (s : carlemanE0) :
    ‖(u - c) - carlemanY c u s‖ = Real.sqrt (‖u - c‖ ^ 2 + ‖(s : Vel)‖ ^ 2) := by
  have hs : ⟪carlemanE3, (s : Vel)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp s.2
  have hi := carlemanY_inner h hs
  have e := norm_sub_sq_real (u - c) (carlemanY c u s)
  rw [hi, carlemanY_norm h] at e
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _), ← sq, e]
  ring

/-- Data of the scaled frame for `‖z‖ ≤ r₁` and `|ũ| > λ₀`. -/
private theorem carleman_frame_data {S : ℝ} (hS : S < 1) {t : ℝ} (ht : t ∈ Icc 0 S) {r₁ lam0 : ℝ}
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) {z : Vel × Vel} (hz : ‖z‖ ≤ r₁)
    {u : Vel} (hu : lam0 < ‖u‖) (y0 : Vel) :
    carlemanEv (carlemanLp (τ t) u z + carlemanP0 u y0) = ‖u‖⁻¹ • (u - ((τ t)⁻¹ • z.1 + z.2)) ∧
      u ≠ (τ t)⁻¹ • z.1 + z.2 ∧
      0 < ⟪carlemanN u, carlemanN (u - ((τ t)⁻¹ • z.1 + z.2))⟫ := by
  have hr₁ : 0 ≤ r₁ := (norm_nonneg _).trans hz
  set ρ₀ := r₁ * ((1 - S)⁻¹ + 1)
  have hρ₀0 : 0 ≤ ρ₀ := by
    have : 0 < 1 - S := by linarith
    positivity
  have hl0 : 0 < ‖u‖ := by linarith
  have huu : u ≠ 0 := norm_pos_iff.mp hl0
  set c := (τ t)⁻¹ • z.1 + z.2
  have hcs : ‖c‖ ≤ ρ₀ := (carleman_shift_norm hS ht hz).2
  have hw : ‖‖u‖⁻¹ • c‖ ≤ 1 / 8 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hl0]
    linarith
  have hE : carlemanEv (carlemanLp (τ t) u z + carlemanP0 u y0) = ‖u‖⁻¹ • (u - c) := by
    rw [carlemanLp_apply]
    unfold carlemanEv
    simp only
    rw [carlemanClamp_eq hw, carlemanN, smul_sub]
  have hcu : u ≠ c := by intro h; rw [← h] at hcs; linarith
  refine ⟨hE, hcu, ?_⟩
  have := carlemanO_inner_pos (carleman_map_O huu (τ t) y0 z)
  rwa [hE, carlemanN_smul_pos (inv_pos.mpr hl0), show (carlemanLp (τ t) u z + carlemanP0 u y0).1 =
    carlemanN u by simp [carlemanLp_apply]] at this

/-- The integrand `carlemanPhi` is Carleman's integrand of the faster half. -/
private theorem carleman_phi_eq {S : ℝ} (hS : S < 1) {r₁ lam0 : ℝ}
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) {g : Gas} {t : ℝ} (ht : t ∈ Icc 0 S)
    {n m : ℕ} (hnm : n ≤ m) (hN : 2 * (lam0 + r₁ * ((1 - S)⁻¹ + 1)) < (n : ℝ) + 1)
    {η : Vel × Vel → ℝ} {z : Vel × Vel} (hz : ‖z‖ ≤ r₁) (hηz : η z = 1) (ω : Vel × carlemanE0) :
    carlemanPhi g t n m η lam0 z ω = 2 * (open scoped Classical in
      if ω.1 ∈ carlemanGood ((τ t)⁻¹ • z.1 + z.2) then
        carlemanJ ‖ω.1 - ((τ t)⁻¹ • z.1 + z.2)‖ ‖(ω.2 : Vel)‖ *
          carlemanG (fun u => g t z.1 u) z.2 n m (z.2 + (ω.1 - ((τ t)⁻¹ • z.1 + z.2)))
            (z.2 + carlemanY ((τ t)⁻¹ • z.1 + z.2) ω.1 ω.2) else 0) := by
  classical
  have hr₁ : 0 ≤ r₁ := (norm_nonneg _).trans hz
  set ρ₀ := r₁ * ((1 - S)⁻¹ + 1) with hρ₀
  have hρ₀0 : 0 ≤ ρ₀ := by
    have : 0 < 1 - S := by linarith
    positivity
  set c := (τ t)⁻¹ • z.1 + z.2 with hc
  have hcs : ‖c‖ ≤ ρ₀ := (carleman_shift_norm hS ht hz).2
  set u := ω.1 with hu
  set σn := ‖(ω.2 : Vel)‖ with hσn
  have hm1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdist : ∀ (hg : u ∈ carlemanGood c),
      ‖(z.2 + (u - c)) - (z.2 + carlemanY c u ω.2)‖ = Real.sqrt (‖u - c‖ ^ 2 + σn ^ 2) := by
    intro hg; rw [add_sub_add_left_eq_sub]; exact carleman_frame_dist hg ω.2
  have hYn : ∀ (hg : u ∈ carlemanGood c), ‖carlemanY c u ω.2‖ = σn := fun hg => carlemanY_norm hg _
  unfold carlemanPhi
  by_cases hcond : carlemanCond lam0 u
  · rw [ite_eq_left hcond]
    have hl0 : 0 < ‖u‖ := by linarith [hcond.1]
    have huu : u ≠ 0 := norm_pos_iff.mp hl0
    obtain ⟨hE, hcu, hinner⟩ := carleman_frame_data hS ht hlam0 hz hcond.1 (carlemanY0 ω)
    have hgood : u ∈ carlemanGood c := ⟨⟨⟨huu, hcu⟩, hcond.2⟩, show -1 < _ by linarith⟩
    rw [ite_eq_left hgood]
    set p := carlemanLp (τ t) u z + carlemanP0 u (carlemanY0 ω) with hp
    have hp1 : p.1 = carlemanN u := by simp [hp, carlemanLp_apply]
    have hσ : p.2.1 = ‖u‖⁻¹ • carlemanY0 ω := by simp [hp, carlemanLp_apply]
    have hgd := carlemanGood_data hgood
    have hy0 : ‖carlemanY0 ω‖ = σn := carlemanRot_norm carlemanE3_norm hgd.2.2.1 hgd.2.2.2.2.1 _
    have hNE : carlemanN (carlemanEv p) = carlemanN (u - c) := by
      rw [hE, carlemanN_smul_pos (inv_pos.mpr hl0)]
    set ρ := ‖u - c‖ with hρ
    have hρ0 : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hcu)
    set Q := Real.sqrt (ρ ^ 2 + σn ^ 2) with hQ
    have hQ0 : 0 < Q := Real.sqrt_pos.mpr (by positivity)
    have hEn : ‖carlemanEv p‖ = ‖u‖⁻¹ * ρ := by
      rw [hE, norm_smul, norm_inv, norm_norm]
    have hσn' : ‖p.2.1‖ = ‖u‖⁻¹ * σn := by rw [hσ, norm_smul, norm_inv, norm_norm, hy0]
    have hg1 : carlemanG1 p = ‖u‖⁻¹ * Q := by
      unfold carlemanG1
      rw [hEn, hσn', hQ, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have hg2 : carlemanG2 p = (‖u‖⁻¹ * ρ * (‖u‖⁻¹ * Q))⁻¹ := by
      unfold carlemanG2; rw [hEn, hg1]
    have hg3 : carlemanG3 p = carlemanTheta ((ρ ^ 2 - σn ^ 2) / (ρ ^ 2 + σn ^ 2)) := by
      unfold carlemanG3
      rw [hEn, hσn', mul_pow, mul_pow, ← mul_sub, ← mul_add, mul_div_mul_left _ _
        (by positivity)]
    have hslow : z.2 + ‖u‖ • carlemanG4 p = z.2 + carlemanY c u ω.2 := by
      unfold carlemanG4
      rw [hNE, hp1, hσ, carlemanRot_smul, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
      rfl
    have hfast : u - (τ t)⁻¹ • z.1 = z.2 + (u - c) := by rw [hc]; abel
    have hk : ∀ k : ℕ, ‖u‖ / ((k : ℝ) + 1) * (‖u‖⁻¹ * Q) = Q / ((k : ℝ) + 1) := by
      intro k; field_simp
    simp only [carlemanPhiF, carlemanG, carlemanJ]
    rw [← hp, hg1, hg2, hg3, hslow, hfast, hηz, hk m, hk n, hdist hgood, ← hQ,
      add_sub_cancel_left, add_sub_cancel_left, hYn hgood]
    have e1 : ‖ω.1‖ = ‖u‖ := rfl
    have e2 : ‖u - c‖ = ρ := rfl
    rw [e1, e2]
    field_simp
  · rw [ite_eq_right hcond]
    by_cases hgood : u ∈ carlemanGood c
    swap
    · rw [ite_eq_right hgood]; ring
    rw [ite_eq_left hgood]
    have hle : ‖u‖ ≤ lam0 := by
      by_contra h
      exact hcond ⟨lt_of_not_ge h, hgood.1.2⟩
    have hG : carlemanG (fun u => g t z.1 u) z.2 n m (z.2 + (u - c)) (z.2 + carlemanY c u ω.2) = 0 := by
      unfold carlemanG
      rw [hdist hgood, add_sub_cancel_left, add_sub_cancel_left, hYn hgood]
      set ρ := ‖u - c‖
      by_cases hsr : 3 * ρ ^ 2 ≤ σn ^ 2
      · rw [carlemanTheta_eq_zero, mul_zero]
        have hρ0 : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr (carlemanGood_data hgood).2.1)
        rw [div_le_iff₀ (by positivity)]; nlinarith
      · push Not at hsr
        have hρc : ρ ≤ ‖u‖ + ‖c‖ := norm_sub_le _ _
        have hQ : Real.sqrt (ρ ^ 2 + σn ^ 2) < (n : ℝ) + 1 := by
          rw [Real.sqrt_lt' hn1]
          have : ρ < (n : ℝ) + 1 / 2 * ((n : ℝ) + 1) - (n : ℝ) + (n : ℝ) / 2 + 1 / 2 := by
            nlinarith
          nlinarith [norm_nonneg (u - c)]
        have hst : ∀ k : ℕ, n ≤ k →
            Real.smoothTransition (2 - Real.sqrt (ρ ^ 2 + σn ^ 2) / ((k : ℝ) + 1)) = 1 := by
          intro k hk
          refine Real.smoothTransition.one_of_one_le ?_
          have hk1 : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
          have : Real.sqrt (ρ ^ 2 + σn ^ 2) / ((k : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        rw [hst m hnm, hst n le_rfl]
        ring
    rw [hG, mul_zero, mul_zero]

/-- Symmetry of the truncated product. -/
private theorem carlemanFk_symm (f : Vel → ℝ) (k : ℕ) (a b : Vel) : carlemanFk f k b a = carlemanFk f k a b := by
  unfold carlemanFk; rw [norm_sub_rev]; ring

/-- The gain-difference integrand is bounded by the difference of truncated products. -/
private theorem carlemanG_abs_le (f : Vel → ℝ) (v : Vel) (n m : ℕ) (a b : Vel) :
    |carlemanG f v n m a b| ≤ |carlemanFk f m a b - carlemanFk f n a b| := by
  unfold carlemanG carlemanFk
  set Θ := carlemanTheta ((‖a - v‖ ^ 2 - ‖b - v‖ ^ 2) / (‖a - v‖ ^ 2 + ‖b - v‖ ^ 2))
  have h0 : 0 ≤ Θ := carlemanTheta_nonneg _
  have h1 : Θ ≤ 1 := carlemanTheta_le_one _
  rw [abs_mul, abs_of_nonneg h0]
  have : Real.smoothTransition (2 - ‖a - b‖ / ((m : ℝ) + 1)) * f a * f b -
      Real.smoothTransition (2 - ‖a - b‖ / ((n : ℝ) + 1)) * f a * f b =
      (Real.smoothTransition (2 - ‖a - b‖ / ((m : ℝ) + 1)) -
        Real.smoothTransition (2 - ‖a - b‖ / ((n : ℝ) + 1))) * f a * f b := by ring
  rw [this]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- The faster half of the truncated difference is integrable. -/
private theorem carlemanG_post_integrable {f : Vel → ℝ} (hf : Continuous f) (v : Vel) (n m : ℕ) :
    Integrable (fun p : CollisionSpace =>
      carlemanG f v n m (postV v p.1 p.2.val) (postW v p.1 p.2.val)) collisionMeasure :=
  ((carlemanFk_integrable hf m v).sub (carlemanFk_integrable hf n v)).norm.mono'
    ((carlemanG_measurable hf v n m).comp (carleman_post_continuous v).measurable).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, Pi.sub_apply, Real.norm_eq_abs]; exact carlemanG_abs_le _ _ _ _ _ _)

/-- The integrand `carlemanPhi` is integrable. -/
theorem carlemanPhi_integrable {S : ℝ} (hS : S < 1) {r₁ lam0 : ℝ}
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) {g : Gas} {t : ℝ} (ht : t ∈ Icc 0 S)
    {z : Vel × Vel} (hf : Continuous (fun u => g t z.1 u))
    {n m : ℕ} (hnm : n ≤ m) (hN : 2 * (lam0 + r₁ * ((1 - S)⁻¹ + 1)) < (n : ℝ) + 1)
    {η : Vel × Vel → ℝ} (hz : ‖z‖ ≤ r₁) (hηz : η z = 1) :
    Integrable (fun ω => carlemanPhi g t n m η lam0 z ω) := by
  have h := (carleman_integrable_rep z.2 ((τ t)⁻¹ • z.1 + z.2) (carlemanG_measurable hf z.2 n m)
    (carlemanG_post_integrable hf z.2 n m)).const_mul 2
  exact h.congr (ae_of_all _ fun ω => (carleman_phi_eq hS hlam0 ht hnm hN hz hηz ω).symm)

/-- The truncated gain difference as an integral of `carlemanPhi`. -/
theorem carleman_trunc_rep {S : ℝ} (hS : S < 1) {r₁ lam0 : ℝ}
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) {g : Gas} {t : ℝ} (ht : t ∈ Icc 0 S)
    {z : Vel × Vel} (hf : Continuous (fun u => g t z.1 u))
    {n m : ℕ} (hnm : n ≤ m) (hN : 2 * (lam0 + r₁ * ((1 - S)⁻¹ + 1)) < (n : ℝ) + 1)
    {η : Vel × Vel → ℝ} (hz : ‖z‖ ≤ r₁) (hηz : η z = 1) :
    carlemanTrunc g m t z - carlemanTrunc g n t z = ∫ ω, carlemanPhi g t n m η lam0 z ω := by
  set f := fun u => g t z.1 u with hfdef
  set v := z.2
  set c := (τ t)⁻¹ • z.1 + z.2
  have hIm := carlemanFk_integrable hf m v
  have hIn := carlemanFk_integrable hf n v
  rw [carlemanTrunc_eq, carlemanTrunc_eq, ← integral_sub hIm hIn]
  have hpm : Measurable (fun p : CollisionSpace => (postV v p.1 p.2.val, postW v p.1 p.2.val)) :=
    (carleman_post_continuous v).measurable
  have hpm' : Measurable (fun p : CollisionSpace => (postW v p.1 p.2.val, postV v p.1 p.2.val)) :=
    (continuous_swap.comp (carleman_post_continuous v)).measurable
  have hGm := carlemanG_measurable hf v n m
  have hGi : Integrable (fun p : CollisionSpace =>
      carlemanG f v n m (postV v p.1 p.2.val) (postW v p.1 p.2.val)) collisionMeasure :=
    (hIm.sub hIn).norm.mono' (hGm.comp hpm).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, Pi.sub_apply, Real.norm_eq_abs]; exact carlemanG_abs_le _ _ _ _ _ _)
  have hGi' : Integrable (fun p : CollisionSpace =>
      carlemanG f v n m (postW v p.1 p.2.val) (postV v p.1 p.2.val)) collisionMeasure :=
    (hIm.sub hIn).norm.mono' (hGm.comp hpm').aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, Pi.sub_apply, Real.norm_eq_abs, ← carlemanFk_symm f m, ← carlemanFk_symm f n]
      exact carlemanG_abs_le _ _ _ _ _ _)
  rw [integral_congr_ae (ae_of_all _ fun p => carlemanFk_sub f v n m _ _),
    integral_add hGi hGi', carleman_swap v (carlemanG f v n m),
    carleman_integral_rep v c hGm hGi, ← two_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact (carleman_phi_eq hS hlam0 ht hnm hN hz hηz ω).symm

end BoltzmannBlowup.Torus
