module

public import BoltzmannBlowup.Torus.Regularity.Signed

/-!
# Weighted jets in the moving frame (§3.1–§3.3)

In the moving frame `y = x + τ v` the field `Z = ∇_v - τ∇_x` is the
velocity gradient at fixed `y`, and `∇_x = ∇_y`. The norm `N_k` of §3.2 (preceding `eq:dergain`)
weights `∂_x^α Z^λ h` by `D(V)^{|α|} W_*`. Here `jetNorm h t` is the
maximum over orders `j ≤ 8` of the operator norm of the `j`-th derivative
of the moving-frame function with the position directions rescaled by
`D(V)⁻¹`, divided by `W_*`. Up to constants depending only on the order it
is the paper's `N_8(h)(t)`.

* `jet_domination`: on `[0,2] × B_r` the ordinary Fréchet derivatives of
  order `≤ 8` in `(x,v)` are bounded by a constant times `jetNorm`.
* `volterra_factorial`: the Volterra inequality `δ_{n+1}(t) ≤ B ∫₀ᵗ δ_n`
  gives the factorial bound `δ_n(t) ≤ M (Bt)ⁿ / n!` (§3.3).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The linear change to the moving frame, `(x,v) ↦ (x + τ v, v)`. -/
def frameMap (t : ℝ) : (Vel × Vel) ≃L[ℝ] (Vel × Vel) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ Vel Vel + τ t • ContinuousLinearMap.snd ℝ Vel Vel).prod
      (ContinuousLinearMap.snd ℝ Vel Vel))
    ((ContinuousLinearMap.fst ℝ Vel Vel - τ t • ContinuousLinearMap.snd ℝ Vel Vel).prod
      (ContinuousLinearMap.snd ℝ Vel Vel))
    (fun z => by simp) (fun z => by simp)

/-- The frame map. -/
theorem frameMap_apply (t : ℝ) (z : Vel × Vel) : frameMap t z = (z.1 + τ t • z.2, z.2) := rfl

/-- A density at time `t` in the moving frame `y = x + τ v`. -/
def movingFrame (h : Gas) (t : ℝ) (w : Vel × Vel) : ℝ := h t (w.1 - τ t • w.2) w.2

/-- Returning from the moving frame. -/
theorem movingFrame_comp (h : Gas) (t : ℝ) :
    movingFrame h t ∘ frameMap t = fun z : Vel × Vel => h t z.1 z.2 := by
  funext z
  simp [movingFrame, frameMap_apply]

/-- Rescaling of the position directions by `c`. -/
def frameScale (c : ℝ) : (Vel × Vel) →L[ℝ] (Vel × Vel) :=
  (c • ContinuousLinearMap.fst ℝ Vel Vel).prod (ContinuousLinearMap.snd ℝ Vel Vel)

/-- The weighted jet norm of §3.2 at time `t`: position derivatives cost
`D(V)` each, `Z` derivatives cost nothing, relative to the weight `W_*`. -/
def jetNorm (h : Gas) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (j : Fin 9) (w : Vel × Vel), ENNReal.ofReal
    (‖(iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ / Wstar t (w.1 - τ t • w.2) w.2)

private theorem one_le_bracket_jet (v : Vel) : 1 ≤ bracket v := by
  unfold bracket
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v‖])

/-- The radial weight `P_*` is positive. -/
theorem Pstar_pos (v : Vel) : 0 < Pstar v :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (one_le_bracket_jet v)) _

/-- The radial weight `P_*` is at most one. -/
theorem Pstar_le_one (v : Vel) : Pstar v ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket_jet v) (by norm_num)

/-- The weight `W_*` is positive. -/
theorem Wstar_pos (t : ℝ) (x v : Vel) : 0 < Wstar t x v :=
  add_pos (H_pos t x v) (Pstar_pos v)

private theorem frameScale_comp {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    (frameScale c⁻¹).comp ((frameScale c).comp (frameMap t : (Vel × Vel) →L[ℝ] (Vel × Vel))) =
      (frameMap t : (Vel × Vel) →L[ℝ] (Vel × Vel)) := by
  refine ContinuousLinearMap.ext fun z => ?_
  simp only [ContinuousLinearMap.comp_apply, frameScale, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem frameScale_norm_le {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : |τ t| ≤ 1) :
    ‖(frameScale c).comp (frameMap t : (Vel × Vel) →L[ℝ] (Vel × Vel))‖ ≤ 2 * c + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, frameMap_apply,
    frameScale, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.norm_def]
  set m := max ‖z.1‖ ‖z.2‖
  have h1 : ‖z.1‖ ≤ m := le_max_left _ _
  have h2 : ‖z.2‖ ≤ m := le_max_right _ _
  have hz : 0 ≤ m := (norm_nonneg _).trans h1
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    have : ‖z.1 + τ t • z.2‖ ≤ 2 * m := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg (τ t), norm_nonneg z.2]
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  · nlinarith

/-- Domination of the Fréchet derivatives in `(x,v)` by the weighted jet norm
on `[0,2] × B_r`. -/
theorem jet_domination (r : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (h : Gas) (t : ℝ), t ∈ Icc (0 : ℝ) 2 →
    jetNorm h t ≠ ⊤ → ∀ j ≤ 8, ∀ z : Vel × Vel, ‖z‖ ≤ r →
      ‖iteratedFDeriv ℝ j (fun z : Vel × Vel => h t z.1 z.2) z‖ ≤ c * (jetNorm h t).toReal := by
  obtain ⟨CB, hCB⟩ := (isCompact_closedBall (0 : Vel) r).exists_bound_of_continuousOn
    B_continuous.continuousOn
  obtain ⟨CD, hCD⟩ := (isCompact_closedBall (0 : Vel) r).exists_bound_of_continuousOn
    D_continuous.continuousOn
  obtain ⟨CH, hCH0, hCH⟩ := H_le
  refine ⟨(CH * max CB 0 + 1) * (2 * max CD 1 + 1) ^ 8, by positivity, ?_⟩
  intro h t ht hfin j hj z hz
  have hv : z.2 ∈ Metric.closedBall (0 : Vel) r :=
    mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans hz)
  have hD1 : 1 ≤ D z.2 := one_le_D _
  have hDv : D z.2 ≤ max CD 1 := by
    have := hCD _ hv
    rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  have hW : Wstar t z.1 z.2 ≤ CH * max CB 0 + 1 := by
    have hB := hCB _ hv
    rw [Real.norm_eq_abs] at hB
    have h1 : H t z.1 z.2 ≤ CH * max CB 0 :=
      (hCH t z.1 z.2).trans (mul_le_mul_of_nonneg_left
        (((le_abs_self _).trans hB).trans (le_max_left _ _)) hCH0.le)
    exact add_le_add h1 (Pstar_le_one _)
  have hτ : |τ t| ≤ 1 := by
    rw [abs_le]; unfold τ; constructor <;> linarith [ht.1, ht.2]
  have hJ := ENNReal.toReal_nonneg (a := jetNorm h t)
  -- the representation through the moving frame
  set w := frameMap t z with hw
  have hw2 : w.2 = z.2 := rfl
  have hw1 : w.1 - τ t • w.2 = z.1 := by simp [hw, frameMap_apply]
  have hrep : iteratedFDeriv ℝ j (fun z : Vel × Vel => h t z.1 z.2) z =
      (iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
        (fun _ => (frameMap t : (Vel × Vel) →L[ℝ] (Vel × Vel))) := by
    rw [← movingFrame_comp]
    have := (frameMap t).iteratedFDerivWithin_comp_right (movingFrame h t) uniqueDiffOn_univ
      (mem_univ (frameMap t z)) j
    simpa [iteratedFDerivWithin_univ] using this
  set A := iteratedFDeriv ℝ j (movingFrame h t) w
  set S := frameScale (D z.2)⁻¹
  set T := (frameScale (D z.2)).comp (frameMap t : (Vel × Vel) →L[ℝ] (Vel × Vel))
  have hsplit : A.compContinuousLinearMap
      (fun _ => (frameMap t : (Vel × Vel) →L[ℝ] (Vel × Vel))) =
      (A.compContinuousLinearMap (fun _ => S)).compContinuousLinearMap (fun _ => T) := by
    rw [← frameScale_comp (show D z.2 ≠ 0 by positivity) t]
    ext m; simp [S, T]
  have hAS : ‖A.compContinuousLinearMap (fun _ => S)‖ ≤
      (jetNorm h t).toReal * Wstar t z.1 z.2 := by
    have hle : ENNReal.ofReal (‖A.compContinuousLinearMap (fun _ => S)‖ /
        Wstar t (w.1 - τ t • w.2) w.2) ≤ jetNorm h t :=
      le_iSup₂_of_le (f := fun (j : Fin 9) (w : Vel × Vel) => ENNReal.ofReal
        (‖(iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
          (fun _ => frameScale (D w.2)⁻¹)‖ / Wstar t (w.1 - τ t • w.2) w.2))
        (⟨j, by omega⟩ : Fin 9) w le_rfl
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
    rw [hw1, hw2, div_le_iff₀ (Wstar_pos _ _ _)] at h2
    exact h2
  have hT : ‖T‖ ≤ 2 * max CD 1 + 1 :=
    (frameScale_norm_le (by positivity) hτ).trans (by linarith)
  have hT1 : 1 ≤ 2 * max CD 1 + 1 := by
    have := le_max_right CD 1; linarith
  have hpow : ‖T‖ ^ j ≤ (2 * max CD 1 + 1) ^ 8 :=
    (pow_le_pow_left₀ (norm_nonneg _) hT j).trans (pow_le_pow_right₀ hT1 hj)
  rw [hrep, hsplit]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hWs := (Wstar_pos t z.1 z.2).le
  calc ‖A.compContinuousLinearMap (fun _ => S)‖ * ‖T‖ ^ j
      ≤ ((jetNorm h t).toReal * Wstar t z.1 z.2) * (2 * max CD 1 + 1) ^ 8 :=
        mul_le_mul hAS hpow (by positivity) (by positivity)
    _ ≤ ((jetNorm h t).toReal * (CH * max CB 0 + 1)) * (2 * max CD 1 + 1) ^ 8 := by gcongr
    _ = _ := by ring

/-- The Volterra iteration of §3.3: `δ_{n+1}(t) ≤ B ∫₀ᵗ δ_n` with `δ_0 ≤ M`
gives `δ_n(t) ≤ M (Bt)ⁿ / n!` on `[0,S]`. No measurability is needed. -/
theorem volterra_factorial {δ : ℕ → ℝ → ℝ≥0∞} {S B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (h0 : ∀ t ∈ Icc 0 S, δ 0 t ≤ ENNReal.ofReal M)
    (hs : ∀ n, ∀ t ∈ Icc 0 S, δ (n + 1) t ≤ ENNReal.ofReal B * ∫⁻ u in Icc 0 t, δ n u) :
    ∀ n, ∀ t ∈ Icc 0 S, δ n t ≤ ENNReal.ofReal (M * (B * t) ^ n / n.factorial) := by
  intro n
  induction n with
  | zero => intro t ht; simpa using h0 t ht
  | succ n ih =>
    intro t ht
    refine (hs n t ht).trans ?_
    have hmono : ∫⁻ u in Icc 0 t, δ n u ≤
        ∫⁻ u in Icc 0 t, ENNReal.ofReal (M * (B * u) ^ n / n.factorial) := by
      refine setLIntegral_mono' measurableSet_Icc fun u hu => ih u ⟨hu.1, hu.2.trans ht.2⟩
    have hint : ∫⁻ u in Icc 0 t, ENNReal.ofReal (M * (B * u) ^ n / n.factorial) =
        ENNReal.ofReal (M * B ^ n * (t ^ (n + 1) / (n + 1)) / n.factorial) := by
      have hc : Continuous (fun u : ℝ => M * (B * u) ^ n / n.factorial) := by fun_prop
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hc.integrableOn_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => by
          have := hu.1; positivity)]
      congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      simp only [mul_pow, div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      ring
    rw [hint] at hmono
    refine (mul_le_mul' le_rfl hmono).trans ?_
    rw [← ENNReal.ofReal_mul hB]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

end BoltzmannBlowup.Torus
