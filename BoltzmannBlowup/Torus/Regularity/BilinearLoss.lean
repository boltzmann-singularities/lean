module

public import BoltzmannBlowup.Torus.Regularity.JetNorm
public import BoltzmannBlowup.Torus.Regularity.Density

/-!
# The loss in the bilinear estimate (§3.1–§3.2)

The loss `h ρ_l` of the bilinear collision operator in the per-order norms:
`N_k(h ρ_l) ≲_S ∑_{i+j≤k} N_i(h) N_j(l)` (`bilinEst_loss_bound`).

* `bilinEst_density_iteratedFDeriv`: the derivatives of the density are the
  integrals of the derivatives of the shifted integrand (`eq:density`), the
  identification from the proof of `collReg_loss_regular`;
* `bilinEst_density_bound`: `|∇^j ρ_l| ≤ C_S N_j(l)`, since position derivatives
  of `ρ_l` are pure `Z` derivatives costing `τ^{-j}` and `∫ W_* ≤ ∫ W ≲ K`;
* `bilinEst_scaled_mul`: Leibniz' rule for the derivatives with the position
  directions rescaled;
* the bilinear sums are symmetric and monotone (`bilinEst_bil_comm`,
  `bilinEst_bil_mono`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-! ### Bilinear sums -/

/-- The bilinear sum is symmetric. -/
theorem bilinEst_bil_comm (k : ℕ) (X Y : ℕ → ℝ≥0∞) : volterraBil k X Y = volterraBil k Y X := by
  unfold volterraBil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm j i, mul_comm]

/-- The bilinear sum is monotone in both sequences. -/
theorem bilinEst_bil_mono {k : ℕ} {X X' Y Y' : ℕ → ℝ≥0∞} (hX : ∀ i ≤ k, X i ≤ X' i)
    (hY : ∀ j ≤ k, Y j ≤ Y' j) : volterraBil k X Y ≤ volterraBil k X' Y' := by
  unfold volterraBil
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · exact mul_le_mul' (hX i (by omega)) (hY j (by omega))
  · exact le_rfl

/-- An anti-diagonal of order `j ≤ k` is part of the bilinear sum. -/
theorem bilinEst_diag_le_bil {k j : ℕ} (hj : j ≤ k) (X Y : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range (j + 1), X i * Y (j - i) ≤ volterraBil k X Y := by
  unfold volterraBil
  calc ∑ i ∈ Finset.range (j + 1), X i * Y (j - i)
      ≤ ∑ i ∈ Finset.range (j + 1), ∑ j' ∈ Finset.range (k + 1),
          (if i + j' ≤ k then X i * Y j' else 0) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hmem : j - i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun j' => if i + j' ≤ k then X i * Y j' else 0) (fun _ _ => bot_le) hmem)
        split_ifs with h
        · rfl
        · omega
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

/-! ### Norm facts -/

/-- The weighted size of an order-`j` derivative is at most a finite `N_k`, `j ≤ k`. -/
theorem bilinEst_volterra_term_le {j k : ℕ} (hj : j ≤ k) (hj8 : j ≤ 8) {h : Gas} {t : ℝ}
    (hfin : volterraNorm k h t ≠ ⊤) (w : Vel × Vel) : volterraTerm j h t w ≤ (volterraNorm k h t).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (volterra_term_le_norm hj hj8 h t w)

/-- The rescaled derivative of order `j ≤ k` is at most `N_k W_*`. -/
theorem bilinEst_scaled_le {j k : ℕ} (hj : j ≤ k) (hj8 : j ≤ 8) {h : Gas} {t : ℝ}
    (hfin : volterraNorm k h t ≠ ⊤) (w : Vel × Vel) :
    ‖(iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ ≤
      (volterraNorm k h t).toReal * Wstar t (w.1 - τ t • w.2) w.2 := by
  have := bilinEst_volterra_term_le hj hj8 hfin w
  unfold volterraTerm at this
  rwa [div_le_iff₀ (Wstar_pos _ _ _)] at this

/-- The norms only see the time slice. -/
private theorem bilinEst_volterra_norm_congr {h h' : Gas} {t : ℝ} (e : ∀ x v, h t x v = h' t x v) (k : ℕ) :
    volterraNorm k h t = volterraNorm k h' t := by
  have hm : movingFrame h t = movingFrame h' t := funext fun w => e _ _
  unfold volterraNorm volterraTerm
  rw [hm]

/-- The norms are invariant under sign change. -/
theorem bilinEst_volterra_norm_neg (k : ℕ) (h : Gas) (t : ℝ) : volterraNorm k (-h) t = volterraNorm k h t := by
  have hm : movingFrame (-h) t = -(movingFrame h t) := rfl
  unfold volterraNorm volterraTerm
  rw [hm]
  congr 1; funext j; congr 1; funext _; congr 1; funext w
  rw [iteratedFDeriv_neg_apply]
  have hneg := map_neg (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => frameScale (D w.2)⁻¹)) (iteratedFDeriv ℝ j (movingFrame h t) w)
  simp only [ContinuousMultilinearMap.compContinuousLinearMapL_apply] at hneg
  rw [hneg, norm_neg]

/-! ### Leibniz' rule with rescaled position directions -/

/-- Leibniz' rule for the derivatives with the position directions rescaled
by `c`. -/
theorem bilinEst_scaled_mul {F G : Vel × Vel → ℝ} (hF : ContDiff ℝ 8 F) (hG : ContDiff ℝ 8 G)
    {c : ℝ} (hc : c ≠ 0) (w : Vel × Vel) {n : ℕ} (hn : n ≤ 8) :
    ‖(iteratedFDeriv ℝ n (fun y => F y * G y) w).compContinuousLinearMap
        (fun _ => frameScale c)‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖(iteratedFDeriv ℝ i F w).compContinuousLinearMap (fun _ => frameScale c)‖ *
        ‖(iteratedFDeriv ℝ (n - i) G w).compContinuousLinearMap (fun _ => frameScale c)‖ := by
  set w' : Vel × Vel := (c⁻¹ • w.1, w.2)
  have hw : frameScale c w' = w := by
    show (c • c⁻¹ • w.1, w.2) = w
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hrep : ∀ {Φ : Vel × Vel → ℝ}, ContDiff ℝ 8 Φ → ∀ m ≤ 8,
      (iteratedFDeriv ℝ m Φ w).compContinuousLinearMap (fun _ => frameScale c) =
        iteratedFDeriv ℝ m (Φ ∘ frameScale c) w' := by
    intro Φ hΦ m hm
    rw [(frameScale c).iteratedFDeriv_comp_right hΦ w' (by exact_mod_cast hm), hw]
  rw [hrep (hF.mul hG) n hn]
  have hFL : ContDiff ℝ 8 (F ∘ frameScale c) := hF.comp (frameScale c).contDiff
  have hGL : ContDiff ℝ 8 (G ∘ frameScale c) := hG.comp (frameScale c).contDiff
  have hle := norm_iteratedFDeriv_mul_le hFL hGL w' (n := n) (by exact_mod_cast hn)
  refine le_trans (le_of_eq rfl) (hle.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hrep hF i (by omega), hrep hG (n - i) (by omega)]

/-! ### The return from the moving frame -/

/-- The return map `(y,v) ↦ (y - τ v, v)` from the moving frame. -/
def bilinEstBack (t : ℝ) : (Vel × Vel) →L[ℝ] (Vel × Vel) :=
  (ContinuousLinearMap.fst ℝ Vel Vel - τ t • ContinuousLinearMap.snd ℝ Vel Vel).prod
    (ContinuousLinearMap.snd ℝ Vel Vel)

/-- The return map. -/
private theorem bilinEst_back_apply (t : ℝ) (w : Vel × Vel) : bilinEstBack t w = (w.1 - τ t • w.2, w.2) := rfl

private theorem bilinEst_back_scale_norm {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) {t : ℝ}
    (ht : |τ t| ≤ 1) : ‖(bilinEstBack t).comp (frameScale c)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  have hfs : frameScale c z = (c • z.1, z.2) := rfl
  rw [ContinuousLinearMap.comp_apply, hfs, bilinEst_back_apply, Prod.norm_def]
  have h1 := norm_fst_le z
  have h2 := norm_snd_le z
  have hz := norm_nonneg z
  refine max_le ?_ ?_
  · calc ‖c • z.1 - τ t • z.2‖ ≤ ‖c • z.1‖ + ‖τ t • z.2‖ := norm_sub_le _ _
      _ = c * ‖z.1‖ + |τ t| * ‖z.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0, Real.norm_eq_abs]
      _ ≤ 1 * ‖z‖ + 1 * ‖z‖ := add_le_add (mul_le_mul hc h1 (norm_nonneg _) zero_le_one)
          (mul_le_mul ht h2 (norm_nonneg _) zero_le_one)
      _ = 2 * ‖z‖ := by ring
  · linarith

/-! ### Local copies of the density construction -/

private theorem bilinEst_tau_pos {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 < τ t := by
  unfold τ; linarith [ht.2]

private theorem bilinEst_collRegA_apply (t : ℝ) (z : Vel × Vel) :
    collRegA t z = (0, -(τ t)⁻¹ • z.1) := by
  simp only [collRegA, collRegLift, smul_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', Prod.smul_mk]
  simp

private theorem bilinEst_collRegLift_norm_le : ‖collRegLift‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  have : ‖collRegLift z‖ = ‖z.1‖ := by simp [collRegLift, Prod.norm_def]
  rw [this, one_mul]
  exact norm_fst_le z

private theorem bilinEst_collRegA_norm_le {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : ‖collRegA t‖ ≤ (τ t)⁻¹ := by
  unfold collRegA
  refine (norm_smul_le (-(τ t)⁻¹) collRegLift).trans ?_
  rw [norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (bilinEst_tau_pos ht).le)]
  calc (τ t)⁻¹ * ‖collRegLift‖ ≤ (τ t)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left bilinEst_collRegLift_norm_le (inv_nonneg.mpr (bilinEst_tau_pos ht).le)
    _ = _ := mul_one _

private theorem bilinEst_norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v := by
  have := Real.abs_le_sqrt (x := ‖v‖) (y := 1 + ‖v‖ ^ 2) (by linarith)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

private theorem bilinEst_tail {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ (x : Vel) (r : ℝ),
      0 < r → ∫⁻ w, fastPart t x r w ≤ ENNReal.ofReal (C * K t * r ^ (-δ)))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x a : Vel) {n : ℝ} (hn : ‖a‖ < n) :
    ∫⁻ w in (Metric.closedBall (0 : Vel) n)ᶜ, ENNReal.ofReal (W t x (w - a)) ≤
      ENNReal.ofReal (C * K t * (n - ‖a‖) ^ (-δ)) := by
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  calc ∫⁻ w in (Metric.closedBall (0 : Vel) n)ᶜ, ENNReal.ofReal (W t x (w - a))
      ≤ ∫⁻ w in (Metric.closedBall (0 : Vel) n)ᶜ, fastPart t x (n - ‖a‖) (w - a) := by
        refine setLIntegral_mono' measurableSet_closedBall.compl fun w hw => ?_
        have hw' : n < ‖w‖ := by simpa using hw
        have hb : n - ‖a‖ ≤ bracket (w - a) := by
          have h1 := bilinEst_norm_le_bracket (w - a)
          have h2 : ‖w‖ - ‖a‖ ≤ ‖w - a‖ := norm_sub_norm_le w a
          linarith
        unfold fastPart
        rw [indicator_of_mem (show w - a ∈ {u : Vel | n - ‖a‖ ≤ bracket u} from hb)]
    _ ≤ ∫⁻ w, fastPart t x (n - ‖a‖) (w - a) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ w, fastPart t x (n - ‖a‖) w := lintegral_sub_right_eq_self _ a
    _ ≤ _ := hC t ht2 ht.2.ne x _ (by linarith)

private theorem bilinEst_K_le {S t : ℝ} (hS : S < 1) (ht : t ∈ Icc 0 S) :
    K t ≤ (1 - S) ^ (-(1 / 3 : ℝ)) := by
  unfold K
  have h1 : 1 - S ≤ |1 - t| := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)

private theorem bilinEst_jet_le {h : Gas} {t : ℝ} (hfin : jetNorm h t ≠ ⊤) {j : ℕ} (hj : j ≤ 8)
    (w : Vel × Vel) :
    ‖(iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ ≤ (jetNorm h t).toReal * Wstar t (w.1 - τ t • w.2) w.2 := by
  rw [← volterra_norm_eight] at hfin ⊢
  exact bilinEst_scaled_le hj hj hfin w

/-- Pointwise bound of the derivatives of the shifted density integrand by
`N_k`, `j ≤ k`, through pure velocity derivatives in the moving frame. -/
private theorem bilinEst_phi_bound {g : Gas} (hg : PhaseRegular g) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {j k : ℕ} (hjk : j ≤ k) (hj : j ≤ 8) (hfin : volterraNorm k g t ≠ ⊤) (z : Vel × Vel) (w : Vel) :
    ‖iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ ≤
      (volterraNorm k g t).toReal * W t z.1 (w - (τ t)⁻¹ • z.1) * (τ t)⁻¹ ^ j := by
  rw [collReg_phi_iteratedFDeriv hg ht hj]
  set p := collRegA t z + collRegC t w with hp
  set A := iteratedFDeriv ℝ j (movingFrame g t) p
  set S := frameScale (D p.2)⁻¹
  have hSA : S.comp (collRegA t) = collRegA t := by
    refine ContinuousLinearMap.ext fun u => ?_
    simp [S, frameScale, bilinEst_collRegA_apply]
  have hsplit : A.compContinuousLinearMap (fun _ => collRegA t) =
      (A.compContinuousLinearMap (fun _ => S)).compContinuousLinearMap (fun _ => collRegA t) := by
    ext m; simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; funext i
    rw [← ContinuousLinearMap.comp_apply S (collRegA t), hSA]
  have hp1 : p.1 - τ t • p.2 = z.1 := by
    have hτ := (bilinEst_tau_pos ht).ne'
    simp only [hp, bilinEst_collRegA_apply, collRegC, Prod.fst_add, Prod.snd_add, zero_add]
    simp only [smul_add, smul_neg, neg_smul, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    abel
  have hp2 : p.2 = w - (τ t)⁻¹ • z.1 := by
    simp only [hp, bilinEst_collRegA_apply, collRegC, Prod.snd_add]; rw [neg_smul]; abel
  have hJ := ENNReal.toReal_nonneg (a := volterraNorm k g t)
  rw [hsplit]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := bilinEst_scaled_le hjk hj hfin p
  rw [hp1] at h1
  have h2 : ‖collRegA t‖ ^ j ≤ (τ t)⁻¹ ^ j :=
    pow_le_pow_left₀ (norm_nonneg _) (bilinEst_collRegA_norm_le ht) j
  have h3 : (volterraNorm k g t).toReal * Wstar t z.1 p.2 ≤ (volterraNorm k g t).toReal * W t z.1 p.2 :=
    mul_le_mul_of_nonneg_left (collReg_Wstar_le_W _ _ _) hJ
  rw [← hp2]
  exact mul_le_mul (h1.trans h3) h2 (by positivity)
    (mul_nonneg hJ (W_pos _ _ _).le)

/-! ### The derivatives of the density -/

/-- The position derivatives of the density are the integrals of the
derivatives of the shifted integrand (`eq:density`); this is the
identification of the limit in the proof of `collReg_loss_regular`. -/
theorem bilinEst_density_iteratedFDeriv {g : Gas} (hg : PhaseRegular g)
    (hjet : ∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) {j₀ : ℕ} (hj₀ : j₀ ≤ 8) (z₀ : Vel × Vel) :
    iteratedFDeriv ℝ j₀ (fun z : Vel × Vel => loss κ g t₀ z.1 z.2) z₀ =
      ∫ w, iteratedFDeriv ℝ j₀ (fun z => collRegPhi g t₀ z w) z₀ := by
  obtain ⟨C, hC0, hC⟩ := density_tail
  have hfin : ∀ t ∈ Ico (0 : ℝ) 1, jetNorm g t ≠ ⊤ := fun t ht => by
    obtain ⟨M, hM⟩ := hjet t ht.2
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM t ⟨ht.1, le_rfl⟩)
  have hfin8 : ∀ t ∈ Ico (0 : ℝ) 1, volterraNorm 8 g t ≠ ⊤ := fun t ht => by
    rw [volterra_norm_eight]; exact hfin t ht
  have hmeas : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j ≤ 8, ∀ z : Vel × Vel,
      Continuous (fun w => iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z) := fun t ht j hj z =>
    (collReg_phi_continuousOn hg hj).comp_continuous (f := fun w : Vel => (t, z, w)) (by fun_prop)
      fun w => ⟨ht, mem_univ _, mem_univ _⟩
  have hWint : ∀ t ∈ Ico (0 : ℝ) 1, ∀ (x a : Vel), Integrable (fun w => W t x (w - a)) :=
    fun t ht x a => (W_slice_integrable ⟨ht.1, by linarith [ht.2]⟩ ht.2.ne x).comp_sub_right a
  have hpb : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j ≤ 8, ∀ (z : Vel × Vel) (w : Vel),
      ‖iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ ≤
        (jetNorm g t).toReal * W t z.1 (w - (τ t)⁻¹ • z.1) * (τ t)⁻¹ ^ j := by
    intro t ht j hj z w
    have := bilinEst_phi_bound hg ht hj hj (hfin8 t ht) z w
    rwa [volterra_norm_eight] at this
  have hint : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j ≤ 8, ∀ z : Vel × Vel,
      Integrable (fun w => iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z) := by
    intro t ht j hj z
    refine Integrable.mono' (((hWint t ht z.1 ((τ t)⁻¹ • z.1)).const_mul
      ((jetNorm g t).toReal)).mul_const ((τ t)⁻¹ ^ j)) (hmeas t ht j hj z).aestronglyMeasurable
      (Eventually.of_forall fun w => hpb t ht j hj z w)
  have hint0 : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z : Vel × Vel, Integrable (fun w => collRegPhi g t z w) := by
    intro t ht z
    have hc : Continuous (fun w => collRegPhi g t z w) :=
      ((collReg_moving_regular hg).1 t ht).continuous.comp
        (continuous_const.add (by unfold collRegC; fun_prop))
    refine Integrable.mono' (((hWint t ht z.1 ((τ t)⁻¹ • z.1)).const_mul
      ((jetNorm g t).toReal)).mul_const ((τ t)⁻¹ ^ 0)) hc.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    have := hpb t ht 0 (by norm_num) z w
    rwa [norm_iteratedFDeriv_zero] at this
  have hcomp := fun n : ℕ => collReg_compact_integral (μ := (volume : Measure Vel)) (Φ := collRegPhi g)
    (K := Metric.closedBall (0 : Vel) n) (N := 8) (isCompact_closedBall _ _)
    measurableSet_closedBall measure_closedBall_lt_top.ne (fun s hs ω _ => collReg_phi_contDiff hg hs ω)
    (fun j hj => (collReg_phi_continuousOn hg hj).mono
      (prod_mono subset_rfl (prod_mono subset_rfl (subset_univ _))))
  have hreg := collReg_limit_regular (E := Vel × Vel) (N := 8)
    (fun n t z => ∫ w in Metric.closedBall (0 : Vel) n, collRegPhi g t z w)
    (fun t z => ∫ w, collRegPhi g t z w)
    (fun t z j => ∫ w, iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z)
    (fun n => (hcomp n).1) ?_ ?_
  · have he : (fun z : Vel × Vel => loss κ g t₀ z.1 z.2) = fun z => ∫ w, collRegPhi g t₀ z w := by
      funext z
      rw [loss_kappa]
      simp_rw [collRegPhi_eq g ht₀]
      exact (integral_sub_right_eq_self (fun w => g t₀ z.1 w) _).symm
    rw [he]
    exact hreg.2 t₀ ht₀ j₀ hj₀ z₀
  · intro S hS r j hj ε hε
    obtain ⟨M, hM⟩ := hjet S hS
    have hS1 : 0 < 1 - S := by linarith
    set M' := max M 0
    set r' := (1 - S)⁻¹ * max r 0
    set KS := (1 - S) ^ (-(1 / 3 : ℝ))
    set B := M' * (1 - S)⁻¹ ^ 8
    have hM' : 0 ≤ M' := le_max_right _ _
    have hKS : 0 ≤ KS := by positivity
    have hB : 0 ≤ B := by positivity
    have hr' : 0 ≤ r' := by positivity
    have hlim0 : Tendsto (fun n : ℕ => B * (C * KS * ((n : ℝ) + -r') ^ (-δ))) atTop
        (𝓝 (B * (C * KS * 0))) :=
      ((tendsto_rpow_neg_atTop (by norm_num [δ] : (0 : ℝ) < δ)).comp
        (tendsto_atTop_add_const_right _ (-r') tendsto_natCast_atTop_atTop)).const_mul _
        |>.const_mul _
    rw [mul_zero, mul_zero] at hlim0
    have hev := (hlim0.eventually (gt_mem_nhds hε)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r' + 1)))
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
    refine ⟨n₀, fun n hn t ht z hz => ?_⟩
    obtain ⟨hnε, hnr⟩ := hn₀ n hn
    have htI : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hτ := bilinEst_tau_pos htI
    have hτS : 1 - S ≤ τ t := by unfold τ; linarith [ht.2]
    have hτinv : (τ t)⁻¹ ≤ (1 - S)⁻¹ := inv_anti₀ hS1 hτS
    have hτ1 : 1 ≤ (τ t)⁻¹ := one_le_inv₀ hτ |>.mpr (by unfold τ; linarith [ht.1])
    show ‖iteratedFDeriv ℝ j (fun z => ∫ w in Metric.closedBall (0 : Vel) n, collRegPhi g t z w) z -
      ∫ w, iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ ≤ ε
    rw [(hcomp n).2 t htI j hj z, ← integral_add_compl (s := Metric.closedBall (0 : Vel) n)
      measurableSet_closedBall (hint t htI j hj z), sub_add_cancel_left, norm_neg]
    set a := (τ t)⁻¹ • z.1
    have ha : ‖a‖ ≤ r' := by
      simp only [a, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
      exact mul_le_mul hτinv ((norm_fst_le z).trans (hz.trans (le_max_left _ _)))
        (norm_nonneg _) (by positivity)
    have hJ : (jetNorm g t).toReal ≤ M' :=
      ENNReal.toReal_le_of_le_ofReal hM' ((hM t ht).trans (ENNReal.ofReal_le_ofReal
        (le_max_left _ _)))
    have hpt : ∀ w, ‖iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ₑ ≤
        ENNReal.ofReal B * ENNReal.ofReal (W t z.1 (w - a)) := by
      intro w
      rw [← ENNReal.ofReal_mul hB, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((hpb t htI j hj z w).trans ?_)
      have hpow : (τ t)⁻¹ ^ j ≤ (1 - S)⁻¹ ^ 8 :=
        (pow_le_pow_right₀ hτ1 hj).trans (pow_le_pow_left₀ (by positivity) hτinv 8)
      have hW := (W_pos t z.1 (w - a)).le
      calc (jetNorm g t).toReal * W t z.1 (w - a) * (τ t)⁻¹ ^ j
          ≤ M' * W t z.1 (w - a) * (1 - S)⁻¹ ^ 8 := by gcongr
        _ = B * W t z.1 (w - a) := by ring
    have hna : ‖a‖ < (n : ℝ) := by linarith
    have hfinal : ‖∫ w in (Metric.closedBall (0 : Vel) n)ᶜ,
        iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ₑ ≤ ENNReal.ofReal ε := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine (setLIntegral_mono' measurableSet_closedBall.compl fun w _ => hpt w).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl (bilinEst_tail hC htI z.1 a hna)).trans ?_
      rw [← ENNReal.ofReal_mul hB]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hnε.le)
      have h1 : ((n : ℝ) - ‖a‖) ^ (-δ) ≤ ((n : ℝ) + -r') ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num [δ])
      have h2 := bilinEst_K_le hS ht
      have hK0 : 0 ≤ K t := by unfold K; positivity
      gcongr
    rw [← ofReal_norm] at hfinal
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hfinal
  · intro t ht z
    have h := tendsto_setIntegral_of_monotone (μ := volume)
      (s := fun n : ℕ => Metric.closedBall (0 : Vel) n) (fun _ => measurableSet_closedBall)
      (fun m n hmn => Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))
      (hint0 t ht z).integrableOn
    rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h

/-- (3.1) quantitatively: the derivatives of order `j ≤ 8` of the density
`ρ_l(t,x)`, as a function of `(x,v)`, are bounded on `[0,S]` by
`C_S N_j(l)`. -/
theorem bilinEst_density_bound : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Gas, PhaseRegular g →
    (∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M) →
    ∀ t ∈ Icc 0 S, ∀ j ≤ 8, ∀ z : Vel × Vel,
      ‖iteratedFDeriv ℝ j (fun z : Vel × Vel => loss κ g t z.1 z.2) z‖ ≤
        C * (volterraNorm j g t).toReal := by
  intro S hS
  obtain ⟨Cd, hCd, hd⟩ := density_estimate
  set KS := (1 - S) ^ (-(1 / 3 : ℝ))
  have hS1 : 0 < 1 - S := by linarith
  have hKS : 0 ≤ KS := by positivity
  refine ⟨(1 - S)⁻¹ ^ 8 * (Cd * KS), by positivity, ?_⟩
  intro g hg hjet t ht j hj z
  have htI : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hfin : volterraNorm j g t ≠ ⊤ := by
    obtain ⟨M, hM⟩ := hjet S hS
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((volterra_norm_le_jetNorm j g t).trans (hM t ht))
  have hτ := bilinEst_tau_pos htI
  have hτS : 1 - S ≤ τ t := by unfold τ; linarith [ht.2]
  have hτinv : (τ t)⁻¹ ≤ (1 - S)⁻¹ := inv_anti₀ hS1 hτS
  have hτ1 : 1 ≤ (τ t)⁻¹ := one_le_inv₀ hτ |>.mpr (by unfold τ; linarith [ht.1])
  set N := (volterraNorm j g t).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  set a := (τ t)⁻¹ • z.1
  rw [bilinEst_density_iteratedFDeriv hg hjet htI hj z]
  have hb : ∫⁻ w, ‖iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ₑ ≤
      ENNReal.ofReal ((1 - S)⁻¹ ^ 8 * (Cd * KS) * N) := by
    calc ∫⁻ w, ‖iteratedFDeriv ℝ j (fun z => collRegPhi g t z w) z‖ₑ
        ≤ ∫⁻ w, ENNReal.ofReal (N * (τ t)⁻¹ ^ j) * ENNReal.ofReal (W t z.1 (w - a)) := by
          refine lintegral_mono fun w => ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal
            ((bilinEst_phi_bound hg htI le_rfl hj hfin z w).trans (le_of_eq ?_))
          ring
      _ = ENNReal.ofReal (N * (τ t)⁻¹ ^ j) * ∫⁻ w, ENNReal.ofReal (W t z.1 w) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self (fun w => ENNReal.ofReal (W t z.1 w)) a]
      _ ≤ ENNReal.ofReal (N * (τ t)⁻¹ ^ j) * ENNReal.ofReal (Cd * K t) :=
          mul_le_mul' le_rfl (hd t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2]) z.1)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : (τ t)⁻¹ ^ j ≤ (1 - S)⁻¹ ^ 8 :=
            (pow_le_pow_right₀ hτ1 hj).trans (pow_le_pow_left₀ (by positivity) hτinv 8)
          have hK : K t ≤ KS := bilinEst_K_le hS ht
          have hK0 : 0 ≤ K t := by unfold K; positivity
          calc N * (τ t)⁻¹ ^ j * (Cd * K t) ≤ N * (1 - S)⁻¹ ^ 8 * (Cd * KS) := by gcongr
            _ = _ := by ring
  have h := (eNorm_integral_le_lintegral_eNorm _).trans hb
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-! ### The loss -/

/-- The loss `h ρ_l` in the per-order norms (§3.2, the loss satisfies (3.2)
with `W_*` by (3.1)): on `[0,S]`,
`N_k(h ρ_l) ≤ C_S ∑_{i+j≤k} N_i(h) N_j(l)`. -/
theorem bilinEst_loss_bound : ∀ S < 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ h l : Gas, PhaseRegular h →
    PhaseRegular l →
    (∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm h t ≤ ENNReal.ofReal M) →
    (∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm l t ≤ ENNReal.ofReal M) →
    ∀ s ∈ Icc 0 S, ∀ k ≤ 8,
      volterraNorm k (fun t x v => h t x v * loss κ l t x v) s ≤
        ENNReal.ofReal C * volterraBil k (fun i => volterraNorm i h s) (fun j => volterraNorm j l s) := by
  intro S hS
  obtain ⟨Cρ, hCρ, hρ⟩ := bilinEst_density_bound S hS
  refine ⟨256 * (256 * Cρ), by positivity, ?_⟩
  intro h l hh hl hjh hjl s hs k hk
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  have hfin : ∀ g : Gas, (∀ S < 1, ∃ M : ℝ, ∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M) →
      ∀ i, volterraNorm i g s ≠ ⊤ := by
    intro g hj i
    obtain ⟨M, hM⟩ := hj S hS
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((volterra_norm_le_jetNorm i g s).trans (hM s hs))
  have hτ : |τ s| ≤ 1 := by
    rw [abs_le]; unfold τ; constructor <;> linarith [hs.1, hs.2]
  set ρl : Vel × Vel → ℝ := fun z => loss κ l s z.1 z.2
  have hρc : ContDiff ℝ 8 ρl := (collReg_loss_regular hl hjl).1 s hsI
  set R : Vel × Vel → ℝ := ρl ∘ bilinEstBack s
  have hRc : ContDiff ℝ 8 R := hρc.comp (bilinEstBack s).contDiff
  have hHc : ContDiff ℝ 8 (movingFrame h s) := volterra_movingFrame_contDiff hh hsI
  have hMF : movingFrame (fun t x v => h t x v * loss κ l t x v) s =
      fun y => movingFrame h s y * R y := rfl
  refine volterra_norm_le fun j hj hj8 w => ?_
  set c := (D w.2)⁻¹
  have hD1 : 1 ≤ D w.2 := one_le_D _
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ hD1
  set Wv := Wstar s (w.1 - τ s • w.2) w.2
  have hWv : 0 < Wv := Wstar_pos _ _ _
  have hR : ∀ m ≤ 8, ‖(iteratedFDeriv ℝ m R w).compContinuousLinearMap
      (fun _ => frameScale c)‖ ≤ 256 * Cρ * (volterraNorm m l s).toReal := by
    intro m hm
    have e : (iteratedFDeriv ℝ m R w).compContinuousLinearMap (fun _ => frameScale c) =
        (iteratedFDeriv ℝ m ρl (bilinEstBack s w)).compContinuousLinearMap
          (fun _ => (bilinEstBack s).comp (frameScale c)) := by
      rw [(bilinEstBack s).iteratedFDeriv_comp_right hρc w (by exact_mod_cast hm)]
      rfl
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 := hρ l hl hjl s hs m hm (bilinEstBack s w)
    have h2 : ‖(bilinEstBack s).comp (frameScale c)‖ ^ m ≤ 256 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (bilinEst_back_scale_norm hc0.le hc1 hτ) m).trans ?_
      calc (2 : ℝ) ^ m ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) hm
        _ = 256 := by norm_num
    have hN := ENNReal.toReal_nonneg (a := volterraNorm m l s)
    calc ‖iteratedFDeriv ℝ m ρl (bilinEstBack s w)‖ * ‖(bilinEstBack s).comp (frameScale c)‖ ^ m
        ≤ (Cρ * (volterraNorm m l s).toReal) * 256 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hH : ∀ i ≤ 8, ‖(iteratedFDeriv ℝ i (movingFrame h s) w).compContinuousLinearMap
      (fun _ => frameScale c)‖ ≤ (volterraNorm i h s).toReal * Wv :=
    fun i hi => bilinEst_scaled_le le_rfl hi (hfin h hjh i) w
  have hmain : volterraTerm j (fun t x v => h t x v * loss κ l t x v) s w ≤
      ∑ i ∈ Finset.range (j + 1),
        256 * (256 * Cρ) * ((volterraNorm i h s).toReal * (volterraNorm (j - i) l s).toReal) := by
    unfold volterraTerm
    rw [hMF, div_le_iff₀ hWv]
    refine (bilinEst_scaled_mul hHc hRc hc0.ne' w hj8).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (j.choose i : ℝ) ≤ 256 := by
      have h1 : j.choose i ≤ 2 ^ j := Nat.choose_le_two_pow j i
      have h2 : 2 ^ j ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hj8
      have h3 : j.choose i ≤ 256 := h1.trans (by simpa using h2)
      exact_mod_cast h3
    have hNi := ENNReal.toReal_nonneg (a := volterraNorm i h s)
    have hNl := ENNReal.toReal_nonneg (a := volterraNorm (j - i) l s)
    calc (j.choose i : ℝ) * ‖(iteratedFDeriv ℝ i (movingFrame h s) w).compContinuousLinearMap
          (fun _ => frameScale c)‖ * ‖(iteratedFDeriv ℝ (j - i) R w).compContinuousLinearMap
          (fun _ => frameScale c)‖
        ≤ 256 * ((volterraNorm i h s).toReal * Wv) * (256 * Cρ * (volterraNorm (j - i) l s).toReal) :=
          mul_le_mul (mul_le_mul hch (hH i (by omega)) (norm_nonneg _) (by norm_num))
            (hR (j - i) (by omega)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hmain).trans ?_
  calc ENNReal.ofReal (∑ i ∈ Finset.range (j + 1),
        256 * (256 * Cρ) * ((volterraNorm i h s).toReal * (volterraNorm (j - i) l s).toReal))
      = ∑ i ∈ Finset.range (j + 1),
          ENNReal.ofReal (256 * (256 * Cρ)) * (volterraNorm i h s * volterraNorm (j - i) l s) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hfin h hjh i), ENNReal.ofReal_toReal (hfin l hjl (j - i))]
    _ = ENNReal.ofReal (256 * (256 * Cρ)) *
          ∑ i ∈ Finset.range (j + 1), volterraNorm i h s * volterraNorm (j - i) l s := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul' le_rfl (bilinEst_diag_le_bil hj (fun i => volterraNorm i h s)
          (fun j => volterraNorm j l s))

end BoltzmannBlowup.Torus
