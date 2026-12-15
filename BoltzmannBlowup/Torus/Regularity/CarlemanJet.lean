module

public import BoltzmannBlowup.Torus.Regularity.CarlemanGeometry
public import BoltzmannBlowup.Torus.Regularity.Input

/-!
# Jets of the inputs of the gain in Carleman's frame (§3.2, `eq:dergain`)

* `carleman_slow_jet`: at a phase point `(x, p)`, the derivatives of order `i`
  of `(x,v) ↦ h(t,x,v)` are bounded by `jetNorm · W_*(t,x,p) (2D(p)+1)^i`.
* `carleman_fast_jet`: along the free flow through a fixed moving-frame point,
  `(x,v) ↦ h(t, x, ũ - x/τ)`, derivatives cost only `|τ|⁻¹` each.
* Elementary jet calculus: constants, sums and affine compositions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

section JetCalc

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Multiplying by a constant. -/
theorem carlemanJet.const_mul {f : E → ℝ} (hf : ContDiff ℝ 8 f) {z : E} {a κ : ℝ}
    (h : carlemanJet f z a κ) (c : ℝ) : carlemanJet (fun y => c * f y) z (|c| * a) κ := by
  intro i hi
  have e : (fun y => c * f y) = c • f := rfl
  rw [e, iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by exact_mod_cast hi)), norm_smul,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

/-- Sums. -/
theorem carlemanJet.add {f g : E → F} (hf : ContDiff ℝ 8 f) (hg : ContDiff ℝ 8 g) {z : E}
    {a b κ : ℝ} (h1 : carlemanJet f z a κ) (h2 : carlemanJet g z b κ) :
    carlemanJet (fun y => f y + g y) z (a + b) κ := by
  intro i hi
  have e : (fun y => f y + g y) = f + g := rfl
  rw [e, iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast hi))
    (hg.contDiffAt.of_le (by exact_mod_cast hi)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h1 i hi) (h2 i hi))

/-- Differences. -/
theorem carlemanJet.sub {f g : E → F} (hf : ContDiff ℝ 8 f) (hg : ContDiff ℝ 8 g) {z : E}
    {a b κ : ℝ} (h1 : carlemanJet f z a κ) (h2 : carlemanJet g z b κ) :
    carlemanJet (fun y => f y - g y) z (a + b) κ := by
  intro i hi
  have e : (fun y => f y - g y) = f - g := rfl
  rw [e, iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast hi))
    (hg.contDiffAt.of_le (by exact_mod_cast hi)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h1 i hi) (h2 i hi))

/-- Derivatives of a composition with an affine map, for a globally smooth
outer function. -/
theorem carleman_affine_eq {g : F → G} (hg : ContDiff ℝ 8 g) (L : E →L[ℝ] F) (p₀ : F) {i : ℕ}
    (hi : i ≤ 8) (z : E) :
    iteratedFDeriv ℝ i (fun z => g (L z + p₀)) z =
      (iteratedFDeriv ℝ i g (L z + p₀)).compContinuousLinearMap (fun _ => L) := by
  have h1 := L.iteratedFDeriv_comp_right (f := fun y => g (y + p₀))
    (hg.comp (contDiff_id.add contDiff_const)) z (i := i) (by exact_mod_cast hi)
  have h2 : (fun y => g (y + p₀)) ∘ L = fun z => g (L z + p₀) := rfl
  rw [h2] at h1
  rw [h1, iteratedFDeriv_comp_add_right]

/-- A jet from an affine composition with an open-set-smooth outer function
whose derivatives are bounded by `C` at the image point. -/
theorem carlemanJet.affine {g : F → G} {O : Set F} (hO : IsOpen O) (hg : ContDiffOn ℝ 8 g O)
    (L : E →L[ℝ] F) (p₀ : F) (hmap : ∀ z, L z + p₀ ∈ O) {z : E} {C ℓ : ℝ} (hℓ : ‖L‖ ≤ ℓ)
    (hC : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i g (L z + p₀)‖ ≤ C) :
    carlemanJet (fun z => g (L z + p₀)) z C ℓ := by
  intro i hi
  have hb := (carleman_affine_comp hO hg L p₀ hmap).2 i hi z
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
  exact hb.trans (mul_le_mul (hC i hi) (pow_le_pow_left₀ (norm_nonneg _) hℓ i)
    (pow_nonneg (norm_nonneg _) _) hC0)

/-- Constant functions. -/
theorem carlemanJet.const (c : F) (z : E) : carlemanJet (fun _ : E => c) z ‖c‖ 0 := by
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · rw [iteratedFDeriv_const_of_ne hpos.ne', Pi.zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg _) (by rw [zero_pow hpos.ne'])

end JetCalc

private theorem carleman_frameScale_comp {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    (frameScale c⁻¹).comp ((frameScale c).comp (frameMap t : (Vel × Vel) →L[ℝ] (Vel × Vel))) =
      (frameMap t : (Vel × Vel) →L[ℝ] (Vel × Vel)) := by
  refine ContinuousLinearMap.ext fun z => ?_
  simp only [ContinuousLinearMap.comp_apply, frameScale, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem carleman_frameScale_norm_le {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : |τ t| ≤ 1) :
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

/-- The pointwise jet bound from the weighted jet norm. -/
private theorem carleman_jetNorm_point {h : Gas} {t M : ℝ} (hM : jetNorm h t ≤ ENNReal.ofReal M)
    (hM0 : 0 ≤ M) {i : ℕ} (hi : i ≤ 8) (w : Vel × Vel) :
    ‖(iteratedFDeriv ℝ i (movingFrame h t) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ ≤ M * Wstar t (w.1 - τ t • w.2) w.2 := by
  have hle : ENNReal.ofReal (‖(iteratedFDeriv ℝ i (movingFrame h t) w).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹)‖ / Wstar t (w.1 - τ t • w.2) w.2) ≤ ENNReal.ofReal M :=
    (le_iSup₂_of_le (f := fun (j : Fin 9) (w : Vel × Vel) => ENNReal.ofReal
      (‖(iteratedFDeriv ℝ j (movingFrame h t) w).compContinuousLinearMap
        (fun _ => frameScale (D w.2)⁻¹)‖ / Wstar t (w.1 - τ t • w.2) w.2))
      (⟨i, by omega⟩ : Fin 9) w le_rfl).trans hM
  rw [ENNReal.ofReal_le_ofReal_iff hM0, div_le_iff₀ (Wstar_pos _ _ _)] at hle
  exact hle

/-- Jets of a density at a phase point, with `D(p)` explicit. -/
theorem carleman_slow_jet {h : Gas} {t M : ℝ} (hM : jetNorm h t ≤ ENNReal.ofReal M) (hM0 : 0 ≤ M)
    (hτ : |τ t| ≤ 1) (z : Vel × Vel) :
    carlemanJet (fun z : Vel × Vel => h t z.1 z.2) z (M * Wstar t z.1 z.2) (2 * D z.2 + 1) := by
  intro j hj
  have hD1 : 1 ≤ D z.2 := one_le_D _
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
    rw [← carleman_frameScale_comp (show D z.2 ≠ 0 by positivity) t]
    ext m; simp [S, T]
  have hAS : ‖A.compContinuousLinearMap (fun _ => S)‖ ≤ M * Wstar t z.1 z.2 := by
    have := carleman_jetNorm_point hM hM0 hj w
    rwa [hw1, hw2] at this
  have hT : ‖T‖ ≤ 2 * D z.2 + 1 := carleman_frameScale_norm_le (by positivity) hτ
  rw [hrep, hsplit]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul hAS (pow_le_pow_left₀ (norm_nonneg _) hT j) (pow_nonneg (norm_nonneg _) _)
    (by have := Wstar_pos t z.1 z.2; positivity)

/-- The linear part of the fast input, `(x, v) ↦ (0, -x/τ)`. -/
def carlemanFastL (τ' : ℝ) : (Vel × Vel) →L[ℝ] (Vel × Vel) :=
  (0 : (Vel × Vel) →L[ℝ] Vel).prod (-(τ'⁻¹ • ContinuousLinearMap.fst ℝ Vel Vel))

/-- Norm of the fast linear map. -/
private theorem carlemanFastL_norm (τ' : ℝ) : ‖carlemanFastL τ'‖ ≤ |τ'|⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  simp only [carlemanFastL, ContinuousLinearMap.prod_apply, zero_apply,
    neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
    Prod.norm_def, norm_zero, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv]
  refine max_le (by positivity) ?_
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

/-- The fast factor as the moving frame composed with an affine map. -/
private theorem carleman_fast_eq (h : Gas) {t : ℝ} (hτ : τ t ≠ 0) (u : Vel) (z : Vel × Vel) :
    h t z.1 (u - (τ t)⁻¹ • z.1) = movingFrame h t (carlemanFastL (τ t) z + (τ t • u, u)) := by
  simp only [movingFrame, carlemanFastL, ContinuousLinearMap.prod_apply,
    zero_apply, neg_apply, smul_apply,
    ContinuousLinearMap.coe_fst', Prod.fst_add, Prod.snd_add, zero_add]
  congr 1
  all_goals (try rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hτ, one_smul])
  all_goals abel

/-- Jets of the fast input along the free flow. -/
theorem carleman_fast_jet {h : Gas} {t M : ℝ} (hM : jetNorm h t ≤ ENNReal.ofReal M) (hM0 : 0 ≤ M)
    (hτ : τ t ≠ 0) (hc : ContDiff ℝ 8 (movingFrame h t)) (u : Vel) (z : Vel × Vel) :
    carlemanJet (fun z : Vel × Vel => h t z.1 (u - (τ t)⁻¹ • z.1)) z
      (M * Wstar t z.1 (u - (τ t)⁻¹ • z.1)) |τ t|⁻¹ := by
  intro j hj
  have e : (fun z : Vel × Vel => h t z.1 (u - (τ t)⁻¹ • z.1)) =
      fun z => movingFrame h t (carlemanFastL (τ t) z + (τ t • u, u)) :=
    funext fun z => carleman_fast_eq h hτ u z
  set w := carlemanFastL (τ t) z + (τ t • u, u) with hw
  have hw2 : w.2 = u - (τ t)⁻¹ • z.1 := by
    simp [hw, carlemanFastL, sub_eq_add_neg, add_comm]
  have hw1 : w.1 - τ t • w.2 = z.1 := by
    have := carleman_fast_eq h hτ u z
    simp only [hw, carlemanFastL, ContinuousLinearMap.prod_apply, zero_apply,
      neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
      Prod.fst_add, Prod.snd_add, zero_add]
    rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    abel
  rw [e, carleman_affine_eq hc _ _ hj z]
  set A := iteratedFDeriv ℝ j (movingFrame h t) w
  have hfix : (frameScale (D w.2)⁻¹).comp (carlemanFastL (τ t)) = carlemanFastL (τ t) := by
    refine ContinuousLinearMap.ext fun y => ?_
    simp [frameScale, carlemanFastL]
  have hsplit : A.compContinuousLinearMap (fun _ => carlemanFastL (τ t)) =
      (A.compContinuousLinearMap (fun _ => frameScale (D w.2)⁻¹)).compContinuousLinearMap
        (fun _ => carlemanFastL (τ t)) := by
    conv_lhs => rw [← hfix]
    ext m; simp
  rw [hsplit]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hAS := carleman_jetNorm_point hM hM0 hj w
  rw [hw1] at hAS
  conv_rhs at hAS => rw [hw2]
  exact mul_le_mul hAS (pow_le_pow_left₀ (norm_nonneg _) (carlemanFastL_norm _) j)
    (pow_nonneg (norm_nonneg _) _) (by have := Wstar_pos t z.1 (u - (τ t)⁻¹ • z.1); positivity)

end BoltzmannBlowup.Torus
