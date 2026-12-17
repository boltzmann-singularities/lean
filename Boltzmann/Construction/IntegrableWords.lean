module

public import Boltzmann.Construction.IntegrableBilinear

/-!
# The two-word bilinear estimate with convergence

In (4.4) `eq:bilin`, only two phase derivatives of the second slot are
needed for (N). Differentiate the first differential by the product rule
and use the velocity representation at a single point. In (C) the empty
word and Borel measurability suffice. Both versions include convergence
of all integrals in (2.1) `eq:change` in the specified order.

Main declarations
* `velocity_hessian_c2`
* `bilinear_words_integrable`
* `bilinear_words_integrable_vector`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Geometry MeasureTheory

variable {p γ s t B : ℝ} {N : Bool} {x v w : Vel} {h : Gas}

private theorem vertical_bound (ht : t ∈ Icc (0 : ℝ) 2) (hw : ‖w - v‖ ≤ L x v / 16)
    (M : (Vel × Vel) →L[ℝ] ℝ) (hB : 0 ≤ B)
    (hM : ∀ Z : TransportField, |M (Z.dir t (x,w))| ≤ B) (b : Vel) :
    |M (0,b)| ≤ 96 * ‖b‖ / L x v * B := by
  obtain ⟨c,hc,hc'⟩ := exists_velocity_representation_near ht x v b hw
  rw [← hc, map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc' hB)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro Z _
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM Z) (abs_nonneg _)

private theorem vertical_fderiv (Z : TransportField) (t : ℝ) (x w b : Vel) :
    fderiv ℝ (Z.dir t) (x,w) (0,b) = (0,Z.vertical b) := by
  have hp : HasDerivAt (fun r : ℝ => (x,w + r • b)) ((0 : Vel),b) 0 :=
    (hasDerivAt_const _ x).prodMk (by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add w)
  have hd := (Z.dir_contDiff t).differentiable (by simp) (x,w)
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  simp only [Function.comp_def, Z.dir_add_vertical] at h₁
  exact h₁.unique (by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : Vel),Z.vertical b)).const_add
      (Z.dir t (x,w)))

/-- A phase C² profile already has the required velocity Hessian bound
from its words of orders one and two. -/
theorem velocity_hessian_c2 (ht : t ∈ Icc (0 : ℝ) 2)
    (hf : ContDiff ℝ 2 (fun z : Vel × Vel => h t z.1 z.2))
    (hw : ‖w - v‖ ≤ L x v / 16) (hB : 0 ≤ B)
    (hZ : ∀ Z : TransportField, |Z.act h t x w| ≤ B)
    (hZZ : ∀ Z Y : TransportField, |Y.act (Z.act h) t x w| ≤ B) :
    ‖iteratedFDeriv ℝ 2 (h t x) w‖ ≤ 27648 * B / L x v ^ 2 := by
  let F := fun z : Vel × Vel => h t z.1 z.2
  let P := (ContinuousLinearMap.compL ℝ Vel (Vel × Vel) ℝ).flip
    (ContinuousLinearMap.inr ℝ Vel Vel)
  have hF : Differentiable ℝ F := hf.differentiable (by norm_num)
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) (x,w) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) (x,w)
  have he : fderiv ℝ (h t x) = P ∘ (fderiv ℝ F ∘ fun u : Vel => (x,u)) := by
    funext u
    exact ((hF (x,u)).hasFDerivAt.comp u (hasFDerivAt_prodMk_right x u)).fderiv
  have hp := (P.hasFDerivAt.comp w
    (hF'.hasFDerivAt.comp w (hasFDerivAt_prodMk_right x w))).fderiv
  have hL := L_pos x v
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  let D := fderiv ℝ (fderiv ℝ F) (x,w) (0,b)
  have hD (Z : TransportField) : |D (Z.dir t (x,w))| ≤ 288 * ‖b‖ / L x v * B := by
    have hdir := (Z.dir_contDiff t).differentiable (by simp) (x,w)
    have h₁ := vertical_bound ht hw
      (fderiv ℝ (fun z : Vel × Vel => Z.act h t z.1 z.2) (x,w)) hB (hZZ Z) b
    have h₂ := vertical_bound ht hw (fderiv ℝ F (x,w)) hB hZ (Z.vertical b)
    have hfield := DFunLike.congr_fun
      (hF'.hasFDerivAt.clm_apply hdir.hasFDerivAt).fderiv ((0 : Vel),b)
    change fderiv ℝ (fun z : Vel × Vel => Z.act h t z.1 z.2) (x,w) (0,b) =
      fderiv ℝ F (x,w) (fderiv ℝ (Z.dir t) (x,w) (0,b)) + D (Z.dir t (x,w)) at hfield
    rw [vertical_fderiv] at hfield
    rw [eq_sub_of_add_eq' hfield.symm]
    apply (abs_sub _ _).trans
    refine (add_le_add h₁ (h₂.trans (c := 96 * (2 * ‖b‖) / L x v * B) ?_)).trans_eq ?_
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Z.norm_vertical b)
          (by norm_num : (0 : ℝ) ≤ 96)) hL.le) hB
    · ring
  rw [Real.norm_eq_abs, he, hp]
  exact (vertical_bound ht hw D (by positivity) hD a).trans_eq (by ring)

private theorem word_taylor (hp : Parameters p γ s N) :
    ∃ D : ℝ, 0 < D ∧ ∀ {t : ℝ} {x v : Vel} {j Ch : ℝ} {h : Gas},
      t ∈ Icc (0 : ℝ) 2 → 0 ≤ Ch → 0 ≤ j → j ≤ (ell p γ s : ℝ) →
      (N = true → ContDiff ℝ 2 (fun z : Vel × Vel => h t z.1 z.2)) →
      (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) → ∀ w,
        |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
      (∀ w, |h t x w| ≤ D * Ch * bracket w ^ j * W p t x w) ∧
      (N = true → ContDiff ℝ 2 (h t x) ∧ ∀ w : Vel, ‖w-v‖ ≤ L x v / 16 →
        ‖iteratedFDeriv ℝ 2 (h t x) w‖ ≤ D * Ch * bracket v ^ j * W p t x v / L x v ^ 2) := by
  let C := (17 / 16 : ℝ) ^ ell p γ s * localWeightBound p
  have hC : 0 < C := by unfold C localWeightBound; positivity
  refine ⟨1 + 27648 * C, by positivity, ?_⟩
  intro t x v j Ch h ht hCh hj hj' hf hZ
  constructor
  · intro w
    have hv := bracket_pos w
    exact (hZ [] (Nat.zero_le _) w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCh (by linarith)) (by positivity))
      (W_pos _ _ _ _).le)
  intro hN
  simp only [hN, ↓reduceIte] at hZ
  refine ⟨(hf hN).comp (contDiff_const.prodMk contDiff_id), ?_⟩
  intro w hw
  have hW := W_pos p t x v
  have hV := bracket_pos v
  have hW' := W_pos p t x w
  have ht' : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hb := (small_jump ht' hw).2.1
  rw [add_sub_cancel] at hb
  have hz : bracket w ^ j ≤ (17/16 : ℝ) ^ ell p γ s * bracket v ^ j := by
    refine (Real.rpow_le_rpow (bracket_pos _).le hb hj).trans ?_
    rw [Real.mul_rpow (by norm_num) hV.le, ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hj')
      (by positivity)
  have hw' := W_small_jump (by linarith [hp.p_gt] : 0 ≤ p) ht' hw
  have hu : Ch * bracket w ^ j * W p t x w ≤ C * Ch * bracket v ^ j * W p t x v :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hz hCh) hw' hW'.le (by positivity)).trans_eq
      (by unfold C; ring)
  have h₂ := velocity_hessian_c2 ht (hf hN) hw (by positivity)
    (fun Z => (hZ [Z] (by simp) w).trans hu) (fun Z Y => (hZ [Y,Z] le_rfl w).trans hu)
  exact h₂.trans (div_le_div_of_nonneg_right (by
    linarith only [show 0 ≤ Ch * bracket v ^ j * W p t x v by positivity]) (sq_nonneg _))

private theorem common_control (hp : Parameters p γ s N) (l : ℕ) :
    ∃ K : ℝ, 0 < K ∧ (∀ n : ℕ, 0 < n → RadialControl (radialWord γ n l) γ K) ∧
      RadialControl (fun r => r ^ γ) γ K := by
  have mono {a : ℝ → ℝ} {C D : ℝ} (ha : RadialControl a γ C) (hle : C ≤ D) :
      RadialControl a γ D := by
    refine ⟨ha.measurable,ha.nonneg.trans hle,fun {r} hr => ?_,fun {r ρ} hr hρ => ?_⟩
    · exact (ha.loss hr).trans (mul_le_mul_of_nonneg_right hle (by positivity))
    · exact (ha.variation hr hρ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (by positivity)) (sq_nonneg _))
  obtain ⟨K,hK,hc⟩ := radialWord_control hp.γ_gt hp.γ_le l
  obtain ⟨D,_,hd⟩ := power_control hp.γ_gt hp.γ_le
  exact ⟨max K D, lt_max_of_lt_left hK,
    fun n hn => mono (hc n (Nat.cast_pos.mpr hn)) (le_max_left _ _), mono hd (le_max_right _ _)⟩

/-- Equation (4.4) with explicit convergence, for every regularisation and
the limiting operator together. The threshold for the derivative count
is two in (N) and zero in (C). The real powers can vary after C is fixed. -/
theorem bilinear_words_integrable (hp : Parameters p γ s N) (A : AngularLaw s N) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {g : Vel → ℝ} {h : Gas} {x v : Vel} {i j Cg Ch : ℝ},
    0 ≤ Cg → 0 ≤ Ch → 0 ≤ i → 0 ≤ j → i + j ≤ (ell p γ s : ℝ) →
    AEMeasurable g volume → Measurable (h t x) →
    (∀ z, |g z| ≤ Cg * bracket z ^ i * W p t x z) →
    (N = true → ContDiff ℝ 2 (fun z : Vel × Vel => h t z.1 z.2)) →
    (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) → ∀ w,
      |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
    let B := C * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v
    (∀ n : ℕ, 0 < n → CompensatedIntegral (radialWord γ n l) (A.μn n) g (h t x) v B) ∧
      CompensatedIntegral (fun r => r ^ γ) A.μ g (h t x) v B := by
  obtain ⟨C,hC,hc⟩ := bilinear_integrable hp A
  obtain ⟨D,hD,hd⟩ := word_taylor hp
  obtain ⟨K,hK,hk,hlim⟩ := common_control hp l
  refine ⟨C * K * D, by positivity, ?_⟩
  intro t ht ht' g h x v i j Cg Ch hCg hCh hi hj hij hmg hmh hg hf hZ B
  obtain ⟨h₁,h₂⟩ := hd (v := v) ht hCh hj (by linarith) hf hZ
  have hbound {μ : Measure ℝ} {a : ℝ → ℝ} (hμ : μ ≤ A.μ) (ha : RadialControl a γ K) :
      CompensatedIntegral a μ g (h t x) v B := by
    have he : B = C * K * Cg * (D * Ch) * collisionWeight p γ s A t x v *
        bracket v ^ (i+j) * W p t x v := by unfold B; ring
    rw [he]
    exact hc hμ ha ht ht' hCg (by positivity) hi hj hij hmg hmh hg h₁ h₂
  exact ⟨fun n hn => hbound (A.μn_le n) (hk n hn), hbound le_rfl hlim⟩

/-- Vector form of (4.4), including absolute convergence of the combined
Euclidean norm after averaging in azimuth, uniformly in the dimension. -/
theorem bilinear_words_integrable_vector (hp : Parameters p γ s N) (A : AngularLaw s N) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {ι : Type*} [Fintype ι] {G : ι → Vel → ℝ} {h : Gas} {x v : Vel} {i j Cg Ch : ℝ},
    0 ≤ Cg → 0 ≤ Ch → 0 ≤ i → 0 ≤ j → i + j ≤ (ell p γ s : ℝ) →
    (∀ b, AEMeasurable (G b) volume) → Measurable (h t x) →
    (∀ z, ‖pack G z‖ ≤ Cg * bracket z ^ i * W p t x z) →
    (N = true → ContDiff ℝ 2 (fun z : Vel × Vel => h t z.1 z.2)) →
    (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) → ∀ w,
      |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
    let B := C * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v
    (∀ n : ℕ, 0 < n → CompensatedVector (radialWord γ n l) (A.μn n) G (h t x) v B) ∧
      CompensatedVector (fun r => r ^ γ) A.μ G (h t x) v B := by
  obtain ⟨C,hC,hc⟩ := bilinear_integrable_vector hp A
  obtain ⟨D,hD,hd⟩ := word_taylor hp
  obtain ⟨K,hK,hk,hlim⟩ := common_control hp l
  refine ⟨C * K * D, by positivity, ?_⟩
  intro t ht ht' ι _ G h x v i j Cg Ch hCg hCh hi hj hij hmg hmh hg hf hZ B
  obtain ⟨h₁,h₂⟩ := hd (v := v) ht hCh hj (by linarith) hf hZ
  have hbound {μ : Measure ℝ} {a : ℝ → ℝ} (hμ : μ ≤ A.μ) (ha : RadialControl a γ K) :
      CompensatedVector a μ G (h t x) v B := by
    have he : B = C * K * Cg * (D * Ch) * collisionWeight p γ s A t x v *
        bracket v ^ (i+j) * W p t x v := by unfold B; ring
    rw [he]
    exact hc hμ ha ht ht' hCg (by positivity) hi hj hij hmg hmh hg h₁ h₂
  exact ⟨fun n hn => hbound (A.μn_le n) (hk n hn), hbound le_rfl hlim⟩

end Boltzmann
