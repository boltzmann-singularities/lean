module

public import Boltzmann.Construction.RealWeights
public import Boltzmann.Fast.Vector

/-!
# Uniform weighted bilinear estimates with real powers

Equation (4.4) `eq:bilin` holds for arbitrary nonnegative powers i and j
with sum at most ℓ. This version has one constant for all such powers
and finite vector dimensions. The cutoff case only needs continuity in
velocity of the second profile. In the noncutoff case, the phase
smoothness required here is available for every commuted profile.

Main declarations
* `bilinear_real`
* `bilinear_real_vector`
* `radialWord_one_pos`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Geometry
open scoped ContDiff

variable {p γ s : ℝ} {N : Bool}

private theorem power_hessian (hp : Parameters p γ s N) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {t : ℝ} {h : Gas} {x v : Vel} {j Ch : ℝ},
    t ∈ Icc (0 : ℝ) 2 → ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) →
    0 ≤ Ch → 0 ≤ j → j ≤ (ell p γ s : ℝ) →
    (∀ I : List TransportField, I.length ≤ 2 → ∀ w : Vel,
      |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
    ∀ w : Vel, ‖w-v‖ ≤ L x v / 16 →
      ‖iteratedFDeriv ℝ 2 (h t x) w‖ ≤ D * Ch * bracket v ^ j * W p t x v / L x v ^ 2 := by
  let C := (17 / 16 : ℝ) ^ ell p γ s * localWeightBound p
  have hC : 0 < C := by unfold C localWeightBound; positivity
  refine ⟨1 + 27648*C, by linarith, ?_⟩
  intro t h x v j Ch ht hf hCh hj hj' hZ w hw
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
  have h₂ := velocity_hessian_of_words ht hf hw (by positivity)
    (fun Z => (hZ [Z] (by simp) w).trans hu)
    (fun Z Y => (hZ [Y,Z] le_rfl w).trans hu)
  exact h₂.trans (div_le_div_of_nonneg_right (by
    linarith only [show 0 ≤ Ch * bracket v ^ j * W p t x v by positivity]) (sq_nonneg _))

/-- Scalar form of (4.4), uniform in the choice of real exponents. -/
theorem bilinear_real (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
    ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {x v : Vel} {i j Cg Ch : ℝ} {g : Vel → ℝ} {h : Gas},
    0 ≤ Cg → 0 ≤ Ch → 0 ≤ i → 0 ≤ j →
    (∀ z, |g z| ≤ Cg * bracket z ^ i * W p t x z) →
    Continuous (h t x) → (N = true → ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2)) →
    (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) → ∀ w : Vel,
      |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
    i + j ≤ (ell p γ s : ℝ) →
    |carleman a μ g (h t x) v| ≤ C * K * Cg * Ch * collisionWeight p γ s A t x v *
      bracket v ^ (i+j) * W p t x v := by
  obtain ⟨C,hC,hc⟩ := PowerBound.cost hp A
  obtain ⟨D,hD,hd⟩ := power_hessian hp
  have hD' := zero_lt_one.trans_le hD
  refine ⟨C*D, by positivity, ?_⟩
  intro μ hμ a K ha t ht ht' x v i j Cg Ch g f hCg hCh hi hj hg hf hf' hZ hij
  have hG : PowerBound p i t x Cg (fun z => |g z|) := ⟨hi,hCg,fun _ => abs_nonneg _,hg⟩
  have hH : PowerBound p j t x (D*Ch) (fun w => ‖f t x w‖) := by
    refine ⟨hj, by positivity,fun _ => norm_nonneg _,fun w => ?_⟩
    have hV := bracket_pos w
    exact (hZ [] (Nat.zero_le _) w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCh hD) (by positivity))
      (W_pos _ _ _ _).le)
  have hK := ha.nonneg
  have hv := bracket_pos v
  have hW := W_pos p t x v
  have hE := zero_lt_one.trans_le (one_le_collisionWeight p γ s A t x v)
  apply abs_carleman_le (by positivity)
  refine (hc hμ ha ht ht' hG hH hf ?_ hij).trans_eq (congrArg ENNReal.ofReal (by ring))
  intro hN
  simp only [hN, ↓reduceIte] at hZ
  exact ⟨((hf' hN).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id),
    hd ht (hf' hN) hCh hj (by linarith) hZ⟩

/-- Vector form of (4.4), uniform in the finite dimension and valid
for every radial coefficient controlled by (4.1). -/
theorem bilinear_real_vector (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
    ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {ι : Type*} [Fintype ι] {x v : Vel} {i j Cg Ch : ℝ} {G : ι → Vel → ℝ} {h : Gas},
    0 ≤ Cg → 0 ≤ Ch → 0 ≤ i → 0 ≤ j →
    (∀ z, ‖pack G z‖ ≤ Cg * bracket z ^ i * W p t x z) →
    Continuous (h t x) → (N = true → ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2)) →
    (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) → ∀ w : Vel,
      |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
    i + j ≤ (ell p γ s : ℝ) →
    ‖pack (fun k => carleman a μ (G k) (h t x)) v‖ ≤
      C * K * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v := by
  obtain ⟨C,hC,hb⟩ := bilinear_real hp A
  refine ⟨C,hC,?_⟩
  intro μ hμ a K ha t ht ht' ι _ x v i j Cg Ch G f hCg hCh hi hj hg hf hf' hZ hij
  let Q := fun k => carleman a μ (G k) (f t x)
  have hK := ha.nonneg
  have hW := W_pos p t x v
  have hV := bracket_pos v
  have hE := zero_lt_one.trans_le (one_le_collisionWeight p γ s A t x v)
  change ‖pack Q v‖ ≤ _
  rcases (norm_nonneg (pack Q v)).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  have hpair (z : Vel) :
      |∑ k, Q k v * G k z| ≤ ‖pack Q v‖ * Cg * bracket z ^ i * W p t x z := by
    have h := abs_real_inner_le_norm (pack Q v) (pack G z)
    rw [pack_inner] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _))).trans_eq (by ring)
  apply (mul_le_mul_iff_right₀ hz).mp
  have he : ‖pack Q v‖ ^ 2 = carleman a μ (fun z => ∑ k, Q k v * G k z) (f t x) v :=
    carleman_pack_sq _ _ _ _ _
  rw [← sq, he]
  apply (le_abs_self _).trans
  exact (hb hμ ha ht ht' (by positivity) hCh hi hj hpair hf hf' hZ hij).trans_eq (by ring)

/-- The first radial polynomial is strictly positive at all positive speeds
as stated after (4.1). At zero the lower bound may vanish. -/
theorem radialWord_one_pos {n r : ℝ} (hγ : -3 < γ) (hn : 0 < n) (hr : 0 < r) :
    0 < radialWord γ n 1 r := by
  rw [radialWord_eq_polynomial γ hn hr]
  apply mul_pos (radialApprox_pos γ hn hr)
  have ht : r / (r + n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rcases le_total γ 0 with h | h
  · simp [radialPolynomial, max_eq_right h]; linarith
  simp [radialPolynomial, max_eq_left h]
  nlinarith

end Boltzmann
