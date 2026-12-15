module

public import BoltzmannBlowup.Torus.Regularity.DistantGeometry

/-!
# Jet bound of the integrand of the distant gain (§3.2, `eq:dergain`)

`distant_jet`: with the position directions rescaled by `D(v)⁻¹`, the phase
derivatives of order `j ≤ 8` of the integrand `distantPhiF F G` of
`Regularity.DistantGeometry` are bounded by
`A ∑_{i ≤ j} a_F(i) a_G(j-i) |ũ|⁻² W_*(fast) W_*(slow) (D(slow)/D(v) + 1)⁸`,
where `a_F(k)`, `a_G(k)` bound the rescaled derivatives of order `≤ k` of
the inputs relative to `W_*`. The fast input is only differentiated in the
`Z` directions (its free-transport position is frozen), the slow input costs
`D(slow)/D(v)` per derivative, and the kernel and cutoffs have bounded
derivatives in the scaled variables (`carleman_geo_bound`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

private theorem distant_scale_le {lam k ℓ CG c1 : ℝ} {i : ℕ} (hl : 1 ≤ lam) (hi : 1 ≤ i)
    (hk : k ≤ lam) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ c1 * lam⁻¹) (hCG : 1 ≤ CG) (hc1 : 1 ≤ c1) :
    k * (CG * ℓ ^ i) ≤ (CG * c1) ^ i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hl0 : 0 < lam := by linarith
  have hinv : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hp : ℓ ^ (j + 1) ≤ (c1 * lam⁻¹) ^ (j + 1) := pow_le_pow_left₀ hℓ0 hℓ _
  have e : (c1 * lam⁻¹) ^ (j + 1) = c1 ^ (j + 1) * lam⁻¹ ^ j * lam⁻¹ := by ring
  have hlj : lam⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hCGp : CG ≤ CG ^ (j + 1) := le_self_pow₀ hCG (by omega)
  have hc1p : 1 ≤ c1 ^ (j + 1) := one_le_pow₀ hc1
  have hk0 : k ≤ lam := hk
  calc k * (CG * ℓ ^ (j + 1)) ≤ lam * (CG * (c1 ^ (j + 1) * lam⁻¹ ^ j * lam⁻¹)) := by
        rw [← e]
        rcases le_or_gt 0 k with hk' | hk'
        · gcongr
        · have : 0 ≤ CG * ℓ ^ (j + 1) := by positivity
          have : 0 ≤ lam * (CG * (c1 * lam⁻¹) ^ (j + 1)) := by positivity
          nlinarith
    _ = CG * c1 ^ (j + 1) * lam⁻¹ ^ j * (lam * lam⁻¹) := by ring
    _ ≤ CG * c1 ^ (j + 1) * 1 * 1 := by
        rw [mul_inv_cancel₀ hl0.ne']
        gcongr
    _ ≤ CG ^ (j + 1) * c1 ^ (j + 1) := by nlinarith
    _ = (CG * c1) ^ (j + 1) := (mul_pow _ _ _).symm

private theorem distant_iter_const_sub_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 8 f) (c k : ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 8) (z : E) :
    ‖iteratedFDeriv ℝ i (fun z => c - k * f z) z‖ = |k| * ‖iteratedFDeriv ℝ i f z‖ := by
  have e : (fun z => c - k * f z) = (fun _ => c) - k • f := rfl
  have hfi : ContDiffAt ℝ i f z := hf.contDiffAt.of_le (by exact_mod_cast hi)
  rw [e, iteratedFDeriv_sub_apply (f := fun _ => c) (g := k • f) contDiffAt_const
    (show ContDiffAt ℝ i (k • f) z from hfi.const_smul k),
    iteratedFDeriv_const_of_ne (by omega), iteratedFDeriv_const_smul_apply hfi]
  simp [norm_smul]

/-- The jet of the kernel factor, composed with an affine map of norm
`≤ c₁/|ũ|` landing in `carlemanK` at the point. -/
private theorem distant_K_jet {c1 : ℝ} (hc1 : 1 ≤ c1) : ∃ CK κK : ℝ, 0 ≤ CK ∧ 1 ≤ κK ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] carlemanV3) (p0 : carlemanV3)
      (n : ℕ) (V lam : ℝ) (z : E), 1 ≤ V → 1 ≤ lam → ‖L‖ ≤ c1 * lam⁻¹ →
      (∀ z', L z' + p0 ∈ carlemanO) → L z + p0 ∈ carlemanK →
      carlemanJet (fun z => distantK n V lam (L z + p0)) z (CK * (lam ^ 2)⁻¹) κK := by
  obtain ⟨CG, hCG, hG⟩ := carleman_geo_bound
  obtain ⟨Cst, hCst, hst⟩ := carleman_st_bound
  set f8 := (Nat.factorial 8 : ℝ)
  have hf8 : 0 < f8 := by positivity
  refine ⟨CG * CG * ((f8 * Cst) * (1 + f8 * Cst)), 2 * c1 + 2 * (CG * c1), by positivity,
    by nlinarith, ?_⟩
  intro E _ _ L p0 n V lam z hV hl hL hmap hK
  have hl0 : 0 < lam := by linarith
  have hGz := fun i (hi : i ≤ 8) => hG i hi _ hK
  have hℓ0 : 0 ≤ c1 * lam⁻¹ := by positivity
  have cd1 := (carleman_affine_comp carlemanO_open carlemanG1_contDiffOn L p0 hmap).1
  have cd2 := (carleman_affine_comp carlemanO_open carlemanG2_contDiffOn L p0 hmap).1
  have cd3 := (carleman_affine_comp carlemanO_open carlemanG3_contDiffOn L p0 hmap).1
  have j1 : carlemanJet (fun z => carlemanG1 (L z + p0)) z CG (c1 * lam⁻¹) :=
    carlemanJet.affine carlemanO_open carlemanG1_contDiffOn L p0 hmap hL fun i hi => (hGz i hi).1
  have j2 : carlemanJet (fun z => carlemanG2 (L z + p0)) z CG (c1 * lam⁻¹) :=
    carlemanJet.affine carlemanO_open carlemanG2_contDiffOn L p0 hmap hL fun i hi => (hGz i hi).2.1
  have j3 : carlemanJet (fun z => carlemanG3 (L z + p0)) z CG (c1 * lam⁻¹) :=
    carlemanJet.affine carlemanO_open carlemanG3_contDiffOn L p0 hmap hL fun i hi => (hGz i hi).2.2.1
  have hstd : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  have jst : ∀ x, carlemanJet Real.smoothTransition x Cst 1 := fun x i hi => by
    rw [one_pow, mul_one]; exact hst i hi x
  have jpsi : ∀ k : ℝ, 0 ≤ k → k ≤ lam → carlemanJet (fun z => Real.smoothTransition
      (2 - k * carlemanG1 (L z + p0))) z (f8 * Cst) (1 * (CG * c1)) := by
    intro k hk0 hk1
    have := carlemanJet.comp (g := Real.smoothTransition)
      (f := fun z => 2 - k * carlemanG1 (L z + p0)) hstd
      (contDiff_const.sub (contDiff_const.mul cd1)) (z := z) (K := CG * c1) (by linarith) le_rfl
      (by positivity) (jst _) (fun i hi1 hi2 => by
        rw [distant_iter_const_sub_mul cd1 _ _ hi1 hi2, abs_of_nonneg hk0]
        exact (mul_le_mul_of_nonneg_left (j1 i hi2) hk0).trans
          (distant_scale_le hl hi1 hk1 hℓ0 le_rfl hCG hc1))
    exact this
  have hk1 : 0 ≤ lam / ((n : ℝ) + 1) ∧ lam / ((n : ℝ) + 1) ≤ lam :=
    ⟨by positivity, div_le_self hl0.le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)⟩
  have hk2 : 0 ≤ lam / (8 * V) ∧ lam / (8 * V) ≤ lam :=
    ⟨by positivity, div_le_self hl0.le (by linarith)⟩
  have jA := jpsi _ hk1.1 hk1.2
  have jB := jpsi _ hk2.1 hk2.2
  have cdA : ContDiff ℝ 8 (fun z => Real.smoothTransition
      (2 - lam / ((n : ℝ) + 1) * carlemanG1 (L z + p0))) :=
    hstd.comp (contDiff_const.sub (contDiff_const.mul cd1))
  have cdB : ContDiff ℝ 8 (fun z => Real.smoothTransition
      (2 - lam / (8 * V) * carlemanG1 (L z + p0))) :=
    hstd.comp (contDiff_const.sub (contDiff_const.mul cd1))
  have j1c : carlemanJet (fun _ : E => (1 : ℝ)) z 1 (1 * (CG * c1)) :=
    (carlemanJet.const (1 : ℝ) z).mono le_rfl (by rw [norm_one]) (by positivity) zero_le_one
  have jB' := j1c.sub contDiff_const cdB jB
  have jψ := jA.mul cdA (contDiff_const.sub cdB) (by positivity) (by positivity) jB'
  have jJ := j2.const_mul cd2 ((Real.pi * lam ^ 2)⁻¹)
  have hJ0 : |(Real.pi * lam ^ 2)⁻¹| ≤ (lam ^ 2)⁻¹ := by
    rw [abs_of_pos (by positivity)]
    gcongr
    have := Real.two_le_pi
    nlinarith [sq_nonneg lam]
  have j23 := jJ.mul (contDiff_const.mul cd2) cd3 (by positivity) (by positivity) j3
  have jK := j23.mul ((contDiff_const.mul cd2).mul cd3)
    (cdA.mul (contDiff_const.sub cdB)) (by positivity) (by positivity) jψ
  have hfun : (fun z => distantK n V lam (L z + p0)) = fun y =>
      (Real.pi * lam ^ 2)⁻¹ * carlemanG2 (L y + p0) * carlemanG3 (L y + p0) *
        (Real.smoothTransition (2 - lam / ((n : ℝ) + 1) * carlemanG1 (L y + p0)) *
          (1 - Real.smoothTransition (2 - lam / (8 * V) * carlemanG1 (L y + p0)))) := by
    funext y
    unfold distantK distantPsi
    rw [mul_div_right_comm, mul_div_right_comm lam]
  rw [hfun]
  refine jK.mono (by positivity) ?_ ?_ (by positivity)
  · have h1 : 0 ≤ CG * CG * ((f8 * Cst) * (1 + f8 * Cst)) := by positivity
    calc _ = |(Real.pi * lam ^ 2)⁻¹| * (CG * CG * ((f8 * Cst) * (1 + f8 * Cst))) := by ring
      _ ≤ (lam ^ 2)⁻¹ * (CG * CG * ((f8 * Cst) * (1 + f8 * Cst))) :=
          mul_le_mul_of_nonneg_right hJ0 h1
      _ = CG * CG * ((f8 * Cst) * (1 + f8 * Cst)) * (lam ^ 2)⁻¹ := by ring
  · have : c1 * lam⁻¹ ≤ c1 := by
      have := inv_le_one_of_one_le₀ hl
      nlinarith
    nlinarith

/-- The linear part of the fast point in the rescaled variable. -/
def distantMf (τ' Dv : ℝ) : (Vel × Vel) →L[ℝ] (Vel × Vel) :=
  (0 : (Vel × Vel) →L[ℝ] Vel).prod
    (ContinuousLinearMap.snd ℝ Vel Vel - (τ'⁻¹ * Dv⁻¹) • ContinuousLinearMap.fst ℝ Vel Vel)

/-- The linear part of the faster phase point, with the position directions rescaled by
`D⁻¹`, `D ≥ 1`, has norm at most `1 + τ⁻¹`. -/
private theorem distantMf_norm {τ' Dv : ℝ} (hτ : 0 < τ') (hDv : 1 ≤ Dv) : ‖distantMf τ' Dv‖ ≤ 1 + τ'⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hc : τ'⁻¹ * Dv⁻¹ ≤ τ'⁻¹ := by
    have : Dv⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDv
    have : 0 ≤ τ'⁻¹ := by positivity
    nlinarith
  have hD0 : 0 < Dv := by linarith
  have hc0 : 0 ≤ τ'⁻¹ * Dv⁻¹ := by positivity
  simp only [distantMf, ContinuousLinearMap.prod_apply, zero_apply,
    sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.norm_def, norm_zero]
  refine max_le (by positivity) ?_
  have h1 : ‖z.1‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_left _ _
  have h2 : ‖z.2‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_right _ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hc0]
  have : (τ'⁻¹ * Dv⁻¹) * ‖z.1‖ ≤ τ'⁻¹ * max ‖z.1‖ ‖z.2‖ :=
    mul_le_mul hc h1 (norm_nonneg _) (by positivity)
  linarith

/-- The faster phase point at a rescaled phase point is affine in the phase point. -/
private theorem distantFast_scaled (τ' Dv : ℝ) (y₀ u : Vel) (ξ : Vel × Vel) :
    distantFast τ' y₀ u (frameScale Dv⁻¹ ξ) = distantMf τ' Dv ξ + (y₀ + τ' • u, u + τ'⁻¹ • y₀) := by
  simp only [distantFast, frameScale, distantMf, ContinuousLinearMap.prod_apply,
    zero_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_add_mk, zero_add]
  refine Prod.ext rfl ?_
  simp only [smul_sub, smul_smul]
  module

/-- The fast input is only differentiated in `Z` directions: its rescaled
derivatives cost `(1 + τ⁻¹)` each, with no width factor. -/
private theorem distant_fast_jet {F : Vel × Vel → ℝ} (hF : ContDiff ℝ 8 F) {τ' Dv : ℝ} (hτ : 0 < τ')
    (hDv : 1 ≤ Dv) (y₀ u : Vel) (ξ : Vel × Vel) {i : ℕ} (hi : i ≤ 8) :
    ‖iteratedFDeriv ℝ i (fun ξ => F (distantFast τ' y₀ u (frameScale Dv⁻¹ ξ))) ξ‖ ≤
      ‖(iteratedFDeriv ℝ i F (distantFast τ' y₀ u (frameScale Dv⁻¹ ξ))).compContinuousLinearMap
        (fun _ => frameScale (D (distantFast τ' y₀ u (frameScale Dv⁻¹ ξ)).2)⁻¹)‖ * (1 + τ'⁻¹) ^ i := by
  have e : (fun ξ => F (distantFast τ' y₀ u (frameScale Dv⁻¹ ξ))) =
      fun ξ => F (distantMf τ' Dv ξ + (y₀ + τ' • u, u + τ'⁻¹ • y₀)) :=
    funext fun ξ => by rw [distantFast_scaled]
  rw [e, carleman_affine_eq hF _ _ hi ξ, ← distantFast_scaled]
  set p := distantFast τ' y₀ u (frameScale Dv⁻¹ ξ)
  set A := iteratedFDeriv ℝ i F p
  have hfix : (frameScale (D p.2)⁻¹).comp (distantMf τ' Dv) = distantMf τ' Dv := by
    refine ContinuousLinearMap.ext fun y => ?_
    simp [frameScale, distantMf]
  have hsplit : A.compContinuousLinearMap (fun _ => distantMf τ' Dv) =
      (A.compContinuousLinearMap (fun _ => frameScale (D p.2)⁻¹)).compContinuousLinearMap
        (fun _ => distantMf τ' Dv) := by
    conv_lhs => rw [← hfix]
    ext m; simp
  rw [hsplit]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (distantMf_norm hτ hDv) i)
    (norm_nonneg _)

/-- Rescaling the position by `c` and then by `c⁻¹` is the identity. -/
private theorem distant_frameScale_inv {c : ℝ} (hc : c ≠ 0) (x : Vel × Vel) :
    frameScale c⁻¹ (frameScale c x) = x := by
  simp [frameScale, smul_smul, inv_mul_cancel₀ hc]

/-- The norm of `(Lp ∘ Λ)`. -/
private theorem distantLp_comp_norm {τ' Dv : ℝ} (hτ : 0 < τ') (hDv : 1 ≤ Dv) {u : Vel} (hu : 0 < ‖u‖) :
    ‖(distantLp τ' u).comp (frameScale Dv⁻¹)‖ ≤ ‖u‖⁻¹ * τ'⁻¹ * Dv⁻¹ := by
  have hD0 : 0 < Dv := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  simp only [ContinuousLinearMap.comp_apply, distantLp, frameScale, ContinuousLinearMap.prod_apply,
    zero_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  refine max_le (by positivity) (max_le (by positivity) ?_)
  calc ‖u‖⁻¹ * τ'⁻¹ * (Dv⁻¹ * ‖z.1‖) = ‖u‖⁻¹ * τ'⁻¹ * Dv⁻¹ * ‖z.1‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The slow input: each rescaled derivative costs `C (D(slow)/D(v) + 1)`. -/
private theorem distant_slow_jet {c1 : ℝ} (hc1 : 1 ≤ c1) : ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {G : Vel × Vel → ℝ}, ContDiff ℝ 8 G → ∀ (τ' Dv : ℝ) (y₀ u y0 : Vel) (ξ : Vel × Vel),
      0 < τ' → τ' ≤ 1 → τ'⁻¹ ≤ c1 → 1 ≤ Dv → 1 ≤ ‖u‖ →
      distantPt τ' y₀ u y0 (frameScale Dv⁻¹ ξ) ∈ carlemanK → ∀ (aG : ℝ) (k : ℕ), k ≤ 8 →
      (∀ i ≤ k, ‖(iteratedFDeriv ℝ i G (distantSlow τ' y₀ u y0 (frameScale Dv⁻¹ ξ))).compContinuousLinearMap
          (fun _ => frameScale (D (distantSlow τ' y₀ u y0 (frameScale Dv⁻¹ ξ)).2)⁻¹)‖ ≤ aG) →
      ‖iteratedFDeriv ℝ k (fun ξ => G (distantSlow τ' y₀ u y0 (frameScale Dv⁻¹ ξ))) ξ‖ ≤
        (Nat.factorial k : ℝ) * aG *
          (Cs * (D (distantSlow τ' y₀ u y0 (frameScale Dv⁻¹ ξ)).2 / Dv + 1)) ^ k := by
  obtain ⟨CG, hCG, hGb⟩ := carleman_geo_bound
  refine ⟨1 + CG * c1 ^ 8, by nlinarith [pow_pos (show (0 : ℝ) < c1 by linarith) 8], ?_⟩
  intro G hG τ' Dv y₀ u y0 ξ hτ hτ1 hτc hDv hu hK aG k hk hC
  have hu0 : 0 < ‖u‖ := by linarith
  have huu : u ≠ 0 := norm_pos_iff.mp hu0
  have hD0 : 0 < Dv := by linarith
  set lam := ‖u‖ with hlam
  set Λ := frameScale Dv⁻¹ with hΛ
  set sp := distantSlow τ' y₀ u y0 (Λ ξ) with hsp
  set Ds := D sp.2 with hDs
  have hDs1 : 1 ≤ Ds := one_le_D _
  have hDs0 : Ds ≠ 0 := by linarith
  set L := (distantLp τ' u).comp Λ with hL
  set p0 := distantP0 τ' y₀ u y0 with hp0
  have hmap : ∀ z, L z + p0 ∈ carlemanO := fun z => distantPt_mem_O huu τ' y₀ y0 (Λ z)
  have hLn : ‖L‖ ≤ lam⁻¹ * τ'⁻¹ * Dv⁻¹ := distantLp_comp_norm hτ hDv hu0
  obtain ⟨cd4, hb4⟩ := carleman_affine_comp carlemanO_open carlemanG4_contDiffOn L p0 hmap
  set T : Vel →L[ℝ] (Vel × Vel) :=
    ((Ds * τ' * lam) • ContinuousLinearMap.id ℝ Vel).prod (lam • ContinuousLinearMap.id ℝ Vel)
    with hT
  set Ms : (Vel × Vel) →L[ℝ] (Vel × Vel) := (frameScale Ds).comp Λ with hMs
  set Ψ : Vel × Vel → Vel × Vel := fun ξ => Ms ξ + T (carlemanG4 (L ξ + p0)) with hΨ
  have hΨe : ∀ ξ, Ψ ξ = frameScale Ds (distantSlow τ' y₀ u y0 (Λ ξ)) := by
    intro ξ
    simp only [hΨ, hMs, hT, distantSlow, distantPt, frameScale, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply, Prod.mk_add_mk, hL, hp0, hlam]
    refine Prod.ext ?_ rfl
    simp only [smul_add, smul_smul]
    ring_nf
  have hfun : (fun ξ => G (distantSlow τ' y₀ u y0 (Λ ξ))) =
      (G ∘ frameScale Ds⁻¹) ∘ Ψ := by
    funext ξ
    simp only [Function.comp_apply, hΨe, distant_frameScale_inv hDs0]
  have hΨc : ContDiff ℝ 8 Ψ := Ms.contDiff.add (T.contDiff.comp cd4)
  rw [hfun]
  refine norm_iteratedFDeriv_comp_le (hG.comp (frameScale Ds⁻¹).contDiff) hΨc
    (by exact_mod_cast hk) ξ (fun i hi => ?_) (fun i hi1 hi2 => ?_)
  · rw [(frameScale Ds⁻¹).iteratedFDeriv_comp_right hG _ (by exact_mod_cast (hi.trans hk)),
      hΨe, distant_frameScale_inv hDs0]
    exact hC i hi
  · have hi8 : (i : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi2.trans hk
    have e : Ψ = (fun ξ => Ms ξ) + fun ξ => T (carlemanG4 (L ξ + p0)) := rfl
    have hMc : ContDiffAt ℝ i (fun ξ => Ms ξ) ξ := Ms.contDiff.contDiffAt
    have hTc' : ContDiffAt ℝ i (fun ξ => T (carlemanG4 (L ξ + p0))) ξ :=
      (T.contDiff.comp cd4).contDiffAt.of_le hi8
    rw [e, iteratedFDeriv_add_apply hMc hTc']
    have hMsn : ‖Ms‖ ≤ Ds / Dv + 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      simp only [hMs, hΛ, ContinuousLinearMap.comp_apply, frameScale,
        ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.norm_def, smul_smul,
        norm_smul, Real.norm_eq_abs]
      have h1 : ‖z.1‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_left _ _
      have h2 : ‖z.2‖ ≤ max ‖z.1‖ ‖z.2‖ := le_max_right _ _
      have h0 : 0 ≤ ‖z.1‖ := norm_nonneg _
      rw [abs_of_pos (by positivity)]
      refine max_le ?_ ?_
      · have : Ds * Dv⁻¹ = Ds / Dv := rfl
        rw [this]
        have : 0 ≤ Ds / Dv := by positivity
        nlinarith
      · have : 0 ≤ Ds / Dv := by positivity
        nlinarith
    have hM : ‖iteratedFDeriv ℝ i (fun ξ => Ms ξ) ξ‖ ≤ Ds / Dv + 1 := by
      rcases Nat.lt_or_ge i 2 with h | h
      · obtain rfl : i = 1 := by omega
        rw [show (fun ξ => Ms ξ) = (Ms : (Vel × Vel) → Vel × Vel) from rfl,
          carleman_norm_iteratedFDeriv_one_clm]
        exact hMsn
      · rw [show (fun ξ => Ms ξ) = (Ms : (Vel × Vel) → Vel × Vel) from rfl,
          carleman_iteratedFDeriv_clm Ms ξ i h, norm_zero]
        positivity
    have hTn : ‖T‖ ≤ lam * (Ds + 1) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      simp only [hT, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.id_apply, Prod.norm_def, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity), abs_of_pos hu0]
      refine max_le ?_ ?_
      · have h1 : Ds * τ' ≤ Ds + 1 := by nlinarith
        have : Ds * τ' * lam ≤ lam * (Ds + 1) := by nlinarith [mul_le_mul_of_nonneg_right h1 hu0.le]
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · have : lam ≤ lam * (Ds + 1) := by nlinarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have h4 : ‖iteratedFDeriv ℝ i (fun ξ => carlemanG4 (L ξ + p0)) ξ‖ ≤
        CG * (lam⁻¹ * τ'⁻¹ * Dv⁻¹) ^ i :=
      (hb4 i (hi2.trans hk) ξ).trans (mul_le_mul ((hGb i (hi2.trans hk) _ hK).2.2.2)
        (pow_le_pow_left₀ (norm_nonneg _) hLn i) (by positivity) (by positivity))
    have hTc : ‖iteratedFDeriv ℝ i (fun ξ => T (carlemanG4 (L ξ + p0))) ξ‖ ≤
        lam * (Ds + 1) * (CG * (lam⁻¹ * τ'⁻¹ * Dv⁻¹) ^ i) := by
      have := T.norm_iteratedFDeriv_comp_left (f := fun ξ => carlemanG4 (L ξ + p0)) (x := ξ)
        cd4.contDiffAt hi8
      exact this.trans (mul_le_mul hTn h4 (norm_nonneg _) (by positivity))
    -- the scalar estimate
    have hsc : lam * (Ds + 1) * (CG * (lam⁻¹ * τ'⁻¹ * Dv⁻¹) ^ i) ≤
        CG * c1 ^ 8 * (Ds / Dv + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have ha : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
      have hd : Dv⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDv
      have hb0 : 0 ≤ τ'⁻¹ := by positivity
      have e1 : (lam⁻¹ * τ'⁻¹ * Dv⁻¹) ^ (m + 1) =
          (lam⁻¹ * Dv⁻¹) * (lam⁻¹ ^ m * Dv⁻¹ ^ m) * τ'⁻¹ ^ (m + 1) := by ring
      have hp1 : lam⁻¹ ^ m * Dv⁻¹ ^ m ≤ 1 :=
        (mul_le_mul (pow_le_one₀ (by positivity) ha) (pow_le_one₀ (by positivity) hd)
          (by positivity) zero_le_one).trans_eq (one_mul 1)
      have hp2 : τ'⁻¹ ^ (m + 1) ≤ c1 ^ 8 :=
        (pow_le_pow_left₀ hb0 hτc _).trans (pow_le_pow_right₀ hc1 (by omega))
      have e2 : lam * (Ds + 1) * (lam⁻¹ * Dv⁻¹) = (Ds + 1) * Dv⁻¹ := by
        field_simp
      have e3 : (Ds + 1) * Dv⁻¹ ≤ Ds / Dv + 1 := by
        rw [add_mul, one_mul, div_eq_mul_inv]; linarith
      rw [e1]
      calc lam * (Ds + 1) * (CG * (lam⁻¹ * Dv⁻¹ * (lam⁻¹ ^ m * Dv⁻¹ ^ m) * τ'⁻¹ ^ (m + 1)))
          = CG * (lam * (Ds + 1) * (lam⁻¹ * Dv⁻¹)) * (lam⁻¹ ^ m * Dv⁻¹ ^ m) *
              τ'⁻¹ ^ (m + 1) := by ring
        _ ≤ CG * (Ds / Dv + 1) * 1 * c1 ^ 8 := by
            rw [e2]
            gcongr
        _ = _ := by ring
    have hK1 : 1 ≤ (1 + CG * c1 ^ 8) * (Ds / Dv + 1) := by
      have : 0 ≤ CG * c1 ^ 8 := by positivity
      have : 0 ≤ Ds / Dv := by positivity
      nlinarith
    calc ‖iteratedFDeriv ℝ i (fun ξ => Ms ξ) ξ + iteratedFDeriv ℝ i
          (fun ξ => T (carlemanG4 (L ξ + p0))) ξ‖
        ≤ (Ds / Dv + 1) + CG * c1 ^ 8 * (Ds / Dv + 1) :=
          (norm_add_le _ _).trans (add_le_add hM (hTc.trans hsc))
      _ = (1 + CG * c1 ^ 8) * (Ds / Dv + 1) := by ring
      _ ≤ ((1 + CG * c1 ^ 8) * (Ds / Dv + 1)) ^ i := le_self_pow₀ hK1 (by omega)

private theorem distant_coef_nonneg {F : Vel × Vel → ℝ} {a : ℕ → ℝ} {t : ℝ}
    (h : ∀ k ≤ 8, ∀ i ≤ k, ∀ z : Vel × Vel, ‖(iteratedFDeriv ℝ i F z).compContinuousLinearMap
        (fun _ => frameScale (D z.2)⁻¹)‖ ≤ a k * Wstar t (z.1 - τ t • z.2) z.2)
    {k : ℕ} (hk : k ≤ 8) : 0 ≤ a k := by
  have h1 := h k hk 0 (Nat.zero_le _) 0
  have hW := Wstar_pos t ((0 : Vel × Vel).1 - τ t • (0 : Vel × Vel).2) (0 : Vel × Vel).2
  by_contra hneg
  have : a k * Wstar t ((0 : Vel × Vel).1 - τ t • (0 : Vel × Vel).2) (0 : Vel × Vel).2 < 0 :=
    mul_neg_of_neg_of_pos (not_le.mp hneg) hW
  linarith [norm_nonneg ((iteratedFDeriv ℝ 0 F 0).compContinuousLinearMap
    (fun _ => frameScale (D (0 : Vel × Vel).2)⁻¹))]

/-- The jet bound of the integrand of the distant gain, with the position
directions rescaled by `D(v)⁻¹`. -/
theorem distant_jet {S : ℝ} (hS : S < 1) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {F G : Vel × Vel → ℝ}, ContDiff ℝ 8 F → ContDiff ℝ 8 G →
    ∀ (aF aG : ℕ → ℝ) (t : ℝ), t ∈ Icc 0 S →
    (∀ k ≤ 8, ∀ i ≤ k, ∀ z : Vel × Vel, ‖(iteratedFDeriv ℝ i F z).compContinuousLinearMap
        (fun _ => frameScale (D z.2)⁻¹)‖ ≤ aF k * Wstar t (z.1 - τ t • z.2) z.2) →
    (∀ k ≤ 8, ∀ i ≤ k, ∀ z : Vel × Vel, ‖(iteratedFDeriv ℝ i G z).compContinuousLinearMap
        (fun _ => frameScale (D z.2)⁻¹)‖ ≤ aG k * Wstar t (z.1 - τ t • z.2) z.2) →
    ∀ (V : ℝ), 1 ≤ V → ∀ (n : ℕ) (y₀ u y0 : Vel) (w : Vel × Vel), 1 ≤ ‖u‖ →
    distantPt (τ t) y₀ u y0 w ∈ carlemanK → ∀ j ≤ 8,
      ‖(iteratedFDeriv ℝ j (distantPhiF F G (τ t) V n y₀ u y0) w).compContinuousLinearMap
          (fun _ => frameScale (D w.2)⁻¹)‖ ≤
        A * (∑ i ∈ Finset.range (j + 1), aF i * aG (j - i)) * (‖u‖ ^ 2)⁻¹ *
          Wstar t (w.1 - τ t • w.2) (distantFast (τ t) y₀ u w).2 *
          Wstar t (w.1 - τ t • w.2) (distantSlow (τ t) y₀ u y0 w).2 *
          (D (distantSlow (τ t) y₀ u y0 w).2 / D w.2 + 1) ^ 8 := by
  have hS0 : 0 < 1 - S := by linarith
  set c1 := (1 - S)⁻¹ + 1 with hc1_def
  have hc1 : 1 ≤ c1 := by have : 0 < (1 - S)⁻¹ := by positivity
                          linarith
  obtain ⟨CK, κK, hCK, hκK, hKj⟩ := distant_K_jet hc1
  obtain ⟨Cs, hCs, hSj⟩ := distant_slow_jet hc1
  set f8 := (Nat.factorial 8 : ℝ)
  refine ⟨256 * CK * (κK + c1) ^ 8 * f8 * Cs ^ 8, by positivity, ?_⟩
  intro F G hF hG aF aG t ht hFb hGb V hV n y₀ u y0 w hu hKw j hj
  have hτ1 : τ t ≤ 1 := by unfold τ; linarith [ht.1]
  have hτS : 1 - S ≤ τ t := by unfold τ; linarith [ht.2]
  have hτ0 : 0 < τ t := lt_of_lt_of_le hS0 hτS
  have hτinv : (τ t)⁻¹ ≤ c1 := by
    have : (τ t)⁻¹ ≤ (1 - S)⁻¹ := inv_anti₀ hS0 hτS
    linarith
  have hτc : 1 + (τ t)⁻¹ ≤ c1 := by
    have : (τ t)⁻¹ ≤ (1 - S)⁻¹ := inv_anti₀ hS0 hτS
    linarith
  have hu0 : 0 < ‖u‖ := by linarith
  have huu : u ≠ 0 := norm_pos_iff.mp hu0
  set τ' := τ t with hτ'
  set Dv := D w.2 with hDv
  have hDv1 : 1 ≤ Dv := one_le_D _
  have hDv0 : Dv ≠ 0 := by linarith
  set Λ := frameScale Dv⁻¹ with hΛ
  set ξ₀ := frameScale Dv w with hξ₀
  have hΛξ : Λ ξ₀ = w := by rw [hΛ, hξ₀]; exact distant_frameScale_inv hDv0 w
  have hf := distantPhiF_contDiff hF hG huu τ' V n y₀ y0
  have hj8 : (j : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
  have key := Λ.iteratedFDeriv_comp_right hf ξ₀ hj8
  rw [hΛξ] at key
  rw [← key]
  -- the three factors
  set L := (distantLp τ' u).comp Λ with hL
  set p0 := distantP0 τ' y₀ u y0 with hp0
  set Kt : Vel × Vel → ℝ := fun ξ => distantK n V ‖u‖ (L ξ + p0) with hKt
  set Ft : Vel × Vel → ℝ := fun ξ => F (distantFast τ' y₀ u (Λ ξ)) with hFt
  set Gt : Vel × Vel → ℝ := fun ξ => G (distantSlow τ' y₀ u y0 (Λ ξ)) with hGt
  have hfun : distantPhiF F G τ' V n y₀ u y0 ∘ Λ = fun ξ => Kt ξ * Ft ξ * Gt ξ := rfl
  rw [hfun]
  have hmap : ∀ z, L z + p0 ∈ carlemanO := fun z => distantPt_mem_O huu τ' y₀ y0 (Λ z)
  have cdK : ContDiff ℝ 8 Kt :=
    (carleman_affine_comp carlemanO_open (distantK_contDiffOn n V ‖u‖) L p0 hmap).1
  have cdF : ContDiff ℝ 8 Ft := hF.comp ((distantFast_contDiff τ' y₀ u).comp Λ.contDiff)
  have cdG : ContDiff ℝ 8 Gt := hG.comp ((distantSlow_contDiff huu τ' y₀ y0).comp Λ.contDiff)
  have hLn : ‖L‖ ≤ c1 * ‖u‖⁻¹ := by
    refine (distantLp_comp_norm hτ0 hDv1 hu0).trans ?_
    have h1 : Dv⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDv1
    have : ‖u‖⁻¹ * τ'⁻¹ * Dv⁻¹ ≤ ‖u‖⁻¹ * τ'⁻¹ := by
      have : 0 ≤ ‖u‖⁻¹ * τ'⁻¹ := by positivity
      nlinarith
    calc _ ≤ ‖u‖⁻¹ * τ'⁻¹ := this
      _ ≤ ‖u‖⁻¹ * c1 := mul_le_mul_of_nonneg_left hτinv (by positivity)
      _ = c1 * ‖u‖⁻¹ := mul_comm _ _
  have hKpt : L ξ₀ + p0 ∈ carlemanK := by
    show distantPt τ' y₀ u y0 (Λ ξ₀) ∈ carlemanK
    rw [hΛξ]; exact hKw
  have jK := hKj L p0 n V ‖u‖ ξ₀ hV hu hLn hmap hKpt
  -- the fast factor
  set fp := distantFast τ' y₀ u w with hfp
  set sp := distantSlow τ' y₀ u y0 w with hsp
  set Wf := Wstar t (w.1 - τ' • w.2) fp.2 with hWf
  set Ws := Wstar t (w.1 - τ' • w.2) sp.2 with hWs
  have hWf0 : 0 < Wf := Wstar_pos _ _ _
  have hWs0 : 0 < Ws := Wstar_pos _ _ _
  have haF : ∀ k ≤ 8, 0 ≤ aF k := fun k hk => distant_coef_nonneg hFb hk
  have haG : ∀ k ≤ 8, 0 ≤ aG k := fun k hk => distant_coef_nonneg hGb hk
  have jF : ∀ k ≤ 8, ∀ i ≤ k, ‖iteratedFDeriv ℝ i Ft ξ₀‖ ≤ aF k * Wf * c1 ^ i := by
    intro k hk i hi
    have h1 := distant_fast_jet hF hτ0 hDv1 y₀ u ξ₀ (hi.trans hk)
    rw [hΛξ] at h1
    have h2 := hFb k hk i hi fp
    rw [hfp, distantFast_pos hτ0.ne'] at h2
    refine h1.trans (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) hτc i) (by positivity)
      (by have := haF k hk; positivity))
  -- the slow factor
  have jG : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k Gt ξ₀‖ ≤
      (Nat.factorial k : ℝ) * (aG k * Ws) * (Cs * (D sp.2 / Dv + 1)) ^ k := by
    intro k hk
    have hKpt' : distantPt τ' y₀ u y0 (frameScale Dv⁻¹ ξ₀) ∈ carlemanK := hKpt
    have h1 := hSj hG τ' Dv y₀ u y0 ξ₀ hτ0 hτ1 hτinv hDv1 hu hKpt' (aG k * Ws) k hk
      (fun i hi => by
        rw [show frameScale Dv⁻¹ ξ₀ = w from hΛξ]
        have h2 := hGb k hk i hi sp
        rwa [hsp, distantSlow_pos] at h2)
    rw [show frameScale Dv⁻¹ ξ₀ = w from hΛξ] at h1
    exact h1
  -- Leibniz for the kernel and the fast factor
  have jKF : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i (fun ξ => Kt ξ * Ft ξ) ξ₀‖ ≤
      CK * (‖u‖ ^ 2)⁻¹ * (aF i * Wf) * (κK + c1) ^ i := by
    intro i hi
    refine (norm_iteratedFDeriv_mul_le cdK cdF ξ₀ (by exact_mod_cast hi)).trans ?_
    calc ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * ‖iteratedFDeriv ℝ m Kt ξ₀‖ *
          ‖iteratedFDeriv ℝ (i - m) Ft ξ₀‖
        ≤ ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * (CK * (‖u‖ ^ 2)⁻¹ * κK ^ m) *
            (aF i * Wf * c1 ^ (i - m)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have := Finset.mem_range.mp hm
          exact mul_le_mul (mul_le_mul_of_nonneg_left (jK m (by omega)) (by positivity))
            (jF i hi (i - m) (by omega)) (norm_nonneg _) (by positivity)
      _ = CK * (‖u‖ ^ 2)⁻¹ * (aF i * Wf) * (κK + c1) ^ i := by
          rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
  -- the product
  refine (norm_iteratedFDeriv_mul_le (cdK.mul cdF) cdG ξ₀ (n := j) hj8).trans ?_
  set X := D sp.2 / Dv + 1 with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ D sp.2 / Dv := div_nonneg (by linarith [one_le_D sp.2]) (by linarith)
    linarith
  have hκ1 : 1 ≤ κK + c1 := by linarith
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : ((j.choose i : ℕ) : ℝ) ≤ 256 := by
    have := Nat.choose_le_two_pow j i
    have h8 : 2 ^ j ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hj
    have : j.choose i ≤ 256 := this.trans (h8.trans (by norm_num))
    exact_mod_cast this
  have hfac : ((j - i).factorial : ℝ) ≤ f8 := by
    have : (j - i).factorial ≤ Nat.factorial 8 := Nat.factorial_le (by omega)
    show ((j - i).factorial : ℝ) ≤ (Nat.factorial 8 : ℝ)
    exact_mod_cast this
  have hp1 : (κK + c1) ^ i ≤ (κK + c1) ^ 8 := pow_le_pow_right₀ hκ1 (by omega)
  have hp2 : (Cs * X) ^ (j - i) ≤ Cs ^ 8 * X ^ 8 := by
    rw [← mul_pow]
    exact pow_le_pow_right₀ (by nlinarith) (by omega)
  have hai := haF i (by omega)
  have haj := haG (j - i) (by omega)
  have e1 := jKF i (by omega)
  have e2 := jG (j - i) (by omega)
  calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun ξ => Kt ξ * Ft ξ) ξ₀‖ *
        ‖iteratedFDeriv ℝ (j - i) Gt ξ₀‖
      ≤ 256 * (CK * (‖u‖ ^ 2)⁻¹ * (aF i * Wf) * (κK + c1) ^ 8) *
          (f8 * (aG (j - i) * Ws) * (Cs ^ 8 * X ^ 8)) := by
        refine mul_le_mul (mul_le_mul hch (e1.trans ?_) (norm_nonneg _) (by norm_num))
          (e2.trans ?_) (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_left hp1 (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hp2
            (by positivity) (by positivity)
    _ = 256 * CK * (κK + c1) ^ 8 * f8 * Cs ^ 8 * (aF i * aG (j - i)) * (‖u‖ ^ 2)⁻¹ * Wf * Ws *
          X ^ 8 := by ring

end BoltzmannBlowup.Torus
