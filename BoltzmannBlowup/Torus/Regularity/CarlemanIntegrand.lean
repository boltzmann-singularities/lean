module

public import BoltzmannBlowup.Torus.Regularity.CarlemanJet

/-!
# The differentiated integrand of the distant gain (§3.2, `eq:dergain`)

`carlemanPhiF g t n m η u y₀` is, as a function of the phase point `z = (x, v)`,
the integrand of the truncated gain difference `gainRegTrunc m - gainRegTrunc n`
in Carleman's frame with the faster outgoing velocity `ũ = u` held fixed in
the moving frame, written through the scaled geometry of `Regularity.CarlemanGeometry`
and localised by the cutoff `η`. Its jets are bounded by
`M² |ũ|⁻² W_*(fast) W_*(slow) (2D(slow)+1)⁸` (`carleman_phiF_jet`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The linear part of the scaled variables, `z ↦ (0, 0, (x/τ + v)/|ũ|)`. -/
def carlemanLp (τ' : ℝ) (u : Vel) : (Vel × Vel) →L[ℝ] carlemanV3 :=
  (0 : (Vel × Vel) →L[ℝ] Vel).prod ((0 : (Vel × Vel) →L[ℝ] Vel).prod
    (‖u‖⁻¹ • (τ'⁻¹ • ContinuousLinearMap.fst ℝ Vel Vel + ContinuousLinearMap.snd ℝ Vel Vel)))

/-- The constant part of the scaled variables, `(â, y₀/|ũ|, 0)`. -/
def carlemanP0 (u y0 : Vel) : carlemanV3 := (carlemanN u, ‖u‖⁻¹ • y0, 0)

/-- Evaluation of `carlemanLp`. -/
theorem carlemanLp_apply (τ' : ℝ) (u y0 : Vel) (z : Vel × Vel) :
    carlemanLp τ' u z + carlemanP0 u y0 = (carlemanN u, ‖u‖⁻¹ • y0, ‖u‖⁻¹ • (τ'⁻¹ • z.1 + z.2)) := by
  simp [carlemanLp, carlemanP0]

/-- Operator norm bound of `carlemanLp`. -/
private theorem carlemanLp_norm {τ' : ℝ} (hτ : 0 < τ') (u : Vel) : ‖carlemanLp τ' u‖ ≤ ‖u‖⁻¹ * (τ'⁻¹ + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  simp only [carlemanLp, ContinuousLinearMap.prod_apply, zero_apply, smul_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.norm_def, norm_zero]
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h3 : ‖‖u‖⁻¹ • (τ'⁻¹ • z.1 + z.2)‖ ≤ ‖u‖⁻¹ * (τ'⁻¹ + 1) * ‖z‖ := by
    rw [norm_smul, norm_inv, norm_norm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hτ]
    have : 0 ≤ τ'⁻¹ := by positivity
    nlinarith
  refine max_le (by positivity) (max_le (by positivity) h3)

/-- The parametrised point `carlemanLp τ u z + carlemanP0 u y0` lies in `carlemanO`. -/
theorem carleman_map_O {u : Vel} (hu : u ≠ 0) (τ' : ℝ) (y0 : Vel) :
    ∀ z, carlemanLp τ' u z + carlemanP0 u y0 ∈ carlemanO := by
  intro z
  show (1 : ℝ) / 2 < ‖(carlemanLp τ' u z + carlemanP0 u y0).1‖
  rw [carlemanLp_apply, carlemanN_norm hu]
  norm_num

/-- The integrand of the gain difference in the scaled frame. -/
def carlemanPhiF (g : Gas) (t : ℝ) (n m : ℕ) (η : Vel × Vel → ℝ) (u y0 : Vel) (z : Vel × Vel) : ℝ :=
  η z * (2 / (Real.pi * ‖u‖ ^ 2) * carlemanG2 (carlemanLp (τ t) u z + carlemanP0 u y0)) *
    carlemanG3 (carlemanLp (τ t) u z + carlemanP0 u y0) *
    (Real.smoothTransition (2 - ‖u‖ / ((m : ℝ) + 1) * carlemanG1 (carlemanLp (τ t) u z + carlemanP0 u y0)) -
      Real.smoothTransition (2 - ‖u‖ / ((n : ℝ) + 1) *
        carlemanG1 (carlemanLp (τ t) u z + carlemanP0 u y0))) *
    g t z.1 (u - (τ t)⁻¹ • z.1) *
    g t z.1 (z.2 + ‖u‖ • carlemanG4 (carlemanLp (τ t) u z + carlemanP0 u y0))

/-- The slow phase point `(x, v + |ũ| g₄)`. -/
def carlemanSlow (t : ℝ) (u y0 : Vel) (z : Vel × Vel) : Vel × Vel :=
  (z.1, z.2 + ‖u‖ • carlemanG4 (carlemanLp (τ t) u z + carlemanP0 u y0))

private theorem carleman_scale_le {lam k ℓ CG c1 : ℝ} {i : ℕ} (hl : 1 ≤ lam) (hi : 1 ≤ i)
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
  calc k * (CG * ℓ ^ (j + 1)) ≤ lam * (CG * (c1 ^ (j + 1) * lam⁻¹ ^ j * lam⁻¹)) := by
        rw [← e]; gcongr
    _ = CG * c1 ^ (j + 1) * lam⁻¹ ^ j * (lam * lam⁻¹) := by ring
    _ ≤ CG * c1 ^ (j + 1) * 1 * 1 := by
        rw [mul_inv_cancel₀ hl0.ne']
        gcongr
    _ ≤ CG ^ (j + 1) * c1 ^ (j + 1) := by nlinarith
    _ = (CG * c1) ^ (j + 1) := (mul_pow _ _ _).symm

private theorem carleman_iter_const_sub_mul {f : Vel × Vel → ℝ} (hf : ContDiff ℝ 8 f) (c k : ℝ)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 8) (z : Vel × Vel) :
    ‖iteratedFDeriv ℝ i (fun z => c - k * f z) z‖ = |k| * ‖iteratedFDeriv ℝ i f z‖ := by
  have e : (fun z => c - k * f z) = (fun _ => c) - k • f := rfl
  have hfi : ContDiffAt ℝ i f z := hf.contDiffAt.of_le (by exact_mod_cast hi)
  rw [e, iteratedFDeriv_sub_apply (f := fun _ => c) (g := k • f) contDiffAt_const
    (show ContDiffAt ℝ i (k • f) z from hfi.const_smul k),
    iteratedFDeriv_const_of_ne (by omega), iteratedFDeriv_const_smul_apply hfi]
  simp [norm_smul]

/-- The inclusion of the second factor has norm at most one. -/
private theorem carleman_inr_norm_le : ‖ContinuousLinearMap.inr ℝ Vel Vel‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  simp [Prod.norm_def]

/-- The movingFrame of a phase-smooth density is smooth. -/
private theorem carleman_movingFrame_contDiff {g : Gas} {t : ℝ}
    (hc : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2)) : ContDiff ℝ 8 (movingFrame g t) := by
  have : movingFrame g t = (fun z : Vel × Vel => g t z.1 z.2) ∘
      (fun w : Vel × Vel => (w.1 - τ t • w.2, w.2)) := rfl
  rw [this]
  exact hc.comp ((contDiff_fst.sub (contDiff_snd.const_smul (τ t))).prodMk contDiff_snd)

section Phi

variable {g : Gas} {t : ℝ} {u : Vel} (y0 : Vel)

private theorem carleman_geo_cd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : carlemanV3 → G} (hf : ContDiffOn ℝ 8 f carlemanO) (hu : u ≠ 0) :
    ContDiff ℝ 8 (fun z : Vel × Vel => f (carlemanLp (τ t) u z + carlemanP0 u y0)) :=
  (carleman_affine_comp carlemanO_open hf _ _ (carleman_map_O hu (τ t) y0)).1

/-- The slow phase point is smooth. -/
private theorem carlemanSlow_contDiff (hu : u ≠ 0) : ContDiff ℝ 8 (carlemanSlow t u y0) := by
  unfold carlemanSlow
  exact contDiff_fst.prodMk (contDiff_snd.add
    ((carleman_geo_cd (t := t) y0 carlemanG4_contDiffOn hu).const_smul ‖u‖))

/-- The integrand is smooth in the phase point. -/
theorem carlemanPhiF_contDiff {η : Vel × Vel → ℝ} (hη : ContDiff ℝ 8 η)
    (hc : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2)) (hu : u ≠ 0) (n m : ℕ) :
    ContDiff ℝ 8 (carlemanPhiF g t n m η u y0) := by
  have hst : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 := carleman_geo_cd (t := t) y0 carlemanG1_contDiffOn hu
  have h2 := carleman_geo_cd (t := t) y0 carlemanG2_contDiffOn hu
  have h3 := carleman_geo_cd (t := t) y0 carlemanG3_contDiffOn hu
  have hF : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 (u - (τ t)⁻¹ • z.1)) :=
    hc.comp (contDiff_fst.prodMk (contDiff_const.sub (contDiff_fst.const_smul (τ t)⁻¹)))
  have hS : ContDiff ℝ 8 (fun z : Vel × Vel =>
      g t z.1 (z.2 + ‖u‖ • carlemanG4 (carlemanLp (τ t) u z + carlemanP0 u y0))) :=
    hc.comp (carlemanSlow_contDiff (t := t) y0 hu)
  unfold carlemanPhiF
  exact ((((hη.mul (contDiff_const.mul h2)).mul h3).mul
    ((hst.comp (contDiff_const.sub (contDiff_const.mul h1))).sub
      (hst.comp (contDiff_const.sub (contDiff_const.mul h1))))).mul hF).mul hS

end Phi

/-- The jet bound for the integrand. -/
theorem carleman_phiF_jet {τmin : ℝ} (hτmin : 0 < τmin) {η : Vel × Vel → ℝ} (hη : ContDiff ℝ 8 η)
    {Cη : ℝ} (hCη : 0 ≤ Cη) (hηj : ∀ z, carlemanJet η z Cη 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : Gas) (t M : ℝ) (n m : ℕ) (u y0 : Vel) (z : Vel × Vel),
      τmin ≤ τ t → τ t ≤ 1 → jetNorm g t ≤ ENNReal.ofReal M → 0 ≤ M →
      ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2) → 1 ≤ ‖u‖ →
      carlemanLp (τ t) u z + carlemanP0 u y0 ∈ carlemanK → ∀ j ≤ 8,
        ‖iteratedFDeriv ℝ j (carlemanPhiF g t n m η u y0) z‖ ≤
          A * M ^ 2 * (‖u‖ ^ 2)⁻¹ * Wstar t z.1 (u - (τ t)⁻¹ • z.1) *
            Wstar t (carlemanSlow t u y0 z).1 (carlemanSlow t u y0 z).2 *
            (2 * D (carlemanSlow t u y0 z).2 + 1) ^ 8 := by
  obtain ⟨CG, hCG, hG⟩ := carleman_geo_bound
  obtain ⟨Cst, hCst, hst⟩ := carleman_st_bound
  set c1 := τmin⁻¹ + 1 with hc1
  have hc1' : 1 ≤ c1 := by
    rw [hc1]; have : 0 < τmin⁻¹ := by positivity
    linarith
  set K := 1 + 2 * c1 + CG * c1 + c1 + (1 + CG * c1) with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  set f8 := (Nat.factorial 8 : ℝ)
  have hf8 : 0 < f8 := by positivity
  refine ⟨Cη * (2 / Real.pi * CG) * CG * (f8 * Cst + f8 * Cst) * f8 * K ^ 8, by positivity, ?_⟩
  intro g t M n m u y0 z hτ1 hτ2 hM hM0 hc hu hKz j hj
  have hτ0 : 0 < τ t := lt_of_lt_of_le hτmin hτ1
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  have hl0 : 0 < ‖u‖ := by linarith
  set lam := ‖u‖ with hlam
  set L := carlemanLp (τ t) u
  set p0 := carlemanP0 u y0
  set ℓ := lam⁻¹ * ((τ t)⁻¹ + 1) with hℓ
  have hτinv : (τ t)⁻¹ ≤ τmin⁻¹ := inv_anti₀ hτmin hτ1
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hℓc : ℓ ≤ c1 * lam⁻¹ := by
    rw [hℓ, mul_comm]; gcongr; rw [hc1]; linarith
  have hlinv : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have hℓ1 : ℓ ≤ c1 := hℓc.trans (by nlinarith)
  have hLn : ‖L‖ ≤ ℓ := carlemanLp_norm hτ0 u
  have hmap := carleman_map_O hu0 (τ t) y0
  have hGz := fun i (hi : i ≤ 8) => hG i hi _ hKz
  -- geometric factors
  have cd1 := carleman_geo_cd (t := t) y0 carlemanG1_contDiffOn hu0
  have cd2 := carleman_geo_cd (t := t) y0 carlemanG2_contDiffOn hu0
  have cd3 := carleman_geo_cd (t := t) y0 carlemanG3_contDiffOn hu0
  have cd4 := carleman_geo_cd (t := t) y0 carlemanG4_contDiffOn hu0
  have j1 : carlemanJet (fun z => carlemanG1 (L z + p0)) z CG ℓ :=
    carlemanJet.affine carlemanO_open carlemanG1_contDiffOn L p0 hmap hLn fun i hi => (hGz i hi).1
  have j2 : carlemanJet (fun z => carlemanG2 (L z + p0)) z CG ℓ :=
    carlemanJet.affine carlemanO_open carlemanG2_contDiffOn L p0 hmap hLn fun i hi => (hGz i hi).2.1
  have j3 : carlemanJet (fun z => carlemanG3 (L z + p0)) z CG ℓ :=
    carlemanJet.affine carlemanO_open carlemanG3_contDiffOn L p0 hmap hLn fun i hi => (hGz i hi).2.2.1
  have j4 : carlemanJet (fun z => carlemanG4 (L z + p0)) z CG ℓ :=
    carlemanJet.affine carlemanO_open carlemanG4_contDiffOn L p0 hmap hLn fun i hi => (hGz i hi).2.2.2
  have jJ := j2.const_mul cd2 (2 / (Real.pi * lam ^ 2))
  have habs : |2 / (Real.pi * lam ^ 2)| = 2 / Real.pi * (lam ^ 2)⁻¹ := by
    rw [abs_of_pos (by positivity)]; field_simp
  rw [habs] at jJ
  -- the cutoff difference
  have hstd : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff
  have jst : ∀ x, carlemanJet Real.smoothTransition x Cst 1 := fun x i hi => by
    rw [one_pow, mul_one]; exact hst i hi x
  have jpsi : ∀ k : ℕ, carlemanJet (fun z => Real.smoothTransition
      (2 - lam / ((k : ℝ) + 1) * carlemanG1 (L z + p0))) z (f8 * Cst) (1 * (CG * c1)) := by
    intro k
    have hk1 : lam / ((k : ℝ) + 1) ≤ lam := div_le_self hl0.le (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
    have hk0 : 0 ≤ lam / ((k : ℝ) + 1) := by positivity
    have := carlemanJet.comp (g := Real.smoothTransition)
      (f := fun z => 2 - lam / ((k : ℝ) + 1) * carlemanG1 (L z + p0)) hstd
      (contDiff_const.sub (contDiff_const.mul cd1)) (z := z) (K := CG * c1) (by linarith) le_rfl
      (by positivity) (jst _) (fun i hi1 hi2 => by
        rw [carleman_iter_const_sub_mul cd1 _ _ hi1 hi2, abs_of_nonneg hk0]
        exact (mul_le_mul_of_nonneg_left (j1 i hi2) hk0).trans
          (carleman_scale_le hu hi1 hk1 hℓ0 hℓc hCG hc1'))
    exact this
  have jψ := (jpsi m).sub (hstd.comp (contDiff_const.sub (contDiff_const.mul cd1)))
    (hstd.comp (contDiff_const.sub (contDiff_const.mul cd1))) (jpsi n)
  -- the fast input
  have jF := carleman_fast_jet hM hM0 hτ0.ne' (carleman_movingFrame_contDiff hc) u z
  rw [abs_of_pos hτ0] at jF
  -- the slow input
  have hφ := carlemanSlow_contDiff (t := t) y0 hu0
  have jS0 := carleman_slow_jet (h := g) (t := t) hM hM0 (by rw [abs_of_pos hτ0]; exact hτ2)
    (carlemanSlow t u y0 z)
  have hD1 : 1 ≤ 2 * D (carlemanSlow t u y0 z).2 + 1 := by
    have := one_le_D (carlemanSlow t u y0 z).2; linarith
  have hWs0 : 0 ≤ M * Wstar t (carlemanSlow t u y0 z).1 (carlemanSlow t u y0 z).2 :=
    mul_nonneg hM0 (Wstar_pos _ _ _).le
  have jS := carlemanJet.comp hc hφ hWs0 hD1 (K := 1 + CG * c1) (by positivity) jS0
    (fun i hi1 hi2 => by
      have e : carlemanSlow t u y0 = (fun z => z) +
          (fun z => ContinuousLinearMap.inr ℝ Vel Vel (lam • carlemanG4 (L z + p0))) := by
        funext z; refine Prod.ext ?_ ?_ <;> simp [carlemanSlow, L, p0, hlam]
      have cdΨ : ContDiff ℝ 8 (fun z => ContinuousLinearMap.inr ℝ Vel Vel
          (lam • carlemanG4 (L z + p0))) :=
        (ContinuousLinearMap.inr ℝ Vel Vel).contDiff.comp (cd4.const_smul lam)
      have hi8 : (i : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hi2
      rw [e, iteratedFDeriv_add_apply (f := fun z : Vel × Vel => z) contDiff_id.contDiffAt
        (cdΨ.contDiffAt.of_le hi8)]
      have hid : ‖iteratedFDeriv ℝ i (fun z : Vel × Vel => z) z‖ ≤ 1 := by
        rcases Nat.lt_or_ge i 2 with h | h
        · obtain rfl : i = 1 := by omega
          have := carleman_norm_iteratedFDeriv_one_clm (ContinuousLinearMap.id ℝ (Vel × Vel)) z
          simp only [ContinuousLinearMap.coe_id'] at this
          rw [show (fun z : Vel × Vel => z) = id from rfl, this]
          exact ContinuousLinearMap.norm_id_le
        · have := carleman_iteratedFDeriv_clm (ContinuousLinearMap.id ℝ (Vel × Vel)) z i h
          simp only [ContinuousLinearMap.coe_id'] at this
          rw [show (fun z : Vel × Vel => z) = id from rfl, this, norm_zero]
          norm_num
      have hΨ : ‖iteratedFDeriv ℝ i (fun z => ContinuousLinearMap.inr ℝ Vel Vel
          (lam • carlemanG4 (L z + p0))) z‖ ≤ (CG * c1) ^ i := by
        have h1 := (ContinuousLinearMap.inr ℝ Vel Vel).norm_iteratedFDeriv_comp_left
          (f := fun z => lam • carlemanG4 (L z + p0)) (x := z)
          ((cd4.const_smul lam).contDiffAt) hi8
        have h2 : iteratedFDeriv ℝ i (fun z => lam • carlemanG4 (L z + p0)) z =
            lam • iteratedFDeriv ℝ i (fun z => carlemanG4 (L z + p0)) z :=
          iteratedFDeriv_const_smul_apply' (cd4.contDiffAt.of_le hi8)
        rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hl0] at h1
        refine (h1.trans (mul_le_of_le_one_left (by positivity) carleman_inr_norm_le)).trans ?_
        exact (mul_le_mul_of_nonneg_left (j4 i hi2) hl0.le).trans
          (carleman_scale_le hu hi1 le_rfl hℓ0 hℓc hCG hc1')
      calc _ ≤ ‖iteratedFDeriv ℝ i (fun z : Vel × Vel => z) z‖ + ‖iteratedFDeriv ℝ i
            (fun z => ContinuousLinearMap.inr ℝ Vel Vel (lam • carlemanG4 (L z + p0))) z‖ :=
            norm_add_le _ _
        _ ≤ 1 + (CG * c1) ^ i := add_le_add hid hΨ
        _ = 1 ^ i + (CG * c1) ^ i := by rw [one_pow]
        _ ≤ (1 + CG * c1) ^ i := pow_add_pow_le zero_le_one (by positivity) (by omega))
  -- the product
  have cdη := hη
  have cdJ : ContDiff ℝ 8 (fun z => 2 / (Real.pi * lam ^ 2) * carlemanG2 (L z + p0)) :=
    contDiff_const.mul cd2
  have cdψ : ContDiff ℝ 8 (fun z => Real.smoothTransition
      (2 - lam / ((m : ℝ) + 1) * carlemanG1 (L z + p0)) - Real.smoothTransition
      (2 - lam / ((n : ℝ) + 1) * carlemanG1 (L z + p0))) :=
    (hstd.comp (contDiff_const.sub (contDiff_const.mul cd1))).sub
      (hstd.comp (contDiff_const.sub (contDiff_const.mul cd1)))
  have cdF : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 (u - (τ t)⁻¹ • z.1)) :=
    hc.comp (contDiff_fst.prodMk (contDiff_const.sub (contDiff_fst.const_smul (τ t)⁻¹)))
  have p1 := (hηj z).mul cdη cdJ hCη zero_le_one jJ
  have p2 := p1.mul (cdη.mul cdJ) cd3 (by positivity) (by positivity) j3
  have p3 := p2.mul ((cdη.mul cdJ).mul cd3) cdψ (by positivity) (by positivity) jψ
  have p4 := p3.mul (((cdη.mul cdJ).mul cd3).mul cdψ) cdF (by positivity) (by positivity) jF
  have hWf := Wstar_pos t z.1 (u - (τ t)⁻¹ • z.1)
  have p5 := p4.mul ((((cdη.mul cdJ).mul cd3).mul cdψ).mul cdF) (hc.comp hφ)
    (by positivity) (by positivity) jS
  have hfun : carlemanPhiF g t n m η u y0 = fun y => η y * (2 / (Real.pi * lam ^ 2) *
      carlemanG2 (L y + p0)) * carlemanG3 (L y + p0) * (Real.smoothTransition
      (2 - lam / ((m : ℝ) + 1) * carlemanG1 (L y + p0)) - Real.smoothTransition
      (2 - lam / ((n : ℝ) + 1) * carlemanG1 (L y + p0))) * g t y.1 (u - (τ t)⁻¹ • y.1) *
      ((fun z : Vel × Vel => g t z.1 z.2) ∘ carlemanSlow t u y0) y := by
    funext y; rfl
  rw [hfun]
  refine (p5 j hj).trans ?_
  -- final arithmetic
  set Ws := Wstar t (carlemanSlow t u y0 z).1 (carlemanSlow t u y0 z).2
  set Dd := 2 * D (carlemanSlow t u y0 z).2 + 1
  have hWs : 0 < Ws := Wstar_pos _ _ _
  have hκ : 1 + ℓ + ℓ + 1 * (CG * c1) + (τ t)⁻¹ + Dd * (1 + CG * c1) ≤ K * Dd := by
    rw [hK]
    have : (τ t)⁻¹ ≤ c1 := hτinv.trans (by rw [hc1]; linarith)
    nlinarith
  have hκ0 : 1 ≤ 1 + ℓ + ℓ + 1 * (CG * c1) + (τ t)⁻¹ + Dd * (1 + CG * c1) := by
    have : 0 ≤ (τ t)⁻¹ := by positivity
    nlinarith
  have hpow : (1 + ℓ + ℓ + 1 * (CG * c1) + (τ t)⁻¹ + Dd * (1 + CG * c1)) ^ j ≤ K ^ 8 * Dd ^ 8 := by
    calc _ ≤ (1 + ℓ + ℓ + 1 * (CG * c1) + (τ t)⁻¹ + Dd * (1 + CG * c1)) ^ 8 :=
          pow_le_pow_right₀ hκ0 hj
      _ ≤ (K * Dd) ^ 8 := pow_le_pow_left₀ (by linarith) hκ 8
      _ = K ^ 8 * Dd ^ 8 := mul_pow _ _ _
  have hA0 : 0 ≤ Cη * (2 / Real.pi * (lam ^ 2)⁻¹ * CG) * CG * (f8 * Cst + f8 * Cst) *
      (M * Wstar t z.1 (u - (τ t)⁻¹ • z.1)) * (f8 * (M * Ws)) := by positivity
  calc _ ≤ Cη * (2 / Real.pi * (lam ^ 2)⁻¹ * CG) * CG * (f8 * Cst + f8 * Cst) *
        (M * Wstar t z.1 (u - (τ t)⁻¹ • z.1)) * (f8 * (M * Ws)) * (K ^ 8 * Dd ^ 8) :=
        mul_le_mul_of_nonneg_left hpow hA0
    _ = _ := by ring

end BoltzmannBlowup.Torus
