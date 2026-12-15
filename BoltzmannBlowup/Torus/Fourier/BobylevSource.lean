module

public import BoltzmannBlowup.Torus.Fourier.BobylevSlice
public import BoltzmannBlowup.Torus.Construction.Counting
public import BoltzmannBlowup.Torus.Construction.Scalar
public import BoltzmannBlowup.Torus.Conservation.EntropyTransport
public import BoltzmannBlowup.Torus.Regularity.Signed
public import BoltzmannBlowup.Torus.Fourier.SignedClass

/-!
# Bobylev's formula in integrated form (§4.1, `eq:bob`)

For a gas in a signed class, the moving-frame coefficient of the
time-integrated collision operator along free lines is the time integral of
the right side of (4.1) at `η = ζ + τ(s) K_k` (`fourierBobylev_psi_source`). The
moving frame turns free transport into the shift of `η`; Fubini is justified
by the `L¹` bound `∬ |Q(g,g)(s)| ≤ 2 ∫ ρ_{g(s)}² ≤ C K(s)²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Translation invariance of cell integrals -/

private abbrev bobylevSource_basis : Module.Basis (Fin 3) ℝ Vel := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private abbrev bobylevSource_L : Submodule ℤ Vel := Submodule.span ℤ (Set.range bobylevSource_basis)

private instance bobylevSource_L_countable : Countable bobylevSource_L.toAddSubgroup :=
  inferInstanceAs (Countable bobylevSource_L)

private theorem bobylevSource_cell_eq : cell = ZSpan.fundamentalDomain bobylevSource_basis := by
  ext x
  simp [cell, ZSpan.fundamentalDomain]

private theorem bobylevSource_L_lat {g : Vel} (hg : g ∈ bobylevSource_L) : ∃ k : Lattice, g = lat k := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    rw [lat_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, EuclideanSpace.basisFun_apply]
  | zero => exact ⟨0, by ext j; simp [lat_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
    exact ⟨k + j, (lat_add k j).symm⟩
  | smul n x _ hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨n • k, by ext j; simp [lat_apply]⟩

private theorem bobylevSource_cell_fd : IsAddFundamentalDomain bobylevSource_L.toAddSubgroup cell volume := by
  rw [bobylevSource_cell_eq]
  exact ZSpan.isAddFundamentalDomain' bobylevSource_basis volume

private theorem bobylevSource_cell_shift_fd (a : Vel) :
    IsAddFundamentalDomain bobylevSource_L.toAddSubgroup ((fun x => x - a) ⁻¹' cell) volume :=
  bobylevSource_cell_fd.preimage_of_equiv (measurePreserving_sub_right volume a).quasiMeasurePreserving
    (e := id) Function.bijective_id (fun g x => by
      simp only [id, AddSubgroup.vadd_def, vadd_eq_add]
      abel)

private theorem bobylevSource_preimage_shift (a : Vel) :
    (fun x => x + a) ⁻¹' ((fun x => x - a) ⁻¹' cell) = cell := by
  ext x; simp

/-- Translation invariance of cell integrals of periodic functions with
values in any Banach space. -/
private theorem fourierBobylev_cell_integral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Vel → E} (hper : ∀ x (k : Lattice), G (x + lat k) = G x) (a : Vel) :
    ∫ x in cell, G (x + a) = ∫ x in cell, G x := by
  have h := (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (measurableEmbedding_addRight a) G ((fun x => x - a) ⁻¹' cell)
  rw [bobylevSource_preimage_shift] at h
  rw [h]
  refine (bobylevSource_cell_shift_fd a).setIntegral_eq bobylevSource_cell_fd fun g x => ?_
  obtain ⟨k, hk⟩ := bobylevSource_L_lat (Submodule.mem_toAddSubgroup _ |>.mp g.2)
  rw [AddSubgroup.vadd_def, vadd_eq_add, hk, add_comm, hper]

/-! ### Bounds for a gas in a signed class -/

private theorem fourierBobylev_Q_periodic {g : Gas} (hper : Periodic g) (s : ℝ) (x v : Vel) (j : Lattice) :
    collisionRhs κ g s (x + lat j) v = collisionRhs κ g s x v := by
  have h : g s (x + lat j) = g s x := funext fun w => hper s x w j
  simp only [collisionRhs, gain, loss, h]

/-- The constant of a signed class is nonnegative. -/
private theorem SignedClass.const_nonneg {C : ℝ} {g : Gas} (hg : SignedClass C g) : 0 ≤ C := by
  have h := hg.bound 0 ⟨le_rfl, by norm_num⟩ 0 0
  have hW := W_pos 0 0 0
  by_contra hC
  push Not at hC
  have : C * W 0 0 0 < 0 := mul_neg_of_neg_of_pos hC hW
  linarith [abs_nonneg (g 0 0 0)]

/-- The velocity mass of a gas in a signed class is at most `A K(s)`. -/
private theorem fourierBobylev_rho_le {C : ℝ} {g : Gas} (hg : SignedClass C g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Icc (0 : ℝ) 2, s ≠ 1 → ∀ x,
      fourierBobylevRho (g s) x ≤ ENNReal.ofReal (A * K s) := by
  obtain ⟨Cd, hCd, hd⟩ := density_estimate
  have hC := hg.const_nonneg
  refine ⟨C * Cd, by positivity, fun s hs hs1 x => ?_⟩
  calc fourierBobylevRho (g s) x ≤ ∫⁻ v, ENNReal.ofReal C * ENNReal.ofReal (W s x v) := by
        refine lintegral_mono fun v => ?_
        rw [← ENNReal.ofReal_mul hC, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hg.bound s hs x v)
    _ = ENNReal.ofReal C * ∫⁻ v, ENNReal.ofReal (W s x v) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Cd * K s) := mul_le_mul' le_rfl (hd s hs hs1 x)
    _ = ENNReal.ofReal (C * Cd * K s) := by
        rw [← ENNReal.ofReal_mul hC, mul_assoc]

/-- Measurability of a time slice of a Borel gas. -/
private theorem fourierBobylev_slice_measurable {g : Gas} (hg : BorelGas g) (s : ℝ) :
    Measurable (fun p : Vel × Vel => g s p.1 p.2) :=
  hg.comp (measurable_const.prodMk measurable_id)

/-- The square integral of the velocity mass over the cell. -/
private theorem fourierBobylev_rho_sq_le {C : ℝ} {g : Gas} (hg : SignedClass C g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Icc (0 : ℝ) 2, s ≠ 1 →
      ∫⁻ x in cell, fourierBobylevRho (g s) x ^ 2 ≤ ENNReal.ofReal (A * K s ^ 2) := by
  obtain ⟨A, hA, h⟩ := fourierBobylev_rho_le hg
  set V := (volume cell).toReal
  have hVt : volume cell ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono fourier_cell_subset)
  refine ⟨A ^ 2 * V, by positivity, fun s hs hs1 => ?_⟩
  calc ∫⁻ x in cell, fourierBobylevRho (g s) x ^ 2 ≤ ∫⁻ x in cell, ENNReal.ofReal (A * K s) ^ 2 :=
        lintegral_mono fun x => pow_le_pow_left' (h s hs hs1 x) 2
    _ = ENNReal.ofReal (A * K s) ^ 2 * volume cell := setLIntegral_const _ _
    _ = ENNReal.ofReal (A ^ 2 * V * K s ^ 2) := by
        have hK : 0 ≤ K s := Real.rpow_nonneg (abs_nonneg _) _
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_toReal hVt,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The space-velocity `L¹` norm of `Q(g,g)(s)` is at most `A K(s)²`. -/
private theorem fourierBobylev_Q_l1 {C : ℝ} {g : Gas} (hg : SignedClass C g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Icc (0 : ℝ) 2, s ≠ 1 →
      ∫⁻ x in cell, ∫⁻ v, ‖collisionRhs κ g s x v‖ₑ ≤ ENNReal.ofReal (A * K s ^ 2) := by
  obtain ⟨A, hA, h⟩ := fourierBobylev_rho_sq_le hg
  refine ⟨2 * A, by positivity, fun s hs hs1 => ?_⟩
  refine (fourierBobylevQ_lintegral_le (fourierBobylev_slice_measurable hg.borel s)).trans ?_
  refine (mul_le_mul' le_rfl (h s hs hs1)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]

/-- Joint measurability of the collision operator of a Borel gas. -/
private theorem fourierBobylev_Q_measurable {g : Gas} (hg : BorelGas g) :
    Measurable (fun z : ℝ × Vel × Vel => collisionRhs κ g z.1 z.2.1 z.2.2) :=
  collisionRhs_measurable hg

/-- The time integral of `A K(s)²` over `[0,t] ⊆ [0,2]` is finite. -/
private theorem fourierBobylev_K_sq_lintegral {A t : ℝ} (ht : t ≤ 2) :
    ∫⁻ s in Icc 0 t, ENNReal.ofReal (A * K s ^ 2) < ∞ := by
  have hi : IntegrableOn (fun s => A * K s ^ 2) (Icc 0 t) :=
    (show IntegrableOn (fun s => A * K s ^ 2) (Icc 0 2) volume from
      K_sq_integrableOn.const_mul A).mono_set (Icc_subset_Icc le_rfl ht)
  exact hi.lintegral_lt_top

/-- Almost every time differs from one. -/
private theorem fourierBobylev_ae_ne_one : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 :=
  ae_iff.mpr (by simp)

/-- Integrability of the collision operator over `[0,t] × ℝ³ × cell`. -/
private theorem fourierBobylev_J'_lt_top {C : ℝ} {g : Gas} (hg : SignedClass C g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) :
    ∫⁻ s in Icc 0 t, ∫⁻ v, ∫⁻ x in cell, ‖collisionRhs κ g s x v‖ₑ < ∞ := by
  obtain ⟨A, hA, h⟩ := fourierBobylev_Q_l1 hg
  have hQ := fourierBobylev_Q_measurable hg.borel
  have hswap : ∀ s, ∫⁻ v, ∫⁻ x in cell, ‖collisionRhs κ g s x v‖ₑ =
      ∫⁻ x in cell, ∫⁻ v, ‖collisionRhs κ g s x v‖ₑ := by
    intro s
    refine lintegral_lintegral_swap ?_
    have h3 : Measurable (fun z : Vel × Vel => collisionRhs κ g s z.2 z.1) :=
      Measurable.comp (g := fun z : ℝ × Vel × Vel => collisionRhs κ g z.1 z.2.1 z.2.2)
        (f := fun z : Vel × Vel => (s, z.2, z.1)) hQ (by fun_prop)
    exact h3.eNorm.aemeasurable
  simp_rw [hswap]
  refine lt_of_le_of_lt ?_ (fourierBobylev_K_sq_lintegral (A := A) ht.2)
  refine setLIntegral_mono_ae ?_ ?_
  · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((by unfold K; fun_prop : Measurable K).pow_const 2))).aemeasurable
  · filter_upwards [fourierBobylev_ae_ne_one] with s hs1 hs
    exact h s ⟨hs.1, hs.2.trans ht.2⟩ hs1

/-- Integrability of the collision operator along the free lines. -/
private theorem fourierBobylev_J_lt_top {C : ℝ} {g : Gas} (hg : SignedClass C g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) :
    ∫⁻ v, ∫⁻ s in Icc 0 t, ∫⁻ x in cell, ‖collisionRhs κ g s (flight t s x v) v‖ₑ < ∞ := by
  have hQ := fourierBobylev_Q_measurable hg.borel
  have hf : Measurable (fun z : (Vel × ℝ) × Vel => (z.1.2, flight t z.1.2 z.2 z.1.1, z.1.1)) := by
    unfold flight; fun_prop
  have hm : Measurable (fun z : (Vel × ℝ) × Vel =>
      ‖collisionRhs κ g z.1.2 (flight t z.1.2 z.2 z.1.1) z.1.1‖ₑ) := by
    have h2 : Measurable (fun z : (Vel × ℝ) × Vel =>
        collisionRhs κ g z.1.2 (flight t z.1.2 z.2 z.1.1) z.1.1) :=
      Measurable.comp (g := fun z : ℝ × Vel × Vel => collisionRhs κ g z.1 z.2.1 z.2.2)
        (f := fun z : (Vel × ℝ) × Vel => (z.1.2, flight t z.1.2 z.2 z.1.1, z.1.1)) hQ hf
    exact h2.eNorm
  rw [lintegral_lintegral_swap (hm.lintegral_prod_right' (ν := volume.restrict cell)).aemeasurable]
  have hshift : ∀ s v, ∫⁻ x in cell, ‖collisionRhs κ g s (flight t s x v) v‖ₑ =
      ∫⁻ x in cell, ‖collisionRhs κ g s x v‖ₑ := by
    intro s v
    have := entropy_cell_lintegral_add (G := fun x => ‖collisionRhs κ g s x v‖ₑ)
      (fun x j => by simp only [fourierBobylev_Q_periodic hg.periodic]) (-((t - s) • v))
    simpa [flight, sub_eq_add_neg] using this
  simp_rw [hshift]
  exact fourierBobylev_J'_lt_top hg ht


/-! ### Bobylev's formula in integrated form -/

/-- The spatial coefficient of `Q(g,g)(s)` at velocity `v`. -/
private def fourierBobylevXC (g : Gas) (k : Lattice) (s : ℝ) (v : Vel) : ℂ :=
  ∫ y in cell, fourierBobylevX k y * (collisionRhs κ g s y v : ℂ)

/-- The moving cell: integrating `Q(g,g)(s)` along the free line ending at
`(t,x,v)` over the cell produces the phase `e^{-i(t-s)K·v}`. -/
private theorem fourierBobylev_cell_flight {g : Gas} (hper : Periodic g) (k : Lattice) (t s : ℝ) (v : Vel) :
    ∫ x in cell, fourierBobylevX k x * (collisionRhs κ g s (flight t s x v) v : ℂ) =
      fourierBobylevE (Kf k) ((t - s) • v) * fourierBobylevXC g k s v := by
  set c := (t - s) • v
  set G : Vel → ℂ := fun y => fourierBobylevX k (y + c) * (collisionRhs κ g s y v : ℂ)
  have hG : ∀ y (j : Lattice), G (y + lat j) = G y := by
    intro y j
    simp only [G, fourierBobylev_Q_periodic hper, add_right_comm y (lat j) c, fourierBobylevX_lat]
  have h1 := fourierBobylev_cell_integral_add hG (-c)
  have h2 : (fun x => G (x + -c)) = fun x => fourierBobylevX k x * (collisionRhs κ g s (flight t s x v) v : ℂ) := by
    funext x
    simp only [G, neg_add_cancel_right, flight, sub_eq_add_neg, c]
  rw [h2] at h1
  rw [h1, fourierBobylevXC, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [G, fourierBobylevX_add]
  ring


/-- Moving a scalar between frequency and velocity in the phase. -/
private theorem fourierBobylevE_smul_swap (K v : Vel) (c : ℝ) : fourierBobylevE K (c • v) = fourierBobylevE (c • K) v := by
  unfold fourierBobylevE; rw [real_inner_smul_right, real_inner_smul_left]

/-- The cell coefficient of the collision operator is bounded by its cell integral. -/
private theorem fourierBobylevXC_enorm_le (g : Gas) (k : Lattice) (s : ℝ) (v : Vel) :
    ‖fourierBobylevXC g k s v‖ₑ ≤ ∫⁻ y in cell, ‖collisionRhs κ g s y v‖ₑ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
  rw [eNorm_mul, fourierBobylev_enorm_ofReal, ← ofReal_norm, norm_fourierBobylevX, ENNReal.ofReal_one, one_mul]

/-- **Bobylev's formula (4.1) in integrated form** for a gas in a signed class. -/
theorem fourierBobylev_psi_source {C : ℝ} {g : Gas} (hg : SignedClass C g) (k : Lattice) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (ζ : Vel) :
    psi (source g) k t ζ = ∫ s in Icc 0 t, bobylevRhs (coef g) k s (ζ + τ s • Kf k) := by
  set I := Icc (0 : ℝ) t
  set η := ζ + τ t • Kf k
  have hQ := fourierBobylev_Q_measurable hg.borel
  -- measurability of the integrands
  have hQf : Measurable (fun z : (Vel × ℝ) × Vel =>
      collisionRhs κ g z.1.2 (flight t z.1.2 z.2 z.1.1) z.1.1) :=
    Measurable.comp (g := fun z : ℝ × Vel × Vel => collisionRhs κ g z.1 z.2.1 z.2.2)
      (f := fun z : (Vel × ℝ) × Vel => (z.1.2, flight t z.1.2 z.2 z.1.1, z.1.1)) hQ
      (by unfold flight; fun_prop)
  have hQs : Measurable (fun z : (Vel × ℝ) × Vel => collisionRhs κ g z.1.2 z.2 z.1.1) :=
    Measurable.comp (g := fun z : ℝ × Vel × Vel => collisionRhs κ g z.1 z.2.1 z.2.2)
      (f := fun z : (Vel × ℝ) × Vel => (z.1.2, z.2, z.1.1)) hQ (by fun_prop)
  have hX : Continuous (fun x : Vel => fourierBobylevX k x) := by unfold fourierBobylevX; fun_prop
  have hE : Continuous (fun p : Vel × ℝ => fourierBobylevE (ζ + τ p.2 • Kf k) p.1) := by
    unfold fourierBobylevE τ; fun_prop
  -- Step 1: the inner integral over the cell, for almost every velocity
  have hmeasJ : Measurable (fun v => ∫⁻ s in I, ∫⁻ x in cell,
      ‖collisionRhs κ g s (flight t s x v) v‖ₑ) :=
    (hQf.eNorm.lintegral_prod_right' (ν := volume.restrict cell)).lintegral_prod_right'
  have hae := ae_lt_top hmeasJ (fourierBobylev_J_lt_top hg ht).ne
  have hinner : ∀ v, (∫⁻ s in I, ∫⁻ x in cell, ‖collisionRhs κ g s (flight t s x v) v‖ₑ) < ∞ →
      ∫ x in cell, fourierBobylevX k x * (source g t x v : ℂ) =
        ∫ s in I, fourierBobylevE (Kf k) ((t - s) • v) * fourierBobylevXC g k s v := by
    intro v hv
    have hmv : Measurable (Function.uncurry fun (x : Vel) (s : ℝ) =>
        fourierBobylevX k x * (collisionRhs κ g s (flight t s x v) v : ℂ)) := by
      have h1 : Measurable (fun p : Vel × ℝ => collisionRhs κ g p.2 (flight t p.2 p.1 v) v) :=
        Measurable.comp (g := fun z : (Vel × ℝ) × Vel =>
          collisionRhs κ g z.1.2 (flight t z.1.2 z.2 z.1.1) z.1.1)
          (f := fun p : Vel × ℝ => ((v, p.2), p.1)) hQf (by fun_prop)
      exact (hX.measurable.comp measurable_fst).mul (Complex.measurable_ofReal.comp h1)
    have hint : Integrable (Function.uncurry fun (x : Vel) (s : ℝ) =>
        fourierBobylevX k x * (collisionRhs κ g s (flight t s x v) v : ℂ))
        ((volume.restrict cell).prod (volume.restrict I)) := by
      refine ⟨hmv.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      rw [lintegral_prod _ hmv.eNorm.aemeasurable]
      simp only [Function.uncurry_apply_pair, fourierBobylevX_mul_enorm]
      rw [lintegral_lintegral_swap]
      · exact hv
      · have h1 : Measurable (fun p : Vel × ℝ => collisionRhs κ g p.2 (flight t p.2 p.1 v) v) :=
          Measurable.comp (g := fun z : (Vel × ℝ) × Vel =>
            collisionRhs κ g z.1.2 (flight t z.1.2 z.2 z.1.1) z.1.1)
            (f := fun p : Vel × ℝ => ((v, p.2), p.1)) hQf (by fun_prop)
        exact h1.eNorm.aemeasurable
    calc ∫ x in cell, fourierBobylevX k x * (source g t x v : ℂ)
        = ∫ x in cell, ∫ s in I, fourierBobylevX k x * (collisionRhs κ g s (flight t s x v) v : ℂ) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [source]
          rw [← integral_complex_ofReal, ← integral_const_mul]
      _ = ∫ s in I, ∫ x in cell, fourierBobylevX k x * (collisionRhs κ g s (flight t s x v) v : ℂ) :=
          integral_integral_swap hint
      _ = ∫ s in I, fourierBobylevE (Kf k) ((t - s) • v) * fourierBobylevXC g k s v := by
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          exact fourierBobylev_cell_flight hg.periodic k t s v
  -- Step 2: the phases
  have hphase : ∀ s v, fourierBobylevE η v * fourierBobylevE (Kf k) ((t - s) • v) = fourierBobylevE (ζ + τ s • Kf k) v := by
    intro s v
    rw [fourierBobylevE_smul_swap, fourierBobylevE_add]
    congr 1
    simp only [η, τ]
    module
  -- Step 3: integrability in velocity and time
  have hXCm : Measurable (fun p : Vel × ℝ => fourierBobylevXC g k p.2 p.1) := by
    have h1 : Measurable (fun z : (Vel × ℝ) × Vel =>
        fourierBobylevX k z.2 * (collisionRhs κ g z.1.2 z.2 z.1.1 : ℂ)) :=
      (hX.measurable.comp measurable_snd).mul (Complex.measurable_ofReal.comp hQs)
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict cell)).measurable
  have hint2 : Integrable (Function.uncurry fun (v : Vel) (s : ℝ) =>
      fourierBobylevE (ζ + τ s • Kf k) v * fourierBobylevXC g k s v) (volume.prod (volume.restrict I)) := by
    have hm : Measurable (Function.uncurry fun (v : Vel) (s : ℝ) =>
        fourierBobylevE (ζ + τ s • Kf k) v * fourierBobylevXC g k s v) := hE.measurable.mul hXCm
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hm.eNorm.aemeasurable]
    simp only [Function.uncurry_apply_pair, fourierBobylevE_mul_enorm]
    refine lt_of_le_of_lt (lintegral_mono fun v => lintegral_mono fun s =>
      fourierBobylevXC_enorm_le g k s v) ?_
    rw [lintegral_lintegral_swap]
    · exact fourierBobylev_J'_lt_top hg ht
    · exact (hQs.eNorm.lintegral_prod_right' (ν := volume.restrict cell)).aemeasurable
  have hρ := fourierBobylev_rho_sq_le hg
  obtain ⟨A, -, hA⟩ := hρ
  calc psi (source g) k t ζ
      = ∫ v, fourierBobylevE η v * ∫ x in cell, fourierBobylevX k x * (source g t x v : ℂ) := rfl
    _ = ∫ v, ∫ s in I, fourierBobylevE (ζ + τ s • Kf k) v * fourierBobylevXC g k s v := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with v hv
        rw [hinner v hv, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only
        rw [← mul_assoc, hphase]
    _ = ∫ s in I, ∫ v, fourierBobylevE (ζ + τ s • Kf k) v * fourierBobylevXC g k s v :=
        integral_integral_swap hint2
    _ = ∫ s in I, bobylevRhs (coef g) k s (ζ + τ s • Kf k) := by
        refine setIntegral_congr_ae measurableSet_Icc ?_
        filter_upwards [fourierBobylev_ae_ne_one] with s hs1 hs
        have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ht.2⟩
        have hcore := fourierBobylev_core_coef (g := g) (s := s) (fourierBobylev_slice_measurable hg.borel s)
          (lt_of_le_of_lt (hA s hs2 hs1) ENNReal.ofReal_lt_top) k (ζ + τ s • Kf k)
        rw [← hcore]
        rfl

end BoltzmannBlowup.Torus
