module

public import BoltzmannBlowup.Torus.Losses.Holder
public import BoltzmannBlowup.Torus.Conservation.EntropyTransport
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Fourier series on the unit cell

The losses `eq:holder` and `eq:sob` of §4.5 are read off from Fourier
coefficients over the unit cell (`lossCoeff`). This file connects them with
Mathlib's Fourier theory on `UnitAddTorus (Fin 3)`.

* `loss_inversion`: a continuous `ℤ³`-periodic function with summable
  coefficients is the sum of its Fourier series at every point.
* `loss_parseval`: Parseval's identity over the cell for continuous periodic
  functions.
* `loss_coeff_dir`: integration by parts. The coefficients of `∂ᵢh` are
  `2πi kᵢ` times those of `h` for `C¹` periodic `h`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The normalised Haar measure on `ℝ/ℤ`, as in `Mathlib.Analysis.Fourier.AddCircleMulti`. -/
local instance lossUnitAddCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The projection `ℝ³ → 𝕋³` in coordinates. -/
private def loss_proj : (Fin 3 → ℝ) → UnitAddTorus (Fin 3) := fun x i => (x i : UnitAddCircle)

/-- The projection `ℝ³ → 𝕋³` is a quotient map. -/
private theorem loss_proj_quotient : IsQuotientMap loss_proj :=
  (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

/-- The projection as a continuous map. -/
private def loss_projC : C(Fin 3 → ℝ, UnitAddTorus (Fin 3)) :=
  ⟨loss_proj, loss_proj_quotient.continuous⟩

/-- The projection, as a continuous map, is a quotient map. -/
private theorem loss_projC_quotient : IsQuotientMap loss_projC := loss_proj_quotient

/-- A periodic function factors through the projection. -/
private theorem loss_factors {g : Vel → ℝ} (hper : ∀ x (k : Lattice), g (x + lat k) = g x) :
    Function.FactorsThrough (fun x : Fin 3 → ℝ => (g (WithLp.toLp 2 x) : ℂ)) loss_proj := by
  intro a b hab
  have hi : ∀ i, ∃ n : ℤ, b i = a i + n := by
    intro i
    have := congrFun hab i
    simp only [loss_proj] at this
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).mp this
      |> AddSubgroup.mem_zmultiples_iff.mp
    exact ⟨n, by rw [zsmul_one] at hn; linarith⟩
  choose n hn using hi
  have : WithLp.toLp 2 b = WithLp.toLp 2 a + lat n := by
    ext i; simp [lat_apply, hn i]
  simp only [this, hper]

/-- A continuous function on `ℝ³` read in coordinates, complexified. -/
private def loss_gC {g : Vel → ℝ} (hg : Continuous g) : C(Fin 3 → ℝ, ℂ) :=
  ⟨fun x : Fin 3 → ℝ => (g (WithLp.toLp 2 x) : ℂ),
    Complex.continuous_ofReal.comp (hg.comp (PiLp.continuous_toLp 2 _))⟩

/-- The lift of a continuous periodic function to the torus. -/
private def loss_lift {g : Vel → ℝ} (hg : Continuous g) (hper : ∀ x (k : Lattice), g (x + lat k) = g x) :
    C(UnitAddTorus (Fin 3), ℂ) :=
  loss_projC_quotient.lift (loss_gC hg) (fun _ _ h => by exact loss_factors hper h)

/-- The lift agrees with the function on representatives. -/
private theorem loss_lift_proj {g : Vel → ℝ} (hg : Continuous g)
    (hper : ∀ x (k : Lattice), g (x + lat k) = g x) (x : Fin 3 → ℝ) :
    loss_lift hg hper (fun i => (x i : UnitAddCircle)) = g (WithLp.toLp 2 x) := by
  have := congrArg (fun F : C(Fin 3 → ℝ, ℂ) => F x)
    (loss_projC_quotient.lift_comp (loss_gC hg) (fun _ _ h => by exact loss_factors hper h))
  exact this

/-- The monomials on the torus are the characters. -/
theorem loss_mFourier_proj (n : Lattice) (x : Fin 3 → ℝ) :
    UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) = lossChar n (WithLp.toLp 2 x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    lossChar]
  rw [← Complex.exp_sum]
  congr 1
  simp only [inner, lat_apply, Fin.sum_univ_three, RCLike.re_to_real, star_trivial]
  push_cast
  ring

/-- Cell integrals in coordinates, over `(0,1]³`. -/
theorem loss_cell_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Vel → E} :
    ∫ x in cell, F x = ∫ y in {y : Fin 3 → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1}, F (WithLp.toLp 2 y) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have h1 : ∫ x in cell, F x =
      ∫ y in {y : Fin 3 → ℝ | ∀ i, y i ∈ Ico (0 : ℝ) 1}, F (WithLp.toLp 2 y) := by
    rw [← hmp.setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
    congr 1
  rw [h1]
  refine setIntegral_congr_set ?_
  have e1 : {y : Fin 3 → ℝ | ∀ i, y i ∈ Ico (0 : ℝ) 1} = Set.pi univ fun _ => Ico 0 1 := by
    ext y; simp
  have e2 : {y : Fin 3 → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1} = Set.pi univ fun _ => Ioc 0 1 := by
    ext y; simp
  rw [e1, e2, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm

/-- The torus coefficients of the lift are the cell coefficients. -/
private theorem loss_mFourierCoeff_lift {g : Vel → ℝ} (hg : Continuous g)
    (hper : ∀ x (k : Lattice), g (x + lat k) = g x) (n : Lattice) :
    UnitAddTorus.mFourierCoeff (loss_lift hg hper) n = lossCoeff g n := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0, lossCoeff, loss_cell_integral]
  simp only [Pi.zero_apply, zero_add]
  refine setIntegral_congr_fun (by measurability) fun y _ => ?_
  have h1 := loss_mFourier_proj (-n) y
  have h2 := loss_lift_proj hg hper y
  rw [smul_eq_mul, h1, h2, lossChar]
  congr 2
  simp [lat_apply, inner]

/-- Fourier inversion on the torus for continuous periodic functions with
summable coefficients. -/
theorem loss_inversion {g : Vel → ℝ} (hg : Continuous g)
    (hper : ∀ x (k : Lattice), g (x + lat k) = g x)
    (hs : Summable fun k => ‖lossCoeff g k‖) (x : Vel) :
    HasSum (fun k => lossCoeff g k * lossChar k x) (g x) := by
  have hs' : Summable (UnitAddTorus.mFourierCoeff (loss_lift hg hper)) := by
    refine Summable.of_norm ?_
    simpa only [loss_mFourierCoeff_lift] using hs
  have := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs'
    (fun i => ((WithLp.ofLp x) i : UnitAddCircle))
  simp only [loss_mFourierCoeff_lift, loss_mFourier_proj, loss_lift_proj, smul_eq_mul,
    WithLp.toLp_ofLp] at this
  exact this

/-- Parseval's identity over the cell for continuous periodic functions. -/
theorem loss_parseval {g : Vel → ℝ} (hg : Continuous g)
    (hper : ∀ x (k : Lattice), g (x + lat k) = g x) :
    HasSum (fun k => ‖lossCoeff g k‖ ^ 2) (∫ x in cell, g x ^ 2) := by
  set G := loss_lift hg hper
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (G.toLp 2 volume ℂ)
  simp only [UnitAddTorus.mFourierCoeff_toLp, G, loss_mFourierCoeff_lift] at h
  convert h using 1
  have h1 : ∫ t, ‖(G.toLp 2 volume ℂ) t‖ ^ 2 = ∫ t, ‖G t‖ ^ 2 :=
    integral_congr_ae ((G.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ)).mono fun t ht => by
      simp only; rw [ht])
  rw [h1, UnitAddTorus.integral_preimage _ 0, loss_cell_integral]
  simp only [Pi.zero_apply, zero_add]
  refine setIntegral_congr_fun (by measurability) fun y _ => ?_
  simp only [G, loss_lift_proj, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Integration by parts -/

/-- The unit cell has volume one. -/
theorem loss_volume_cell : volume cell = 1 := by
  have hc : cell = (WithLp.ofLp : Vel → (Fin 3 → ℝ)) ⁻¹' (Set.pi univ fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [cell]
  rw [hc, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

/-- The restriction of volume to the cell is finite. -/
instance loss_cell_finite : IsFiniteMeasure (volume.restrict cell) :=
  ⟨by rw [Measure.restrict_apply_univ, loss_volume_cell]; exact ENNReal.one_lt_top⟩

/-- Continuous periodic functions are integrable on the cell. -/
private theorem loss_integrable_cell {E : Type*} [NormedAddCommGroup E]
    {u : Vel → E} (hu : Continuous u)
    (hper : ∀ x (k : Lattice), u (x + lat k) = u x) : Integrable u (volume.restrict cell) := by
  obtain ⟨M, hM⟩ := loss_bdd_periodic hu hper
  exact Integrable.of_bound hu.aestronglyMeasurable M (ae_of_all _ hM)

/-- Translation invariance of cell integrals, complex version. -/
private theorem loss_cell_integral_add {G : Vel → ℂ} (hG : Continuous G)
    (hper : ∀ x (k : Lattice), G (x + lat k) = G x) (a : Vel) :
    ∫ x in cell, G (x + a) = ∫ x in cell, G x := by
  have h1 : Integrable (fun x => G (x + a)) (volume.restrict cell) :=
    loss_integrable_cell (hG.comp (continuous_id.add continuous_const)) fun x k => by
      show G (x + lat k + a) = G (x + a); rw [add_right_comm, hper]
  have h2 := loss_integrable_cell hG hper
  apply Complex.ext
  · rw [show (∫ x in cell, G (x + a)).re = ∫ x in cell, (G (x + a)).re from (integral_re h1).symm,
      show (∫ x in cell, G x).re = ∫ x in cell, (G x).re from (integral_re h2).symm]
    exact entropy_cell_integral_add (G := fun x => (G x).re) (fun x k => by simp only [hper]) a
  · rw [show (∫ x in cell, G (x + a)).im = ∫ x in cell, (G (x + a)).im from (integral_im h1).symm,
      show (∫ x in cell, G x).im = ∫ x in cell, (G x).im from (integral_im h2).symm]
    exact entropy_cell_integral_add (G := fun x => (G x).im) (fun x k => by simp only [hper]) a

/-- The unit vector in direction `i`. -/
def lossE (i : Fin 3) : Vel := EuclideanSpace.single i 1

/-- Pairing a lattice vector with a unit vector. -/
private theorem loss_inner_e (k : Lattice) (i : Fin 3) : ⟪lat k, lossE i⟫ = k i := by
  simp [lossE, EuclideanSpace.inner_single_right, lat_apply]

/-- The Fourier kernel is `ℤ³`-periodic. -/
private theorem loss_exp_periodic (k : Lattice) (x : Vel) (m : Lattice) :
    Complex.exp (-(2 * Real.pi * ⟪lat k, x + lat m⟫ : ℝ) * Complex.I) =
      Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) := by
  have hn : ⟪lat k, lat m⟫ = ((-(∑ i, k i * m i) : ℤ) : ℝ) * (-1) := by
    simp [inner, lat_apply, Fin.sum_univ_three]; ring
  rw [inner_add_right, hn]
  have : -((2 * Real.pi * (⟪lat k, x⟫ + ((-(∑ i, k i * m i) : ℤ) : ℝ) * (-1)) : ℝ) : ℂ) *
      Complex.I = -((2 * Real.pi * ⟪lat k, x⟫ : ℝ) : ℂ) * Complex.I +
        ((-(∑ i, k i * m i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Integration by parts on the cell: the coefficients of `∂ᵢh` are
`2πi kᵢ` times those of `h`. -/
theorem loss_coeff_dir {h : Vel → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : ∀ x (k : Lattice), h (x + lat k) = h x) (i : Fin 3) (k : Lattice) :
    lossCoeff (fun x => fderiv ℝ h x (lossE i)) k =
      (2 * Real.pi * k i * Complex.I) * lossCoeff h k := by
  set E : Vel → ℂ := fun x => Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I)
  have hEc : Continuous E := by fun_prop
  have hEper : ∀ x (m : Lattice), E (x + lat m) = E x := fun x m => loss_exp_periodic k x m
  have hhc : Continuous h := hh.continuous
  have hdh : Continuous fun x => fderiv ℝ h x (lossE i) :=
    (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdper : ∀ x (m : Lattice), fderiv ℝ h (x + lat m) (lossE i) = fderiv ℝ h x (lossE i) :=
    fun x m => by rw [loss_fderiv_periodic hper]
  set φ : Vel → ℂ := fun x => E x * h x
  set φ' : Vel → ℂ := fun x =>
    E x * (-(2 * Real.pi * k i : ℝ) * Complex.I) * h x + E x * fderiv ℝ h x (lossE i)
  have hφc : Continuous φ := hEc.mul (Complex.continuous_ofReal.comp hhc)
  have hφper : ∀ x (m : Lattice), φ (x + lat m) = φ x := fun x m => by
    simp only [φ, hEper, hper]
  have hφ'c : Continuous φ' := by
    refine ((hEc.mul continuous_const).mul (Complex.continuous_ofReal.comp hhc)).add
      (hEc.mul (Complex.continuous_ofReal.comp hdh))
  have hφ'per : ∀ x (m : Lattice), φ' (x + lat m) = φ' x := fun x m => by
    simp only [φ', hEper, hper, hdper]
  -- derivative along the line
  have hline : ∀ x : Vel, ∀ s : ℝ,
      HasDerivAt (fun s : ℝ => φ (x + s • lossE i)) (φ' (x + s • lossE i)) s := by
    intro x s
    have hE : HasDerivAt (fun s : ℝ => E (x + s • lossE i))
        (E (x + s • lossE i) * (-(2 * Real.pi * k i : ℝ) * Complex.I)) s := by
      have h1 : HasDerivAt (fun s : ℝ =>
          (((-(2 * Real.pi * ⟪lat k, x⟫) + s * (-(2 * Real.pi * k i))) : ℝ) : ℂ) * Complex.I)
          ((-(2 * Real.pi * k i) : ℝ) * Complex.I) s := by
        have := ((hasDerivAt_id s).mul_const (-(2 * Real.pi * k i))).const_add
          (-(2 * Real.pi * ⟪lat k, x⟫))
        simpa using (this.ofReal_comp).mul_const Complex.I
      have h2 := h1.cexp
      convert h2 using 1
      · funext s
        simp only [E, inner_add_right, inner_smul_right, loss_inner_e]
        congr 2; push_cast; ring
      · simp only [E, inner_add_right, inner_smul_right, loss_inner_e]
        congr 1
        · congr 1; push_cast; ring
        · push_cast; ring
    have hH : HasDerivAt (fun s : ℝ => (h (x + s • lossE i) : ℂ))
        (fderiv ℝ h (x + s • lossE i) (lossE i) : ℂ) s := by
      have hl : HasDerivAt (fun s : ℝ => x + s • lossE i) (lossE i) s := by
        simpa using ((hasDerivAt_id s).smul_const (lossE i)).const_add x
      exact ((hh.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hl).ofReal_comp
    have := hE.mul hH
    convert this using 1
  obtain ⟨M, hM⟩ := loss_bdd_periodic hφ'c hφ'per
  have hderiv : HasDerivAt (fun s : ℝ => ∫ x in cell, φ (x + s • lossE i))
      (∫ x in cell, φ' (x + (0 : ℝ) • lossE i)) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict cell)
      (F := fun s x => φ (x + s • lossE i)) (F' := fun s x => φ' (x + s • lossE i))
      (x₀ := (0 : ℝ)) (bound := fun _ => M) (s := univ) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun s =>
        (hφc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · refine (loss_integrable_cell hφc hφper).congr (ae_of_all _ fun x => ?_)
      simp only [zero_smul, add_zero]
    · exact (hφ'c.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · exact ae_of_all _ fun x s _ => hM _
    · exact integrable_const _
    · exact ae_of_all _ fun x s _ => hline x s
  have hconst : (fun s : ℝ => ∫ x in cell, φ (x + s • lossE i)) = fun _ => ∫ x in cell, φ x :=
    funext fun s => loss_cell_integral_add hφc hφper _
  rw [hconst] at hderiv
  have h0 : ∫ x in cell, φ' x = 0 := by
    have := hderiv.unique (hasDerivAt_const (0 : ℝ) (∫ x in cell, φ x))
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [zero_smul, add_zero]
  have hsplit : ∫ x in cell, φ' x =
      (-(2 * Real.pi * k i : ℝ) * Complex.I) * lossCoeff h k +
        lossCoeff (fun x => fderiv ℝ h x (lossE i)) k := by
    have hi1 : Integrable (fun x => E x * (-(2 * Real.pi * k i : ℝ) * Complex.I) * h x)
        (volume.restrict cell) :=
      loss_integrable_cell ((hEc.mul continuous_const).mul (Complex.continuous_ofReal.comp hhc))
        fun x m => by simp only [hEper, hper]
    have hi2 : Integrable (fun x => E x * (fderiv ℝ h x (lossE i) : ℂ)) (volume.restrict cell) :=
      loss_integrable_cell (hEc.mul (Complex.continuous_ofReal.comp hdh))
        fun x m => by simp only [hEper, hdper]
    simp only [φ']
    rw [integral_add hi1 hi2, lossCoeff, lossCoeff, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [E]; ring
  rw [hsplit] at h0
  push_cast at h0
  linear_combination h0

/-! ### Directional derivatives of phase-space functions -/

/-- The derivative of a phase-space function in the `i`-th position direction. -/
def lossDeriv (i : Fin 3) (F : Vel × Vel → ℝ) : Vel × Vel → ℝ :=
  fun z => fderiv ℝ F z (lossE i, 0)

/-- Directional derivatives lose one order of smoothness. -/
private theorem loss_D_contDiff {F : Vel × Vel → ℝ} {m : ℕ} (hF : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) F)
    (i : Fin 3) : ContDiff ℝ (m : ℕ∞) (lossDeriv i F) :=
  (hF.fderiv_right (m := (m : ℕ∞)) (by norm_cast)).clm_apply contDiff_const

/-- Directional derivatives of position-periodic functions are position-periodic. -/
theorem loss_D_periodic {F : Vel × Vel → ℝ}
    (hper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (i : Fin 3) :
    ∀ x v (k : Lattice), lossDeriv i F (x + lat k, v) = lossDeriv i F (x, v) := by
  intro x v k
  have hf : (fun z : Vel × Vel => F (z + (lat k, 0))) = F := by
    funext z; obtain ⟨a, b⟩ := z
    simp only [Prod.mk_add_mk, add_zero, hper]
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (x, v)) (lat k, (0 : Vel))
  rw [hf] at this
  simp only [lossDeriv]
  rw [show ((x + lat k, v) : Vel × Vel) = (x, v) + (lat k, 0) by simp, ← this]

/-- Directional derivatives preserve vanishing at large velocities. -/
theorem loss_D_zero {F : Vel × Vel → ℝ} {R : ℝ} (hz : ∀ x v, R < ‖v‖ → F (x, v) = 0)
    (i : Fin 3) : ∀ x v, R < ‖v‖ → lossDeriv i F (x, v) = 0 := by
  intro x v hv
  have hopen : IsOpen {w : Vel × Vel | R < ‖w.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
  have hev : F =ᶠ[𝓝 (x, v)] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds (show R < ‖(x, v).2‖ from hv)] with w hw
    exact hz w.1 w.2 hw
  simp [lossDeriv, hev.fderiv_eq]

/-- The derivative of a position slice is the phase-space directional derivative. -/
theorem loss_slice_fderiv {F : Vel × Vel → ℝ} (hF : Differentiable ℝ F) (i : Fin 3) (x v : Vel) :
    fderiv ℝ (fun x => F (x, v)) x (lossE i) = lossDeriv i F (x, v) := by
  have h := (hF (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)
  rw [show (fun x => F (x, v)) = F ∘ fun x => (x, v) from rfl, h.fderiv]
  simp [lossDeriv]

/-- Iterated directional derivatives. -/
def lossDerivIter (i : Fin 3) (n : ℕ) (F : Vel × Vel → ℝ) : Vel × Vel → ℝ := (lossDeriv i)^[n] F

/-- Unfolding one iterate. -/
theorem loss_Dn_succ (i : Fin 3) (n : ℕ) (F : Vel × Vel → ℝ) :
    lossDerivIter i (n + 1) F = lossDeriv i (lossDerivIter i n F) :=
  Function.iterate_succ_apply' _ _ _

/-- Smoothness of the iterated directional derivatives. -/
private theorem loss_Dn_contDiff {F : Vel × Vel → ℝ} (hF : ContDiff ℝ 8 F) (i : Fin 3) :
    ∀ n ≤ 8, ContDiff ℝ ((8 - n : ℕ) : ℕ∞) (lossDerivIter i n F)
  | 0, _ => by simpa [lossDerivIter] using hF
  | n + 1, hn => by
    rw [loss_Dn_succ]
    have h := loss_Dn_contDiff hF i n (by omega)
    rw [show 8 - n = (8 - (n + 1)) + 1 by omega] at h
    exact loss_D_contDiff h i

/-- Periodicity of the iterated directional derivatives. -/
private theorem loss_Dn_periodic {F : Vel × Vel → ℝ}
    (hper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (i : Fin 3) :
    ∀ n, ∀ x v (k : Lattice), lossDerivIter i n F (x + lat k, v) = lossDerivIter i n F (x, v)
  | 0 => hper
  | n + 1 => by rw [show lossDerivIter i (n + 1) F = _ from loss_Dn_succ i n F]
                exact loss_D_periodic (loss_Dn_periodic hper i n) i

/-- Vanishing of the iterated directional derivatives at large velocities. -/
private theorem loss_Dn_zero {F : Vel × Vel → ℝ} {R : ℝ} (hz : ∀ x v, R < ‖v‖ → F (x, v) = 0)
    (i : Fin 3) : ∀ n, ∀ x v, R < ‖v‖ → lossDerivIter i n F (x, v) = 0
  | 0 => hz
  | n + 1 => by rw [show lossDerivIter i (n + 1) F = _ from loss_Dn_succ i n F]
                exact loss_D_zero (loss_Dn_zero hz i n) i

/-- The coefficients of the iterated derivatives. -/
private theorem loss_Dn_coeff {F : Vel × Vel → ℝ} (hF : ContDiff ℝ 8 F)
    (hper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (i : Fin 3) (k : Lattice) (v : Vel) :
    ∀ n ≤ 8, lossCoeff (fun x => lossDerivIter i n F (x, v)) k =
      (2 * Real.pi * k i * Complex.I) ^ n * lossCoeff (fun x => F (x, v)) k
  | 0, _ => by simp [lossDerivIter]
  | n + 1, hn => by
    have hc := loss_Dn_contDiff hF i n (by omega)
    have hc1 : ContDiff ℝ 1 (lossDerivIter i n F) := hc.of_le (by norm_cast; omega)
    have hsl : ContDiff ℝ 1 (fun x => lossDerivIter i n F (x, v)) :=
      hc1.comp (contDiff_id.prodMk contDiff_const)
    have h1 : (fun x => lossDerivIter i (n + 1) F (x, v)) =
        fun x => fderiv ℝ (fun x => lossDerivIter i n F (x, v)) x (lossE i) := by
      funext x
      rw [loss_slice_fderiv (hc1.differentiable (by norm_num)), loss_Dn_succ]
    rw [h1, loss_coeff_dir hsl (fun x m => loss_Dn_periodic hper i n x v m),
      loss_Dn_coeff hF hper i k v n (by omega), pow_succ]
    ring

/-- A continuous phase-space function, periodic in position and vanishing
for large velocities, is bounded. -/
theorem loss_bdd_joint {F : Vel × Vel → ℝ} (hF : Continuous F)
    (hper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) {R : ℝ}
    (hz : ∀ x v, R < ‖v‖ → F (x, v) = 0) : ∃ M : ℝ, ∀ z, ‖F z‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Vel) 2).prod
    (isCompact_closedBall (0 : Vel) R)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max M 0, fun ⟨x, v⟩ => ?_⟩
  by_cases hv : R < ‖v‖
  · rw [hz x v hv, norm_zero]; exact le_max_right _ _
  set k : Lattice := fun i => ⌊x i⌋
  have hy : x - lat k ∈ Metric.closedBall (0 : Vel) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hi : ∀ i, 0 ≤ (x - lat k) i ∧ (x - lat k) i < 1 := by
      intro i
      simp only [PiLp.sub_apply, lat_apply, k]
      exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
    have hsq : ‖x - lat k‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hsq
  have hv' : v ∈ Metric.closedBall (0 : Vel) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.mp hv
  have := hM (x - lat k, v) ⟨hy, hv'⟩
  rw [← hper (x - lat k) v k, sub_add_cancel] at this
  exact this.trans (le_max_left _ _)

/-- Parseval bound for a bounded continuous periodic function. -/
private theorem loss_parseval_le {h : Vel → ℝ} (hh : Continuous h)
    (hper : ∀ x (k : Lattice), h (x + lat k) = h x) {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) :
    ∑' k, ENNReal.ofReal (‖lossCoeff h k‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
  have hp := loss_parseval hh hper
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hp.summable, hp.tsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hi : Integrable (fun x => h x ^ 2) (volume.restrict cell) :=
    loss_integrable_cell (hh.pow 2) fun x k => by simp only [hper]
  calc ∫ x in cell, h x ^ 2 ≤ ∫ x in cell, M ^ 2 :=
        integral_mono hi (integrable_const _) fun x => by
          have := hM x
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (h x), sq_abs (h x)]
    _ = M ^ 2 := by
        simp [Measure.real, loss_volume_cell]

/-- The weight inequality `(1 + a₀ + a₁ + a₂)⁸ ≤ 4⁷ (1 + a₀⁸ + a₁⁸ + a₂⁸)`. -/
private theorem loss_weight_le (k : Lattice) {s : ℝ} (hs : s ≤ 8) :
    (1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ s ≤
      4 ^ 7 * (1 + ∑ i, ((2 * Real.pi * k i) ^ 2) ^ 8) := by
  have hb : 1 ≤ 1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2 := by
    have : 0 ≤ 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2 := by positivity
    linarith
  calc (1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ s
      ≤ (1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ ((8 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb (by norm_num; exact hs)
    _ = (∑ j : Fin 4, (![1, (2 * Real.pi * k 0) ^ 2, (2 * Real.pi * k 1) ^ 2,
          (2 * Real.pi * k 2) ^ 2] : Fin 4 → ℝ) j) ^ (7 + 1) := by
        rw [Real.rpow_natCast, loss_norm_lat_sq, Fin.sum_univ_four, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        ring
    _ ≤ (Finset.univ : Finset (Fin 4)).card ^ 7 * ∑ j : Fin 4, ((![1, (2 * Real.pi * k 0) ^ 2,
          (2 * Real.pi * k 1) ^ 2, (2 * Real.pi * k 2) ^ 2] : Fin 4 → ℝ) j) ^ (7 + 1) :=
        pow_sum_le_card_mul_sum_pow (fun j _ => by fin_cases j <;> simp <;> positivity) 7
    _ = 4 ^ 7 * (1 + ∑ i, ((2 * Real.pi * k i) ^ 2) ^ 8) := by
        rw [Fin.sum_univ_four, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Finset.card_univ,
          Fintype.card_fin]
        norm_num
        ring

/-- The velocity-slice bound behind the finiteness of the localised mixed
Sobolev norm, for `s ≤ 8`. -/
theorem loss_slice_bound {g : Vel → Vel → ℝ} (hg : ContDiff ℝ 8 (fun z : Vel × Vel => g z.1 z.2))
    (hper : ∀ x v (k : Lattice), g (x + lat k) v = g x v) {R : ℝ}
    (hR : ∀ x v, R < ‖v‖ → g x v = 0) {s : ℝ} (hs : s ≤ 8) :
    ∃ C : ℝ, ∀ v, ∑' k, ENNReal.ofReal
      ((1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ s * ‖xCoeff g k v‖ ^ 2) ≤
      (Metric.closedBall (0 : Vel) R).indicator (fun _ => ENNReal.ofReal C) v := by
  set F : Vel × Vel → ℝ := fun z => g z.1 z.2
  have hFper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v) := fun x v k => hper x v k
  have hFz : ∀ x v, R < ‖v‖ → F (x, v) = 0 := hR
  have hcont : ∀ i, ∀ n ≤ 8, Continuous (lossDerivIter i n F) := fun i n hn =>
    (loss_Dn_contDiff hg i n hn).continuous
  choose M hM using fun i : Fin 3 => loss_bdd_joint (hcont i 8 le_rfl)
    (loss_Dn_periodic hFper i 8) (loss_Dn_zero hFz i 8)
  obtain ⟨M₀, hM₀⟩ := loss_bdd_joint hg.continuous hFper hFz
  refine ⟨4 ^ 7 * (M₀ ^ 2 + ∑ i, M i ^ 2), fun v => ?_⟩
  by_cases hv : v ∈ Metric.closedBall (0 : Vel) R
  swap
  · have h0 : ∀ k, xCoeff g k v = 0 := fun k => by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      simp [xCoeff, hR _ v hv]
    simp [h0]
  rw [Set.indicator_of_mem hv]
  have hsl : ∀ i, ∀ n ≤ 8, Continuous fun x => lossDerivIter i n F (x, v) := fun i n hn =>
    (hcont i n hn).comp (continuous_id.prodMk continuous_const)
  have hP0 := loss_parseval_le (h := fun x => g x v) (hg.continuous.comp
    (continuous_id.prodMk continuous_const)) (fun x k => hper x v k) (fun x => hM₀ (x, v))
  have hPi : ∀ i, ∑' k, ENNReal.ofReal (‖lossCoeff (fun x => lossDerivIter i 8 F (x, v)) k‖ ^ 2) ≤
      ENNReal.ofReal (M i ^ 2) := fun i =>
    loss_parseval_le (hsl i 8 le_rfl) (fun x k => loss_Dn_periodic hFper i 8 x v k)
      (fun x => hM i (x, v))
  have hpt : ∀ k, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ s * ‖xCoeff g k v‖ ^ 2)
      ≤ 4 ^ 7 * (ENNReal.ofReal (‖lossCoeff (fun x => g x v) k‖ ^ 2) +
        ∑ i, ENNReal.ofReal (‖lossCoeff (fun x => lossDerivIter i 8 F (x, v)) k‖ ^ 2)) := by
    intro k
    have hc : ∀ i, ‖lossCoeff (fun x => lossDerivIter i 8 F (x, v)) k‖ ^ 2 =
        ((2 * Real.pi * k i) ^ 2) ^ 8 * ‖lossCoeff (fun x => g x v) k‖ ^ 2 := by
      intro i
      rw [loss_Dn_coeff hg hFper i k v 8 le_rfl, norm_mul, norm_pow, mul_pow]
      congr 1
      rw [norm_mul, Complex.norm_I, mul_one, ← pow_mul, ← pow_mul]
      have : ‖(2 * Real.pi * k i : ℂ)‖ ^ 16 = (2 * Real.pi * k i) ^ 16 := by
        rw [show (2 * Real.pi * k i : ℂ) = ((2 * Real.pi * k i : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, show 16 = 2 * 8 by rfl, pow_mul, sq_abs, ← pow_mul]
      exact this
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
      show (4 : ℝ≥0∞) ^ 7 = ENNReal.ofReal (4 ^ 7) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hc, loss_xCoeff_eq]
    rw [← Finset.sum_mul]
    have hw := loss_weight_le k hs
    have hn : 0 ≤ ‖lossCoeff (fun x => g x v) k‖ ^ 2 := by positivity
    nlinarith
  calc ∑' k, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ s * ‖xCoeff g k v‖ ^ 2)
      ≤ ∑' k, 4 ^ 7 * (ENNReal.ofReal (‖lossCoeff (fun x => g x v) k‖ ^ 2) +
        ∑ i, ENNReal.ofReal (‖lossCoeff (fun x => lossDerivIter i 8 F (x, v)) k‖ ^ 2)) :=
        tsum_le_tsum hpt
    _ = 4 ^ 7 * (∑' k, ENNReal.ofReal (‖lossCoeff (fun x => g x v) k‖ ^ 2) +
        ∑ i, ∑' k, ENNReal.ofReal (‖lossCoeff (fun x => lossDerivIter i 8 F (x, v)) k‖ ^ 2)) := by
        rw [ENNReal.tsum_mul_left, tsum_add,
          Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    _ ≤ 4 ^ 7 * (ENNReal.ofReal (M₀ ^ 2) + ∑ i, ENNReal.ofReal (M i ^ 2)) := by
        exact mul_le_mul_right (add_le_add hP0 (Finset.sum_le_sum fun i _ => hPi i)) _
    _ = ENNReal.ofReal (4 ^ 7 * (M₀ ^ 2 + ∑ i, M i ^ 2)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity), ENNReal.ofReal_sum_of_nonneg
          (fun _ _ => by positivity)]
        norm_num

end BoltzmannBlowup.Torus
