module

public import BoltzmannBlowup.Torus.Fourier.Phase
public import BoltzmannBlowup.Torus.Losses.FourierSeries
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The product formula for Fourier coefficients on `𝕋³` (§4.1, `eq:bob`)

For `a, b ∈ L²(cell)` the coefficients of the product are the convolution
of the coefficients, `(ab)_k = ∑_{p} a_p b_{k-p}`, absolutely convergent
(Parseval's identity on `UnitAddTorus (Fin 3)`). This gives the sum over `p + j = k` in
Bobylev's formula (4.1).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal RealInnerProductSpace ComplexConjugate

namespace BoltzmannBlowup.Torus

/-- The normalised Haar measure on `ℝ/ℤ`, as in `Mathlib.Analysis.Fourier.AddCircleMulti`. -/
local instance productCoeffUnitAddCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The Fourier coefficient over the unit cell of a complex function. -/
def fourierBobylevC (a : Vel → ℂ) (p : Lattice) : ℂ := ∫ x in cell, fourierBobylevX p x * a x

/-- The representative in `[0,1)³` of a point of the torus. -/
private def fourierBobylevR (t : UnitAddTorus (Fin 3)) : Vel :=
  WithLp.toLp 2 (fun i => ((AddCircle.equivIco 1 0 (t i) : Ico (0 : ℝ) (0 + 1)) : ℝ))

/-- Measurability of the representative map. -/
private theorem fourierBobylevR_measurable : Measurable fourierBobylevR := by
  unfold fourierBobylevR
  refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
  refine Measurable.of_eval fun i => ?_
  show Measurable (fun t : UnitAddTorus (Fin 3) =>
    ((AddCircle.equivIco 1 0 (t i) : Ico (0 : ℝ) (0 + 1)) : ℝ))
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))

/-- Points of the cell are their own representatives. -/
private theorem fourierBobylevR_proj {x : Vel} (hx : x ∈ cell) :
    fourierBobylevR (fun i => ((x i : ℝ) : UnitAddCircle)) = x := by
  unfold fourierBobylevR
  ext i
  have hi : x i ∈ Ico (0 : ℝ) (0 + 1) := by rw [zero_add]; exact hx i
  simp [AddCircle.equivIco_coe_eq hi]

/-- Integrals over the torus are integrals over the cell. -/
private theorem fourierBobylev_torus_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : UnitAddTorus (Fin 3) → E) :
    ∫ t, G t = ∫ x in cell, G (fun i => ((x i : ℝ) : UnitAddCircle)) := by
  rw [UnitAddTorus.integral_preimage G 0, loss_cell_integral]
  simp only [Pi.zero_apply, zero_add]

/-- Lower integrals over the torus are lower integrals over the cell. -/
private theorem fourierBobylev_torus_lintegral (G : UnitAddTorus (Fin 3) → ℝ≥0∞) :
    ∫⁻ t, G t = ∫⁻ x in cell, G (fun i => ((x i : ℝ) : UnitAddCircle)) := by
  rw [UnitAddTorus.lintegral_preimage G 0]
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  have h1 : ∫⁻ x in cell, G (fun i => ((x i : ℝ) : UnitAddCircle)) =
      ∫⁻ y in {y : Fin 3 → ℝ | ∀ i, y i ∈ Ico (0 : ℝ) 1}, G (fun i => (y i : UnitAddCircle)) := by
    rw [← hmp.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
    congr 1
  rw [h1]
  simp only [Pi.zero_apply, zero_add]
  refine setLIntegral_congr ?_
  have e1 : {y : Fin 3 → ℝ | ∀ i, y i ∈ Ico (0 : ℝ) 1} = Set.pi univ fun _ => Ico 0 1 := by
    ext y; simp
  have e2 : {y : Fin 3 → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1} = Set.pi univ fun _ => Ioc 0 1 := by
    ext y; simp
  rw [e1, e2, volume_pi]
  exact (Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm).symm

/-- The torus monomials are the spatial phases. -/
private theorem fourierBobylevX_proj (p : Lattice) (x : Vel) :
    mFourier (-p) (fun i => ((x i : ℝ) : UnitAddCircle)) = fourierBobylevX p x := by
  have h := loss_mFourier_proj (-p) (WithLp.ofLp x)
  simp only [WithLp.toLp_ofLp] at h
  rw [h]
  unfold lossChar fourierBobylevX
  have hl : lat (-p) = -lat p := by ext i; simp [lat]
  rw [hl, inner_neg_left]
  congr 1
  push_cast
  ring

/-- The lift of a function on the cell to the torus. -/
private def fourierBobylevL (a : Vel → ℂ) (t : UnitAddTorus (Fin 3)) : ℂ := a (fourierBobylevR t)

/-- Cell coefficients are the torus coefficients of the lift. -/
private theorem fourierBobylevC_eq (a : Vel → ℂ) (p : Lattice) : fourierBobylevC a p = mFourierCoeff (fourierBobylevL a) p := by
  unfold fourierBobylevC mFourierCoeff
  rw [fourierBobylev_torus_integral]
  refine setIntegral_congr_fun fourierBobylev_cell_measurable fun x hx => ?_
  simp only [fourierBobylevL, fourierBobylevR_proj hx, fourierBobylevX_proj, smul_eq_mul]

/-- The `L²` norm of the lift is the `L²` norm on the cell. -/
private theorem fourierBobylevL_lintegral (a : Vel → ℂ) :
    ∫⁻ t, ‖fourierBobylevL a t‖ₑ ^ 2 = ∫⁻ x in cell, ‖a x‖ₑ ^ 2 := by
  rw [fourierBobylev_torus_lintegral]
  refine setLIntegral_congr_fun fourierBobylev_cell_measurable fun x hx => ?_
  simp only [fourierBobylevL, fourierBobylevR_proj hx]

/-- Functions in `L²` have finite square integral. -/
private theorem fourierBobylev_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : α → ℂ}
    (ha : MemLp a 2 μ) : ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ < ∞ := by
  have := ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha).2
  unfold HasFiniteIntegral at this
  simpa only [eNorm_pow, eNorm_norm] using this

/-- The lift of an `L²` function on the cell is in `L²` of the torus. -/
private theorem fourierBobylevL_memLp {a : Vel → ℂ} (ham : Measurable a) (ha : MemLp a 2 (volume.restrict cell)) :
    MemLp (fourierBobylevL a) 2 volume := by
  have hm : Measurable (fourierBobylevL a) := ham.comp fourierBobylevR_measurable
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp only [eNorm_pow, eNorm_norm]
  rw [fourierBobylevL_lintegral]
  exact fourierBobylev_sq_lt_top ha

/-- Parseval's identity on the torus, in `ℝ≥0∞`. -/
private theorem fourierBobylev_parseval {A : UnitAddTorus (Fin 3) → ℂ} (hA : MemLp A 2 volume) :
    ∑' p, ‖mFourierCoeff A p‖ₑ ^ 2 = ∫⁻ t, ‖A t‖ₑ ^ 2 := by
  have H := hasSum_sq_mFourierCoeff (MemLp.toLp A hA)
  have hc : ∀ i, mFourierCoeff (MemLp.toLp A hA) i = mFourierCoeff A i := fun i =>
    integral_congr_ae (hA.coeFn_toLp.mono fun t ht => by simp only [ht])
  have hi : ∫ t, ‖(MemLp.toLp A hA) t‖ ^ 2 = ∫ t, ‖A t‖ ^ 2 :=
    integral_congr_ae (hA.coeFn_toLp.mono fun t ht => by simp only [ht])
  simp only [hc, hi] at H
  have hint : Integrable (fun t => ‖A t‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA
  calc ∑' p, ‖mFourierCoeff A p‖ₑ ^ 2 = ∑' p, ENNReal.ofReal (‖mFourierCoeff A p‖ ^ 2) := by
        congr 1; funext p; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∫ t, ‖A t‖ ^ 2) := by
        rw [← H.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) H.summable]
    _ = ∫⁻ t, ‖A t‖ₑ ^ 2 := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
        congr 1; funext t; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The product formula on the torus. -/
private theorem fourierBobylev_torus_prod {A B : UnitAddTorus (Fin 3) → ℂ} (hAm : Measurable A)
    (hBm : Measurable B) (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) (k : Lattice) :
    HasSum (fun p => mFourierCoeff A p * mFourierCoeff B (k - p))
      (mFourierCoeff (fun t => A t * B t) k) := by
  have hF : MemLp (fun t => conj (A t)) 2 volume :=
    hA.of_le (Complex.continuous_conj.measurable.comp hAm).aestronglyMeasurable
      (ae_of_all _ fun t => by simp)
  have hG : MemLp (fun t => mFourier (-k) t * B t) 2 volume :=
    hB.of_le (((mFourier (-k)).continuous.measurable.mul hBm).aestronglyMeasurable)
      (ae_of_all _ fun t => by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (((mFourier (-k)).norm_coe_le_norm t).trans mFourier_norm.le))
  have H := hasSum_prod_mFourierCoeff (MemLp.toLp _ hF) (MemLp.toLp _ hG)
  have h1 : ∀ i, conj (mFourierCoeff (MemLp.toLp _ hF) i) = mFourierCoeff A (-i) := fun i => by
    unfold mFourierCoeff
    rw [← integral_conj]
    refine integral_congr_ae (hF.coeFn_toLp.mono fun t ht => ?_)
    simp only [ht, smul_eq_mul, map_mul, Complex.conj_conj, neg_neg]
    rw [mFourier_neg, Complex.conj_conj]
  have h2 : ∀ i, mFourierCoeff (MemLp.toLp _ hG) i = mFourierCoeff B (i + k) := fun i => by
    unfold mFourierCoeff
    refine integral_congr_ae (hG.coeFn_toLp.mono fun t ht => ?_)
    simp only [ht, smul_eq_mul]
    rw [← mul_assoc, ← mFourier_add, neg_add]
  have h3 : ∫ t, conj ((MemLp.toLp _ hF) t) * (MemLp.toLp _ hG) t =
      mFourierCoeff (fun t => A t * B t) k := by
    unfold mFourierCoeff
    refine integral_congr_ae ((hF.coeFn_toLp.and hG.coeFn_toLp).mono fun t ht => ?_)
    simp only [ht.1, ht.2, Complex.conj_conj, smul_eq_mul]
    ring
  simp only [h1, h2, h3] at H
  rw [← (Equiv.neg Lattice).hasSum_iff]
  convert H using 1
  funext i
  simp only [Function.comp_apply, Equiv.neg_apply, sub_neg_eq_add, add_comm k i]

/-- `xy ≤ x² + y²` in `ℝ≥0∞`. -/
private theorem fourierBobylev_mul_le_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · calc x * y ≤ y * y := by gcongr
      _ = y ^ 2 := (sq y).symm
      _ ≤ x ^ 2 + y ^ 2 := le_add_self
  · calc x * y ≤ x * x := by gcongr
      _ = x ^ 2 := (sq x).symm
      _ ≤ x ^ 2 + y ^ 2 := le_self_add

/-- The product formula: `(ab)_k = ∑_p a_p b_{k-p}` for `a, b ∈ L²(cell)`. -/
theorem fourierBobylev_torus_hasSum {a b : Vel → ℂ} (ham : Measurable a) (hbm : Measurable b)
    (ha : MemLp a 2 (volume.restrict cell)) (hb : MemLp b 2 (volume.restrict cell)) (k : Lattice) :
    HasSum (fun p => fourierBobylevC a p * fourierBobylevC b (k - p)) (fourierBobylevC (fun x => a x * b x) k) := by
  simp only [fourierBobylevC_eq]
  exact fourierBobylev_torus_prod (ham.comp fourierBobylevR_measurable) (hbm.comp fourierBobylevR_measurable)
    (fourierBobylevL_memLp ham ha) (fourierBobylevL_memLp hbm hb) k

/-- Absolute convergence of the product formula, with the bound
`∑_p |a_p| |b_{k-p}| ≤ ‖a‖₂² + ‖b‖₂²`. -/
theorem fourierBobylev_torus_bound {a b : Vel → ℂ} (ham : Measurable a) (hbm : Measurable b)
    (ha : MemLp a 2 (volume.restrict cell)) (hb : MemLp b 2 (volume.restrict cell)) (k : Lattice) :
    ∑' p, ‖fourierBobylevC a p‖ₑ * ‖fourierBobylevC b (k - p)‖ₑ ≤
      (∫⁻ x in cell, ‖a x‖ₑ ^ 2) + ∫⁻ x in cell, ‖b x‖ₑ ^ 2 := by
  simp only [fourierBobylevC_eq]
  rw [← fourierBobylevL_lintegral a, ← fourierBobylevL_lintegral b, ← fourierBobylev_parseval (fourierBobylevL_memLp ham ha),
    ← fourierBobylev_parseval (fourierBobylevL_memLp hbm hb)]
  calc ∑' p, ‖mFourierCoeff (fourierBobylevL a) p‖ₑ * ‖mFourierCoeff (fourierBobylevL b) (k - p)‖ₑ
      ≤ ∑' p, (‖mFourierCoeff (fourierBobylevL a) p‖ₑ ^ 2 + ‖mFourierCoeff (fourierBobylevL b) (k - p)‖ₑ ^ 2) :=
        tsum_le_tsum fun p => fourierBobylev_mul_le_sq _ _
    _ = _ := by
        rw [tsum_add]
        congr 1
        exact (Equiv.subLeft k).tsum_eq (fun p => ‖mFourierCoeff (fourierBobylevL b) p‖ₑ ^ 2)

end BoltzmannBlowup.Torus
