module

public import BoltzmannBlowup.Fluid.Pressure.Testing
public import BoltzmannBlowup.Fluid.Pressure.Inverse
public import BoltzmannBlowup.Fluid.Spectral.PairNorm
public import BoltzmannBlowup.Fluid.Expansion.Family
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Point evaluation for the scalar spatial H² norm

For the bilinear estimate in §2 (`sec:regular`, `eq:approx`), the
undifferentiated factor lies in L∞ in three spatial dimensions.
`pointwise` uses Fourier inversion, Plancherel and Cauchy–Schwarz
on compactly supported smooth functions. The two derivatives suffice
because the reciprocal quadratic weight is square integrable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

open scoped FourierTransform Real

/-- The square of the scalar spatial Sobolev norm through order two. -/
def scalarSq (u : Vel → ℝ) := ∑ l ∈ words 2, ∫ x, xDeriv l u x ^ 2

variable {u : Vel → ℝ}

/-- Nonnegativity of the squared norm. -/
theorem scalarSq_nonneg (u : Vel → ℝ) : 0 ≤ scalarSq u :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- Each derivative term is dominated by the total. -/
theorem scalar_jet_le (u : Vel → ℝ) {l : List Idx} (hl : l.length ≤ 2) :
    (∫ x, xDeriv l u x ^ 2) ≤ scalarSq u :=
  Finset.single_le_sum (f := fun k => ∫ x, xDeriv k u x ^ 2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (mem_words.mpr hl)

/-- Spatial derivatives of compact tests. -/
theorem test_jet (hu : Test u) (l : List Idx) : Test (xDeriv l u) :=
  ⟨Energy.smooth_xDeriv hu.smooth l,Expansion.compact_coordinate hu.compact l⟩

/-- Square integrability of a test function. -/
theorem test_mem (hu : Test u) : MemLp u 2 volume :=
  hu.smooth.continuous.memLp_of_hasCompactSupport hu.compact

private theorem source (hu : Test u) : Source 0 (fun _ => u) := by
  refine ⟨⟨fun _ _ => hu.smooth,fun l _ _ => test_mem (test_jet hu l),?_⟩,?_⟩
  · intro l t ht
    simp
    exact tendsto_const_nhds
  · intro l
    exact ⟨∫ x, ‖xDeriv l u x‖,integral_nonneg fun _ => norm_nonneg _,
      fun _ _ => ⟨(test_jet hu l).int,le_rfl⟩⟩

/-- Reciprocal weight used to turn two derivative bounds into integrability. -/
def weight (k : Vel) : ℝ := ((1 + ‖k‖) ^ 2)⁻¹

private theorem weight_mem : MemLp weight 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (show Continuous weight by unfold weight; fun_prop (disch := intro k; positivity)).aestronglyMeasurable).mpr ?_
  have hi := integrable_one_add_norm (E := Vel) (μ := volume) (r := 4) (by norm_num [Vel])
  refine hi.congr (ae_of_all _ fun k => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,weight,inv_pow,← pow_mul]

private theorem square_hat (hu : Test u) :
    MemLp (fun k => ‖hat u k‖) 2 volume ∧
      Spectral.size volume (fun k => ‖hat u k‖) = Real.sqrt (∫ x, u x ^ 2) := by
  have hi := (source hu).integrable (t := 0) ⟨le_rfl,le_rfl⟩
  have hm := test_mem hu
  have hc : MemLp (toComplex u) 2 volume :=
    hm.mono hi.aestronglyMeasurable (ae_of_all _ fun x => (Complex.norm_real (u x)).le)
  obtain ⟨hf,hf'⟩ := fourier_l2 hi hc
  refine ⟨hf.norm,?_⟩
  unfold Spectral.size hat
  rw [← LerayEntropy.norm_square hf.norm,← LerayEntropy.norm_square hm,
    Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm,hf',
    eLpNorm_congr_norm_ae hi.aestronglyMeasurable hm.aestronglyMeasurable
      (ae_of_all _ fun x => Complex.norm_real (u x))]
  exact hf.aestronglyMeasurable

private theorem second_hat (hu : Test u) (i : Idx) (k : Vel) :
    (k i)^2 * ‖hat u k‖ ≤ ‖hat (xDeriv [i,i] u) k‖ := by
  have ht : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  have hf := source hu
  change _ ≤ ‖hat (dx i (dx i (fun _ => u)) 0) k‖
  rw [(hf.coord i).hat_dx ht,hf.hat_dx ht,norm_mul,norm_mul,← mul_assoc,← sq]
  refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (norm_nonneg _)
  simp only [freq,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Complex.norm_ofNat,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_nonneg (by positivity :
      0 ≤ 2 * π * |k i|)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

private theorem frequency (hu : Test u) (k : Vel) :
    ‖hat u k‖ ≤ 2 * (weight k * ‖hat u k‖ +
      ∑ i : Idx, weight k * ‖hat (xDeriv [i,i] u) k‖) := by
  rw [← Finset.mul_sum,← mul_add,mul_left_comm,weight,le_inv_mul_iff₀ (by positivity)]
  have he : ‖k‖ ^ 2 * ‖hat u k‖ ≤ ∑ i : Idx, ‖hat (xDeriv [i,i] u) k‖ := by
    rw [EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => second_hat hu i k
  nlinarith only [he,mul_nonneg (sq_nonneg (1-‖k‖)) (norm_nonneg (hat u k))]

private theorem weighted_le (hu : Test u) (l : List Idx) (hl : l.length ≤ 2) :
    (∫ k, weight k * ‖hat (xDeriv l u) k‖) ≤
      Spectral.size volume weight * Real.sqrt (scalarSq u) := by
  obtain ⟨hm,he⟩ := square_hat (test_jet hu l)
  refine (le_abs_self _).trans ((Spectral.pair_le weight_mem hm).trans ?_)
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (scalar_jet_le u hl))
    (Spectral.size_nonneg ..)

/-- The fixed three-dimensional constant in the squared spatial point estimate. -/
def pointConstant := (8 * Spectral.size volume weight) ^ 2

/-- The H² estimate at any point of space. -/
theorem pointwise (hu : Test u) (x : Vel) : u x ^ 2 ≤ pointConstant * scalarSq u := by
  have ht : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  have hf := source hu
  have hi (i : Idx) (_ : i ∈ Finset.univ) :=
    weight_mem.integrable_mul (square_hat (test_jet hu [i,i])).1
  have hz := weight_mem.integrable_mul (square_hat hu).1
  have h : |u x| ≤ ∫ k, ‖hat u k‖ := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    change ‖toComplex u x‖ ≤ _
    rw [show toComplex u = _ from (hf.inverse_hat ht).symm,Real.fourierInv_eq]
    simpa only [Circle.norm_smul] using norm_integral_le_integral_norm (μ := volume)
      (fun k => Real.fourierChar ⟪k,x⟫ • hat u k)
  have hb := h.trans (integral_mono (hf.integrable_hat ht).norm
    ((hz.add (integrable_finsetSum _ hi)).const_mul 2) (frequency hu))
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_add hz (integrable_finsetSum _ hi),integral_finsetSum _ hi] at hb
  have hl := Finset.sum_le_sum (s := Finset.univ) fun (i : Idx) _ =>
    weighted_le hu [i,i] (by simp)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hz' : (∫ k, weight k * ‖hat u k‖) ≤
      Spectral.size volume weight * Real.sqrt (scalarSq u) := weighted_le hu [] (by simp)
  have h' : |u x| ≤ 8 * Spectral.size volume weight * Real.sqrt (scalarSq u) := by
    simp only [Pi.mul_apply] at hb
    norm_num at hl
    linarith only [hb,hz',hl]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt (scalarSq_nonneg _)] at hs

end BoltzmannBlowup.Fluid.H2
