module

public import BoltzmannBlowup.Torus.Construction.Lattice
public import BoltzmannBlowup.Data.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Real analyticity of the periodic datum

The datum `eq:data` (1.2) is real analytic, as claimed in `theo:main`; the
paper's argument is the first paragraph of §2.1. The lattice sum is not a finite combination of analytic functions, so we
write it as `ε B(V) e^{-A|y|²} G(A, A y)` with `y = x + v` and

  `G(c, w) = ∑ₖ exp(2⟨w,k⟩ - c|k|²)`,

a lattice sum of exponentials of continuous *linear* functionals `ℓₖ`.
Each term has the explicit power series `e^{ℓₖ z₀} (ℓₖ h)ⁿ / n!` at `z₀`,
whose norms are summable over `(k, n)` for `|h| < c₀/2`. A summable family
of power series sums to a power series (`hasFPowerSeriesOnBall_tsum`), so
`G` is analytic on `c > 0` and the datum is analytic on `ℝ³ × ℝ³`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Nat RealInnerProductSpace ContDiff

namespace BoltzmannBlowup.Torus

section Sum

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of power series whose coefficient norms are jointly summable at
radius `ρ` sums to a power series of the sum on the ball of radius `ρ`. -/
theorem hasFPowerSeriesOnBall_tsum {f : ι → E → ℝ} {p : ι → FormalMultilinearSeries ℝ E ℝ}
    {x : E} {ρ : ℝ≥0} (hf : ∀ i, HasFPowerSeriesOnBall (f i) (p i) x ⊤) (hρ : 0 < ρ)
    (hs : Summable fun im : ι × ℕ => ‖p im.1 im.2‖ * (ρ : ℝ) ^ im.2) :
    HasFPowerSeriesOnBall (fun y => ∑' i, f i y) (fun n => ∑' i, p i n) x ρ := by
  set F : ι × ℕ → ℝ := fun im => ‖p im.1 im.2‖ * (ρ : ℝ) ^ im.2 with hF
  have hF0 : 0 ≤ F := fun _ => by positivity
  have hs' : Summable (F ∘ Prod.swap) := (Equiv.prodComm ℕ ι).summable_iff.mpr hs
  have hfib := (summable_prod_of_nonneg (fun _ => hF0 _ : 0 ≤ F ∘ Prod.swap)).mp hs'
  have hsn : ∀ n, Summable fun i => ‖p i n‖ * (ρ : ℝ) ^ n := hfib.1
  have hle : ∀ n, ∑' i, ‖p i n‖ * (ρ : ℝ) ^ n ≤ ∑' im, F im := by
    intro n
    have e : ∑' im, F im = ∑' nm : ℕ × ι, (F ∘ Prod.swap) nm :=
      ((Equiv.prodComm ℕ ι).tsum_eq F).symm
    rw [e, hs'.tsum_prod' hfib.1]
    exact hfib.2.le_tsum n (fun m _ => tsum_nonneg fun i => hF0 _)
  have hρ' : (0 : ℝ) < ρ := hρ
  have hnorm : ∀ n, Summable fun i => ‖p i n‖ := by
    intro n
    have := (hsn n).mul_right ((ρ : ℝ) ^ n)⁻¹
    refine this.congr fun i => ?_
    rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hpn : ∀ n, Summable fun i => p i n := fun n => (hnorm n).of_norm
  refine ⟨?_, ENNReal.coe_pos.mpr hρ, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ (∑' im, F im) fun n => ?_
    calc ‖∑' i, p i n‖ * (ρ : ℝ) ^ n ≤ (∑' i, ‖p i n‖) * (ρ : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hnorm n))
            (by positivity)
      _ = ∑' i, ‖p i n‖ * (ρ : ℝ) ^ n := (tsum_mul_right).symm
      _ ≤ _ := hle n
  · intro y hy
    have hy' : ‖y‖ ≤ ρ := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hy
      exact_mod_cast hy.le
    let g : ι × ℕ → ℝ := fun im => p im.1 im.2 (fun _ => y)
    have hgb : ∀ im, ‖g im‖ ≤ ‖p im.1 im.2‖ * (ρ : ℝ) ^ im.2 := by
      intro im
      refine ((p im.1 im.2).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' _) (norm_nonneg _)
    have hg : Summable g := Summable.of_norm_bounded hs hgb
    have h1 : HasSum (fun i => f i (x + y)) (∑' im, g im) :=
      hg.hasSum.prod_fiberwise fun i =>
        (hf i).hasSum (Metric.mem_eball.2 (edist_lt_top _ _))
    have hgs : HasSum (g ∘ Prod.swap) (∑' im, g im) :=
      (Equiv.prodComm ℕ ι).hasSum_iff.mpr hg.hasSum
    have h2 : HasSum (fun n => (∑' i, p i n) (fun _ => y)) (∑' im, g im) := by
      refine hgs.prod_fiberwise fun n => ?_
      rw [ContinuousMultilinearMap.tsum_eval (hpn n)]
      exact ((hpn n).hasSum.mapL
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ fun _ => y)).summable.hasSum
    rw [h1.tsum_eq]
    exact h2

/-- The power series of `exp ∘ ℓ` at a point with value `exp a` of the exponent. -/
private def expLinSeries (ℓ : E →L[ℝ] ℝ) (a : ℝ) : FormalMultilinearSeries ℝ E ℝ :=
  fun n => (Real.exp a / n !) •
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap (fun _ => ℓ)

/-- Evaluation of `expLinSeries` on the diagonal. -/
private theorem expLinSeries_apply (ℓ : E →L[ℝ] ℝ) (a : ℝ) (n : ℕ) (y : E) :
    expLinSeries ℓ a n (fun _ => y) = Real.exp a * ((ℓ y) ^ n / n !) := by
  simp only [expLinSeries, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul]
  ring

/-- Coefficient norms of `expLinSeries`. -/
private theorem norm_expLinSeries_le (ℓ : E →L[ℝ] ℝ) (a : ℝ) (n : ℕ) :
    ‖expLinSeries ℓ a n‖ ≤ Real.exp a * (‖ℓ‖ ^ n / n !) := by
  unfold expLinSeries
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ) (fun _ : Fin n => ℓ)
  have hm := ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (𝕜 := ℝ) (n := n) (A := ℝ)
  simp only [norm_one, max_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h hm
  calc Real.exp a / n ! * ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
        (fun _ => ℓ)‖ ≤ Real.exp a / n ! * (1 * ‖ℓ‖ ^ n) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hm (by positivity)))
          (by positivity)
    _ = _ := by ring

/-- `exp ∘ ℓ` has the power series `expLinSeries` with infinite radius. -/
private theorem hasFPowerSeriesOnBall_exp_lin (ℓ : E →L[ℝ] ℝ) (x : E) :
    HasFPowerSeriesOnBall (fun z => Real.exp (ℓ z)) (expLinSeries ℓ (ℓ x)) x ⊤ := by
  refine ⟨?_, ENNReal.zero_lt_top, ?_⟩
  · rw [FormalMultilinearSeries.radius_eq_top_of_summable_norm]
    intro r
    refine Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (norm_expLinSeries_le ℓ (ℓ x) n) (by positivity))
      ?_
    have := (Real.summable_pow_div_factorial (‖ℓ‖ * r)).mul_left (Real.exp (ℓ x))
    refine this.congr fun n => ?_
    rw [mul_pow]; ring
  · intro y _
    simp only [expLinSeries_apply]
    rw [map_add, Real.exp_add]
    have := NormedSpace.expSeries_div_hasSum_exp (ℓ y)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _

end Sum

/-- The linear exponent `ℓₖ(c, w) = 2⟨k, w⟩ - |k|² c`. -/
def ell (k : Lattice) : ℝ × Vel →L[ℝ] ℝ :=
  (2 : ℝ) • ((innerSL ℝ (lat k)).comp (ContinuousLinearMap.snd ℝ ℝ Vel)) -
    (‖lat k‖ ^ 2) • ContinuousLinearMap.fst ℝ ℝ Vel

/-- Evaluation of `ℓₖ`. -/
private theorem ell_apply (k : Lattice) (z : ℝ × Vel) :
    ell k z = 2 * ⟪lat k, z.2⟫ - ‖lat k‖ ^ 2 * z.1 := by
  simp [ell, innerSL_apply_apply]

/-- Operator norm bound `‖ℓₖ‖ ≤ 2|k| + |k|²`. -/
private theorem norm_ell_le (k : Lattice) : ‖ell k‖ ≤ 2 * ‖lat k‖ + ‖lat k‖ ^ 2 := by
  unfold ell
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ Vel)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le ℝ ℝ Vel)

/-- The lattice sum of exponentials `G(c, w) = ∑ₖ exp(2⟨k,w⟩ - c|k|²)`. -/
def latticeExp (z : ℝ × Vel) : ℝ := ∑' k : Lattice, Real.exp (ell k z)

/-- `G` is real analytic on `c > 0`. -/
theorem latticeExp_analyticAt {z₀ : ℝ × Vel} (hz : 0 < z₀.1) : AnalyticAt ℝ latticeExp z₀ := by
  set c₀ := z₀.1
  set ρ : ℝ≥0 := ⟨c₀ / 2, by positivity⟩
  have hρ : (ρ : ℝ) = c₀ / 2 := rfl
  set b := ‖z₀.2‖ + c₀ / 2
  set M := 4 * b ^ 2 / c₀
  have hexp : ∀ k : Lattice, ell k z₀ + ‖ell k‖ * ρ ≤ M + -(c₀ / 4 * ‖0 - lat k‖ ^ 2) := by
    intro k
    rw [zero_sub, norm_neg, ell_apply, hρ]
    have h1 : ⟪lat k, z₀.2⟫ ≤ ‖lat k‖ * ‖z₀.2‖ := real_inner_le_norm _ _
    have h2 := mul_le_mul_of_nonneg_right (norm_ell_le k) (by positivity : (0 : ℝ) ≤ c₀ / 2)
    have ha := norm_nonneg (lat k)
    have h3 : 2 * ‖lat k‖ * b ≤ c₀ / 4 * ‖lat k‖ ^ 2 + M := by
      have : c₀ / 4 * ‖lat k‖ ^ 2 + M - 2 * ‖lat k‖ * b = (c₀ * ‖lat k‖ - 4 * b) ^ 2 / (4 * c₀) := by
        simp only [M]; field_simp; ring
      nlinarith [div_nonneg (sq_nonneg (c₀ * ‖lat k‖ - 4 * b)) (by positivity : (0 : ℝ) ≤ 4 * c₀)]
    have hb : 2 * ‖lat k‖ * b = 2 * ‖lat k‖ * ‖z₀.2‖ + ‖lat k‖ * c₀ := by simp only [b]; ring
    have hc : z₀.1 = c₀ := rfl
    rw [hc]
    nlinarith
  have hsum : Summable fun k : Lattice => Real.exp (ell k z₀ + ‖ell k‖ * ρ) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
      (fun k => Real.exp_le_exp.mpr (hexp k)) ?_
    have := (theta_summable (by positivity : 0 < c₀ / 4) 0).mul_left (Real.exp M)
    refine this.congr fun k => ?_
    rw [Real.exp_add]
  have hs : Summable fun im : Lattice × ℕ =>
      ‖expLinSeries (ell im.1) (ell im.1 z₀) im.2‖ * (ρ : ℝ) ^ im.2 := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun im => mul_le_mul_of_nonneg_right (norm_expLinSeries_le _ _ _) (by positivity)) ?_
    refine (summable_prod_of_nonneg fun _ => by positivity).mpr ⟨fun k => ?_, ?_⟩
    · have := (Real.summable_pow_div_factorial (‖ell k‖ * ρ)).mul_left (Real.exp (ell k z₀))
      refine this.congr fun n => ?_
      rw [mul_pow]; ring
    · refine hsum.congr fun k => ?_
      have h : ∑' n : ℕ, Real.exp (ell k z₀) * (‖ell k‖ ^ n / n !) * (ρ : ℝ) ^ n =
          Real.exp (ell k z₀) * ∑' n : ℕ, (‖ell k‖ * ρ) ^ n / n ! := by
        rw [← tsum_mul_left]; congr 1; funext n; rw [mul_pow]; ring
      rw [h, Real.exp_add, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (hasFPowerSeriesOnBall_tsum (fun k => hasFPowerSeriesOnBall_exp_lin (ell k) z₀)
    (by rw [← NNReal.coe_pos, hρ]; positivity) hs).analyticAt

/-- The datum (1.2) through `G`: `ε B e^{-A|y|²} G(A, A y)` with `y = x + v`. -/
theorem datum_eq_latticeExp (d : ℝ) (x v : Vel) :
    datum d x v = d * B v * Real.exp (-(A v * ‖x + v‖ ^ 2)) *
      latticeExp (A v, A v • (x + v)) := by
  unfold datum latticeExp
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [ell_apply, mul_assoc (d * B v), ← Real.exp_add]
  congr 2
  simp only [inner_smul_right, norm_sub_sq_real, real_inner_comm (lat k)]
  ring

/-- `A` is real analytic. -/
theorem A_contDiff : ContDiff ℝ ω A :=
  contDiff_const.add ((width_contDiff κ).pow 2)

/-- Real analyticity of the periodic datum (1.2) on `ℝ³ × ℝ³`. -/
theorem datum_analyticOnNhd (d : ℝ) :
    AnalyticOnNhd ℝ (fun z : Vel × Vel => datum d z.1 z.2) univ := by
  intro z _
  have hA : ContDiff ℝ ω (fun z : Vel × Vel => A z.2) := A_contDiff.comp contDiff_snd
  have hy : ContDiff ℝ ω (fun z : Vel × Vel => z.1 + z.2) := contDiff_fst.add contDiff_snd
  have hpre : ContDiff ℝ ω (fun z : Vel × Vel =>
      d * B z.2 * Real.exp (-(A z.2 * ‖z.1 + z.2‖ ^ 2))) :=
    (contDiff_const.mul ((profile_contDiff κ).comp contDiff_snd)).mul
      ((hA.mul ((contDiff_norm_sq ℝ).comp hy)).neg.exp)
  have hΦ : ContDiff ℝ ω (fun z : Vel × Vel => (A z.2, A z.2 • (z.1 + z.2))) :=
    hA.prodMk (hA.smul hy)
  have hG : AnalyticAt ℝ (latticeExp ∘ fun z : Vel × Vel => (A z.2, A z.2 • (z.1 + z.2))) z :=
    (latticeExp_analyticAt (A_pos z.2)).comp (hΦ.analyticOnNhd z (mem_univ _))
  have h := (hpre.analyticOnNhd z (mem_univ _)).mul hG
  convert h using 1
  funext w
  exact datum_eq_latticeExp d w.1 w.2

end BoltzmannBlowup.Torus
