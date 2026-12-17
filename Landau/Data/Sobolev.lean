module

public import Landau.Data.Moments
public import Landau.Data.Statements
public import Landau.Data.Weights

/-!
# Small H² and Cᵦ² initial data

The initial-data clause of Theorem 1 (`theo:main`), equation (1.2)
(`eq:data`). We first undo the free shear in the derivative estimates.
A single bounded and square-integrable function controls every derivative
through order two. The proof of `smallDatum_holds` uses the classical
derivative definition of H² on smooth functions, without passing to
Fourier space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ContDiff

namespace Landau

/-- Differentiation commutes with a linear shear after applying the
same shear to each of the directions. -/
theorem iteratedFDeriv_shear {n : ℕ} {F : Phase → ℝ} (hF : ContDiff ℝ n F)
    (ε s : ℝ) (z : Phase) :
    iteratedFDeriv ℝ n (fun p : Phase => ε * F (shearCLM s p)) z =
      ε • (iteratedFDeriv ℝ n F (shearCLM s z)).compContinuousLinearMap
        (fun _ => shearCLM s) := by
  change iteratedFDeriv ℝ n (ε • (F ∘ shearCLM s)) z = _
  rw [iteratedFDeriv_const_smul_apply (hF.comp (shearCLM s).contDiff).contDiffAt,
    (shearCLM s).iteratedFDeriv_comp_right hF z le_rfl]

/-- Cost of the shear in Fréchet operator norm. -/
theorem norm_iteratedFDeriv_shear_le {n : ℕ} {F : Phase → ℝ} (hF : ContDiff ℝ n F)
    (ε s : ℝ) (z : Phase) :
    ‖iteratedFDeriv ℝ n (fun p : Phase => ε * F (shearCLM s p)) z‖ ≤
      |ε| * (‖iteratedFDeriv ℝ n F (shearCLM s z)‖ * (1 + |s|) ^ n) := by
  rw [iteratedFDeriv_shear hF, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_) (abs_nonneg ε)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_shearCLM_le s) _)
    (norm_nonneg _)

/-- L² norm of the common unit-amplitude second-derivative majorant in moving
coordinates. Its finiteness follows from `integrable_sq_PD2`. -/
def PD2norm : ℝ :=
  Real.sqrt (∫ z : Phase, (P z.1 z.2 * D (bracket z.2) ^ 2) ^ 2 ∂volume.prod volume)

/-- Bounds in both norms from the same sheared majorant. This also applies
on a compact interval of the solution before focusing. -/
theorem derivative_bounds_of_PD2 {n : ℕ} {F : Phase → ℝ} {s A : ℝ}
    (hF : ContDiff ℝ n F) (hA : 0 ≤ A)
    (h : ∀ z, ‖iteratedFDeriv ℝ n F z‖ ≤ A * (P (z.1 + s • z.2) z.2 * D (bracket z.2) ^ 2)) :
    (∀ z, ‖iteratedFDeriv ℝ n F z‖ ≤ A) ∧
    Integrable (fun z => ‖iteratedFDeriv ℝ n F z‖ ^ 2) (volume.prod volume) ∧
    Real.sqrt (∫ z, ‖iteratedFDeriv ℝ n F z‖ ^ 2 ∂volume.prod volume) ≤ A * PD2norm := by
  have hi := (integrable_sq_PD2 s).const_mul (A ^ 2)
  have hs (z : Phase) :
      ‖iteratedFDeriv ℝ n F z‖ ^ 2 ≤ A ^ 2 * (P (z.1 + s • z.2) z.2 * D (bracket z.2) ^ 2) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (h z) 2).trans_eq (mul_pow _ _ _)
  have hc := ((hF.continuous_iteratedFDeriv (m := n) le_rfl).norm.pow 2)
  have hi' := hi.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun z => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hs z))
  refine ⟨fun z => (h z).trans (mul_le_of_le_one_right hA (P_mul_D_sq_le_one _ _)), hi', ?_⟩
  refine (Real.sqrt_le_sqrt (integral_mono hi' hi hs)).trans_eq ?_
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]
  exact congrArg (fun a : ℝ => A * Real.sqrt a)
    (integral_flight_shear s (fun z => (P z.1 z.2 * D (bracket z.2) ^ 2) ^ 2))

/-- Each phase derivative through order two is dominated by the majorant
in §4.1. Its constant is chosen before the amplitude. -/
theorem datum_derivative_majorant {n : ℕ} (hn : n ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (fun p : Phase => datum ε p.1 p.2) z‖ ≤
        C * ε * (P (z.1 + (1 : ℝ) • z.2) z.2 * D (bracket z.2) ^ 2) := by
  obtain ⟨C, hC, h⟩ := P_deriv_norm_bound n
  refine ⟨C * 2 ^ n, by positivity, fun ε hε z => ?_⟩
  have hs := norm_iteratedFDeriv_shear_le (P_contDiff.of_le (m := (n : ℕ∞ω)) (by simp)) ε 1 z
  simp only [shearCLM_apply, one_smul, abs_of_pos hε, abs_one, one_add_one_eq_two] at hs
  rw [one_smul]
  refine hs.trans ?_
  have hb := h (z.1 + z.2, z.2)
  have hD := one_le_D (one_le_bracket z.2)
  have hp := P_pos (z.1 + z.2) z.2
  have hb' : ‖iteratedFDeriv ℝ n (fun p : Phase => P p.1 p.2) (z.1 + z.2, z.2)‖ ≤
      C * P (z.1 + z.2) z.2 * D (bracket z.2) ^ 2 :=
    hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hn) (mul_nonneg hC hp.le))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (2 : ℝ)^n))
    hε.le).trans_eq (by ring)

/-- Increasing the numerical norm constant does not affect the datum. -/
theorem SmallDatum.mono {ε C C' : ℝ} (h : SmallDatum ε C) (hε : 0 ≤ ε) (hC : C ≤ C') :
    SmallDatum ε C' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun j hj => ?_⟩
  obtain ⟨hb, hi, hl⟩ := h.2.2.2 j hj
  have hm := mul_le_mul_of_nonneg_right hC hε
  exact ⟨fun z => (hb z).trans hm, hi, hl.trans hm⟩

/-- The initial-data clause of Theorem 1 for every positive amplitude.
Smallness of ε is needed only for the evolution. -/
theorem smallDatum_holds :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → SmallDatum ε C := by
  choose c hc h using fun n : Fin 3 => datum_derivative_majorant (n := n.val)
    (Nat.le_of_lt_succ n.isLt)
  let K := 1 + ∑ n, c n
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun n _ => hc n)
  have hM : 0 < max 1 PD2norm := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K * max 1 PD2norm, mul_pos hK hM, fun ε hε => ?_⟩
  refine ⟨fun x v => datum_pos hε x v, datum_analytic ε, (datum_analytic ε).contDiff,
    fun j hj => ?_⟩
  let i : Fin 3 := ⟨j, Nat.lt_succ_of_le hj⟩
  have hci : c i ≤ K := (Finset.single_le_sum (f := c) (fun n _ => hc n)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have h' (z : Phase) :
      ‖iteratedFDeriv ℝ j (fun p : Phase => datum ε p.1 p.2) z‖ ≤
        K * ε * (P (z.1 + (1 : ℝ) • z.2) z.2 * D (bracket z.2) ^ 2) :=
    (h i ε hε z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hci hε.le)
      (mul_nonneg (P_pos _ _).le (sq_nonneg _)))
  obtain ⟨hb, hi, hl⟩ := derivative_bounds_of_PD2 (datum_analytic ε).contDiff
    (mul_pos hK hε).le h'
  have hKE := (mul_pos hK hε).le
  refine ⟨fun z => (hb z).trans ?_, hi, hl.trans ?_⟩
  · rw [mul_right_comm K]
    exact le_mul_of_one_le_right hKE (le_max_left _ _)
  · rw [mul_right_comm K (max _ _)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hKE

end Landau
