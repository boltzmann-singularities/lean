module

public import Landau.Threshold.Datum
public import Landau.Data.Weights

/-!
# Schwartz sections of the focusing profile

The constants in the Schwartz bounds here may depend on the fixed
velocity. The pointwise derivatives keep the factor P Dⁿ with a
constant uniform in velocity, which will allow a separate L² estimate
at the endpoint n = 2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ContDiff SchwartzMap
namespace Landau.Threshold

variable {ε : ℝ}

/-- Restrict the phase function to an affine copy of spatial three-space.
The inclusion is an isometry and therefore costs no derivative norm. -/
theorem affine_norm_le {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : Phase) (x : Vel) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z : Vel => f ((z, 0) + w)) x‖ ≤
      ‖iteratedFDeriv ℝ n f ((x, 0) + w)‖ := by
  let ι := ContinuousLinearMap.inl ℝ Vel Vel
  let F (q : Phase) := f (q + w)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ n (F ∘ ι) x‖ ≤ ‖iteratedFDeriv ℝ n f (ι x + w)‖
  rw [ι.iteratedFDeriv_comp_right hF x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp only [ι, ContinuousLinearMap.norm_inl, Finset.prod_const_one, mul_one]
  unfold F
  rw [iteratedFDeriv_comp_add_right]

/-- Smoothness at all orders for a fixed velocity. -/
theorem spatial_input_smooth (ε : ℝ) (v : Vel) : ContDiff ℝ ∞ (spatial (input ε) v) :=
  Complex.ofRealCLM.contDiff.comp
    ((datum_analytic ε).contDiff.comp (contDiff_id.prodMk contDiff_const))

private theorem scaled_norm {u : Vel → ℝ} (hu : ContDiff ℝ ∞ u) (hε : 0 < ε)
    (x : Vel) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z : Vel => ((ε * u z : ℝ) : ℂ)) x‖ =
      ε * ‖iteratedFDeriv ℝ n u x‖ := by
  have hs : ContDiff ℝ ∞ (ε • u) := contDiff_const.smul hu
  change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ (ε • u)) x‖ = _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp),
    iteratedFDeriv_const_smul_apply (hu.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg hε.le]

private theorem translated_norm (x v : Vel) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z => P (z + v) v) x‖ ≤
      ‖iteratedFDeriv ℝ n (fun p : Phase => P p.1 p.2) (x + v, v)‖ := by
  have hP : ContDiff ℝ ∞ (fun q : Phase => P q.1 q.2) := P_contDiff.of_le (by simp)
  have hu := affine_norm_le hP (v, v) x n
  have he (z : Vel) : ((z, (0 : Vel)) + (v, v)) = (z + v, v) := by simp
  simp_rw [he] at hu
  exact hu

/-- Uniform derivative control of the spatial sections by the profile weight. -/
theorem spatial_input_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ v x : Vel,
      ‖iteratedFDeriv ℝ n (spatial (input ε) v) x‖ ≤
        ε * C * (P (x + v) v * D (bracket v) ^ n) := by
  obtain ⟨C, hC, h⟩ := P_deriv_norm_bound n
  refine ⟨C, hC, ?_⟩
  intro ε hε v x
  have hg : ContDiff ℝ ∞ (fun z : Vel => P (z + v) v) := by
    have hP : ContDiff ℝ ∞ (fun q : Phase => P q.1 q.2) := P_contDiff.of_le (by simp)
    have hτ : ContDiff ℝ ∞ (fun z : Vel => (z + v, v)) := by fun_prop
    simpa only [Function.comp_def] using hP.comp hτ
  have hd := (translated_norm x v n).trans (h (x + v, v))
  have he : spatial (input ε) v = fun z : Vel => ((ε * P (z + v) v : ℝ) : ℂ) := rfl
  rw [he, scaled_norm hg hε]
  exact (mul_le_mul_of_nonneg_left hd hε.le).trans_eq (by ring)

/-- Spatial decay of the translated profile absorbs every fixed polynomial
in the physical space variable. -/
theorem norm_pow_input_le (k : ℕ) (x v : Vel) :
    ‖x‖ ^ k * P (x + v) v ≤ (1 + ‖v‖) ^ k * (Real.exp 1 * k.factorial) := by
  have hx : ‖x‖ ≤ (1 + ‖v‖) * bracket (x + v) := by
    have h : ‖x‖ ≤ ‖x + v‖ + ‖v‖ := by simpa using norm_sub_le (x + v) v
    rw [add_mul, one_mul]
    exact h.trans (add_le_add (norm_le_bracket _) (le_mul_of_one_le_right
      (norm_nonneg v) (one_le_bracket _)))
  have hp : P (x + v) v ≤ Real.exp (1 - bracket (x + v)) := by
    unfold P
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      ((mul_le_of_le_one_right (B_pos (bracket_pos _)).le (Phi_le_one _)).trans
        (B_le_one (one_le_bracket _)))
  have hb := bracket_pos (x + v)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) hp (P_pos _ _).le
    (by positivity)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (bracket_pow_mul_exp_le k _) (by positivity)

/-- Each section is a Schwartz function of the space variable. -/
def inputSchwartz (hε : 0 < ε) (v : Vel) : 𝓢(Vel, ℂ) where
  toFun := spatial (input ε) v
  smooth' := spatial_input_smooth ε v
  decay' := by
    intro k n
    obtain ⟨C, hC, h⟩ := spatial_input_bound n
    refine ⟨ε * C * D (bracket v) ^ n * ((1 + ‖v‖) ^ k * (Real.exp 1 * k.factorial)), ?_⟩
    intro x
    refine (mul_le_mul_of_nonneg_left (h hε v x) (by positivity)).trans ?_
    have hd := D_pos (bracket_pos v)
    convert mul_le_mul_of_nonneg_left (norm_pow_input_le k x v)
      (by positivity : 0 ≤ ε * C * D (bracket v) ^ n) using 1
    ring

/-- The Schwartz representative is the literal spatial restriction. -/
@[simp] theorem inputSchwartz_coe (hε : 0 < ε) (v : Vel) :
    (inputSchwartz hε v : Vel → ℂ) = spatial (input ε) v := rfl

end Landau.Threshold
