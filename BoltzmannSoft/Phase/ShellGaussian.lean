module

public import BoltzmannSoft.Phase.ShellDerivative
public import BoltzmannSoft.Phase.Euclidean
public import BoltzmannSoft.Phase.Helmholtz
public import BoltzmannSoft.Data.Gaussian

/-!
# Gaussian domination on a bounded velocity shell

The last paragraph of §2.4 in Theorem 1 (`theo:main`) uses both
integration by parts and time continuity for the fields h_R.
`localized_majorant` gives an integrable majorant for each derivative,
uniform in the time slab. The theorem `field_regular` transfers
the estimates to Euclidean phase space for Fourier analysis.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open BoltzmannSoft.Regular BoltzmannSoft.LineEstimate
open scoped ContDiff

namespace BoltzmannSoft.VelocityPartition

variable {k : Kernel} {d S t : ℝ} {f : Gas}

/-- Spatial Gaussian with compact support in velocity. Its constant
depends on the shell but is independent of time. -/
def envelope (n : ℕ) (z : Phase) : ℝ :=
  Real.exp (-(‖z.1‖ ^ 2) / 8) *
    (shell n).indicator (fun _ => Real.exp ((3 * R n) ^ 2 / 4)) z.2

/-- Absolute integrability of the time-independent Gaussian. -/
theorem envelope_integrable (n : ℕ) : Integrable (envelope n) (volume.prod volume) := by
  have hg : Integrable (fun x : Vel => Real.exp (-(‖x‖ ^ 2) / 8)) := by
    have hi := integrable_focusing_gaussian (t := 1 - Real.sqrt (1/8))
      (by have h := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 1/8); linarith)
    refine hi.congr (ae_of_all _ fun x => ?_)
    simp only [sub_sub_cancel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/8)]
    ring_nf
  have hs : volume (shell n) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (isCompact_closedBall (0 : Vel) (3 * R n)).measure_lt_top)
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_bracket v).trans hv.2
  have hv : Integrable ((shell n).indicator (fun _ => Real.exp ((3 * R n) ^ 2 / 4))) :=
    (integrable_indicator_iff (shell_closed n).measurableSet).mpr (integrableOn_const hs)
  exact hg.mul_prod hv

/-- Completing a square allows replacement of the moving Gaussian by
a fixed centred Gaussian at the cost of a shell-dependent factor. -/
theorem gaussian_le_envelope (ht : t ∈ Icc (0:ℝ) 1) {z : Phase} {n : ℕ}
    (hv : z.2 ∈ shell n) :
    Real.exp (-(‖Y (backward t z)‖ ^ 2) / 4) ≤ envelope n z := by
  have he : Y (backward t z) = z.1 + (1 - t) • z.2 := by
    rw [Y, backward_apply, sub_smul, one_smul]
    dsimp only
    abel
  have h₁ : ‖(1 - t) • z.2‖ ≤ 3 * R n := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans
      ((norm_le_bracket _).trans hv.2)
  have h₂ : ‖z.1‖ ≤ ‖Y (backward t z)‖ + 3 * R n := by
    rw [he]
    refine le_trans ?_ (add_le_add le_rfl h₁)
    exact (le_of_eq (by rw [add_sub_cancel_right] :
      ‖z.1‖ = ‖z.1 + (1-t) • z.2 - (1-t) • z.2‖)).trans (norm_sub_le _ _)
  rw [envelope, indicator_of_mem hv, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₂ 2, sq_nonneg (‖Y (backward t z)‖ - 3 * R n)]

/-- Every derivative of a fixed velocity piece has an integrable
majorant independent of time in the pre-focus slab. -/
theorem localized_majorant (hf : PreFocus k d f) (hT : S < 1) (j n : ℕ) :
    ∃ A : Phase → ℝ, Integrable A (volume.prod volume) ∧ ∀ t ∈ Icc 0 S, ∀ z,
      ‖iteratedFDeriv ℝ j (localized f n t) z‖ ≤ A z := by
  obtain ⟨C,hC,h⟩ := localized_derivative_gaussian hf hT j
  let M := C * (scalarProfile k (R n) * radialWidth k (R n) ^ j)
  have hM : 0 ≤ M := mul_nonneg hC.le (mul_nonneg (scalarProfile_pos k (R_pos n)).le
    (pow_nonneg (radial_pos k (R_pos n)).le _))
  refine ⟨fun z => M * envelope n z,(envelope_integrable n).const_mul _,fun t ht z => ?_⟩
  by_cases hv : z.2 ∈ shell n
  · exact (h n t ht z).trans (mul_le_mul_of_nonneg_left
      (gaussian_le_envelope ⟨ht.1,ht.2.trans hT.le⟩ hv) hM)
  · change _ ≤ M * envelope n z
    rw [localized_derivative_zero f t n j hv, norm_zero, envelope, indicator_of_notMem hv,
      mul_zero, mul_zero]

/-- The real phase piece considered as a complex field on the Hilbert product. -/
def field (f : Gas) (n : ℕ) (t : ℝ) (z : EuclideanPhase) : ℂ :=
  localized f n t z.ofLp

/-- The canonical map from the Hilbert product to the max-norm product. -/
def projection : EuclideanPhase →L[ℝ] Phase :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Vel Vel).toContinuousLinearMap

/-- Both projections are contractions for the Hilbert norm. -/
theorem projection_norm : ‖projection‖ ≤ 1 := by
  apply projection.opNorm_le_bound zero_le_one
  intro z
  change ‖z.ofLp‖ ≤ 1 * ‖z‖
  rw [one_mul, Prod.norm_def]
  exact max_le (WithLp.norm_fst_le Vel z) (WithLp.norm_snd_le Vel z)

/-- Smoothness is unchanged by including ℝ into ℂ and changing the product norm. -/
theorem field_smooth (hf : PreFocus k d f) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) (n : ℕ) : ContDiff ℝ ∞ (field f n t) :=
  Complex.ofRealCLM.contDiff.comp ((localized_smooth hf hT ht n).comp projection.contDiff)

/-- The derivative norm can only decrease when changing from the max norm
to the Euclidean norm on the domain. -/
theorem field_derivative_le (hf : PreFocus k d f) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) (n j : ℕ) (z : EuclideanPhase) :
    ‖iteratedFDeriv ℝ j (field f n t) z‖ ≤
    ‖iteratedFDeriv ℝ j (localized f n t) z.ofLp‖ := by
  have hc := localized_smooth hf hT ht n
  change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ (localized f n t ∘ projection)) z‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (hc.comp projection.contDiff).contDiffAt (by simp),
    projection.iteratedFDeriv_comp_right hc z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) projection_norm)

/-- All derivatives of the Euclidean piece are integrable, justifying
the integration-by-parts identity for arbitrary positive integer powers. -/
theorem field_regular (hf : PreFocus k d f) (hT : S < 1)
    (ht : t ∈ Icc (0:ℝ) S) (n : ℕ) : Helmholtz.RegularField (field f n t) := by
  have hc := field_smooth hf hT ht n
  refine ⟨hc,fun j => ?_⟩
  obtain ⟨A,hA,h⟩ := localized_majorant hf hT j n
  have hi := (WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable hA
  refine hi.mono' ((hc.continuous_iteratedFDeriv (m := j) (by simp)).norm.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  exact (norm_norm _).le.trans ((field_derivative_le hf hT ht n j z).trans (h t ht _))

end BoltzmannSoft.VelocityPartition
