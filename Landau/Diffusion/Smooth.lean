module

public import Landau.Diffusion.Domination
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of the matrix in the moving variables

Section 2.2, before the split in (`eq:coeff`). The translation is
differentiated at fixed u. We put the successive integrals into one
Taylor series on each bounded ball of phase points. Uniqueness of
the derivatives identifies all mixed words with the corresponding
integrated words. This also permits unscaled spatial derivatives in
the proof of Theorem 1.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Landau

/-- The successive multilinear forms obtained by differentiating only the input. -/
def matrixSeries (s : ℝ) (h : Phase → ℝ) (i j : Fin 3) (q : Phase) (u : Vel) :
    FormalMultilinearSeries ℝ Phase ℝ :=
  fun n => K u i j • iteratedFDeriv ℝ n h (shift s q u)

variable {s δ R N : ℝ} {h : Phase → ℝ} {n : ℕ}

/-- Measurability in the integration variable for every term of the series. -/
theorem aestronglyMeasurable_matrixSeries (hh : ContDiff ℝ ∞ h)
    (s : ℝ) (i j : Fin 3) (q : Phase) (n : ℕ) :
    AEStronglyMeasurable (fun u => matrixSeries s h i j q u n) volume := by
  have hd : Continuous (iteratedFDeriv ℝ n h) := hh.continuous_iteratedFDeriv (by simp)
  exact (measurable_K i j).aestronglyMeasurable.smul
    (hd.comp (continuous_shift s q)).aestronglyMeasurable

/-- The series is the ordinary Taylor series of each translated integrand. -/
theorem matrixSeries_eq (hh : ContDiff ℝ ∞ h) (s : ℝ) (i j : Fin 3) (u : Vel) :
    (fun q => matrixSeries s h i j q u) =
      ftaylorSeries ℝ (fun q => K u i j * h (shift s q u)) := by
  let a : Phase := (s • u, u)
  have hd : ContDiff ℝ ∞ (fun q : Phase => h (q - a)) :=
    hh.comp (contDiff_id.sub contDiff_const)
  funext q n
  change K u i j • iteratedFDeriv ℝ n h (q - a) =
    iteratedFDeriv ℝ n (K u i j • (fun p : Phase => h (p - a))) q
  rw [iteratedFDeriv_const_smul_apply (hd.of_le (by simp)).contDiffAt, iteratedFDeriv_comp_sub]

/-- A bound uniform in q on every ball, and in s above a positive threshold. -/
theorem norm_matrixSeries_le (hs : s ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hn : NormBound n s N h) (i j : Fin 3) {q : Phase} (hq : ‖q‖ ≤ R) (u : Vel) :
    ‖matrixSeries s h i j q u n‖ ≤
      (6 ^ n * (δ⁻¹ ^ n * localFactor δ R N n)) * coulombTail δ u := by
  rw [matrixSeries, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul (abs_K_le_inv _ _ _) (hn.iteratedFDeriv_shift_le hs hδ hδs le_rfl hq u)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold coulombTail
  ring

/-- Absolute convergence of each integrated multilinear differential. -/
theorem integrable_matrixSeries (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hn : NormBound n s N h) (i j : Fin 3) (q : Phase) :
    Integrable (fun u => matrixSeries s h i j q u n) :=
  ((integrable_coulombTail hs.1).const_mul _).mono'
    (aestronglyMeasurable_matrixSeries hh s i j q n)
    (.of_forall (norm_matrixSeries_le hs hs.1 le_rfl hn i j (q := q) le_rfl))

/-- Integrating the derivatives does give a Taylor series for the averaged kernel. -/
theorem diffusion_series (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ k : ℕ, ∃ N : ℝ, NormBound k s N h) (i j : Fin 3) (R : ℝ) :
    HasFTaylorSeriesUpToOn ∞ (fun p => diffusion s h p i j)
      (fun p n => ∫ u, matrixSeries s h i j p u n) (Metric.ball 0 R) := by
  choose A hA using hb
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound
    (F := fun p u => K u i j * h (shift s p u))
    (p := matrixSeries s h i j)
    (bound := fun n u => (6 ^ n * (s⁻¹ ^ n * localFactor s R (A n) n)) * coulombTail s u)
    Metric.isOpen_ball (fun p _ n _ => aestronglyMeasurable_matrixSeries hh s i j p n)
    (.of_forall fun u p hp n _ => ?_)
    (fun _ _ => (integrable_coulombTail hs.1).const_mul _) (.of_forall fun u => ?_)
  · exact norm_matrixSeries_le hs hs.1 le_rfl (hA n) i j
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hp).le) u
  · rw [matrixSeries_eq hh]
    have hf : ContDiff ℝ ∞ (fun p => K u i j * h (shift s p u)) :=
      contDiff_const.mul (hh.comp (show ContDiff ℝ ∞ (fun p => shift s p u) by
        unfold shift
        fun_prop))
    exact hf.ftaylorSeries.hasFTaylorSeriesUpToOn _

/-- Every matrix entry is smooth in the phase point. -/
theorem diffusion_smooth (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ k : ℕ, ∃ N : ℝ, NormBound k s N h) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun p => diffusion s h p i j) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  exact (diffusion_series hs hh hb i j (‖q‖ + 1)).contDiffOn.contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simp))

/-- Derivative of the actual convolution as a Bochner integral of multilinear maps. -/
theorem iteratedFDeriv_diffusion (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ k : ℕ, ∃ N : ℝ, NormBound k s N h) (n : ℕ) (q : Phase) (i j : Fin 3) :
    iteratedFDeriv ℝ n (fun p => diffusion s h p i j) q =
      ∫ u, matrixSeries s h i j q u n := by
  have hq : q ∈ Metric.ball (0 : Phase) (‖q‖ + 1) := by simp
  have he := (diffusion_series hs hh hb i j (‖q‖ + 1)).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (by simp) Metric.isOpen_ball.uniqueDiffOn hq
  rwa [iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hq, eq_comm] at he

/-- Absolute convergence for a word evaluated at any fixed scale a. -/
theorem hasPotential_mixed_at (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ k : ℕ, ∃ N : ℝ, NormBound k s N h) (I : Word n) (a : ℝ) (q : Phase) :
    HasPotential (mixed I a h ∘ shift s q) := by
  obtain ⟨N, hN⟩ := hb n
  have hi := (hasPotential_mixed hs hh hN le_rfl I q)
  refine (Integrable.const_mul hi ((a / s) ^ wCount I)).congr (.of_forall fun u => ?_)
  simp only [Function.comp_apply]
  have he := Bernstein.mixed_scale I (a / s) s h (shift s q u)
  rw [div_mul_cancel₀ _ hs.1.ne'] at he
  rw [he, mul_left_comm]

/-- Differentiate with the integration variable fixed, allowing a different
scale for the derivatives than for the displacement, as needed in §4. -/
theorem mixed_diffusion_at (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ k : ℕ, ∃ N : ℝ, NormBound k s N h) (I : Word n) (a : ℝ) (q : Phase) (i j : Fin 3) :
    mixed I a (fun p => diffusion s h p i j) q =
      ∫ u, K u i j * mixed I a h (shift s q u) := by
  obtain ⟨N, hN⟩ := hb n
  rw [mixed, iteratedFDeriv_diffusion hs hh hb,
    ContinuousMultilinearMap.integral_apply (integrable_matrixSeries hs hh hN i j q)]
  rfl

/-- Differentiation formula with exactly the W and Z fields of §2. -/
theorem mixed_diffusion (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ k : ℕ, ∃ N : ℝ, NormBound k s N h) (I : Word n) (q : Phase) (i j : Fin 3) :
    mixed I s (fun p => diffusion s h p i j) q =
      ∫ u, K u i j * mixed I s h (shift s q u) :=
  mixed_diffusion_at hs hh hb I s q i j

end Landau
