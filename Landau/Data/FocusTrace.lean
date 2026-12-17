module

public import Landau.Data.UniformShear
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The first derivative of the trace

Sections 4.1 and 4.4. We control increments of the full derivative by
increments of the six coordinate derivatives, and pass to the limit
in the definition of differentiability. In particular,
`Controlled.focusTrace_spatial` identifies the spatial derivative
appearing in (1.6) (`eq:cusp`) with the limit of the corresponding
derivative of g.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau

/-- The endpoint in moving variables, without the amplitude factor. -/
def movingTrace (g : ℝ → Phase → ℝ) : Phase → ℝ := mixedTrace (n := 0) Fin.elim0 g

/-- The physical trace at the focusing time. -/
def focusTrace (ε : ℝ) (g : ℝ → Phase → ℝ) (q : Phase) : ℝ := ε * movingTrace g q

/-- The operator norm of a linear form is bounded by the sum of the
absolute values on the six coordinate vectors. -/
theorem norm_phase_linear_le {T : Phase →L[ℝ] ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ d : Direction, |T (dir 1 d)| ≤ A) :
    ‖T‖ ≤ 6 * A := by
  refine T.opNorm_le_bound (by positivity) fun q => ?_
  calc
    _ = ‖∑ d : Direction, phaseCoord q d • T (dir 1 d)‖ := by
      simp only [← map_smul, ← map_sum, sum_phaseCoord_smul_dir]
    _ ≤ ∑ d : Direction, ‖phaseCoord q d • T (dir 1 d)‖ := norm_sum_le _ _
    _ ≤ ∑ _d : Direction, ‖q‖ * A := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [norm_smul, Real.norm_eq_abs (T _)]
      exact mul_le_mul (norm_phaseCoord_le q d) (h d) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Direction]; ring

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Uniform convergence without differentiating. -/
theorem movingTrace_tendsto :
    TendstoUniformly g (movingTrace g) (𝓝[<] 1) :=
  hg.mixedTrace_tendsto (n := 0) Fin.elim0 (by simp)

/-- Time-independent bound on the derivative of g. -/
theorem fderiv_g_bound {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    ‖fderiv ℝ (g t) q‖ ≤ 6 * mixedConst C 1 * (P q.1 q.2 * D (bracket q.2)) := by
  rw [mul_assoc]
  refine norm_phase_linear_le (mul_nonneg (mixedConst_pos hg _).le
    (mul_nonneg (P_pos _ _).le (D_pos (bracket_pos _)).le)) fun d => ?_
  simpa only [Bernstein.mixed_single, Bernstein.directional] using
    hg.mixed_bound ![d] (Bernstein.wCount_le _) ht q

/-- A uniform modulus for the derivative as the time approaches one. -/
theorem fderiv_g_dist {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (q : Phase) :
    dist (fderiv ℝ (g a) q) (fderiv ℝ (g b) q) ≤
      6 * (spatialWordConst C 1 * ε) * |rateTime a - rateTime b| := by
  rw [dist_eq_norm_sub, mul_assoc]
  refine norm_phase_linear_le
    (mul_nonneg (mul_pos (spatialWordConst_pos hg _) hg.pos).le (abs_nonneg _)) fun d => ?_
  simpa only [Bernstein.mixed_single, Bernstein.directional, Real.dist_eq,
    sub_apply] using hg.mixed_dist ![d] (Bernstein.wCount_le _) ha hb q

private theorem movingTrace_hasFDerivAt {G : Phase → Phase →L[ℝ] ℝ}
    (hu : TendstoUniformly (fun t => fderiv ℝ (g t)) G (𝓝[<] 1)) (q : Phase) :
    HasFDerivAt (movingTrace g) (G q) q := by
  refine hasFDerivAt_of_tendstoUniformlyOnFilter
    (f := g) (x := q) (hu.tendstoUniformlyOnFilter.mono_right le_top) ?_
    (Eventually.of_forall (fun y => hg.movingTrace_tendsto.tendsto_at y))
  have ht : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ico (0:ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  filter_upwards [tendsto_fst.eventually ht] with p hp
  exact ((hg.smooth p.1 hp).differentiable (by simp) p.2).hasFDerivAt

/-- The first derivative of the moving trace is the uniform limit of
the first derivatives on the open interval. -/
theorem fderiv_movingTrace_tendsto :
    TendstoUniformly (fun t => fderiv ℝ (g t)) (fderiv ℝ (movingTrace g)) (𝓝[<] 1) := by
  let G := fun q => limUnder (𝓝[<] (1:ℝ)) (fun t => fderiv ℝ (g t) q)
  have hu : TendstoUniformly (fun t => fderiv ℝ (g t)) G (𝓝[<] 1) :=
    uniformLimit_of_increment fun _ ha _ hb q => hg.fderiv_g_dist ha hb q
  have he : fderiv ℝ (movingTrace g) = G := by
    funext q
    exact (hg.movingTrace_hasFDerivAt hu q).fderiv
  rw [he]
  exact hu

/-- Each first derivative is continuous at every point of the trace. -/
theorem movingTrace_c1 : ContDiff ℝ 1 (movingTrace g) := by
  have hu := hg.fderiv_movingTrace_tendsto
  rw [contDiff_one_iff_fderiv]
  constructor
  · exact fun q => (hg.movingTrace_hasFDerivAt hu q).differentiableAt
  · refine hu.continuous (Eventually.frequently ?_)
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t ht
    exact (hg.smooth t ht).continuous_fderiv (by simp)

/-- The physical trace is continuously differentiable. -/
theorem focusTrace_c1 : ContDiff ℝ 1 (focusTrace ε g) := contDiff_const.mul hg.movingTrace_c1

/-- The spatial profile and velocity localisation extend to the derivative at time one. -/
theorem fderiv_movingTrace_bound (q : Phase) :
    ‖fderiv ℝ (movingTrace g) q‖ ≤ 6 * mixedConst C 1 * (P q.1 q.2 * D (bracket q.2)) := by
  refine le_of_tendsto (hg.fderiv_movingTrace_tendsto.tendsto_at q).norm ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t ht
  exact hg.fderiv_g_bound ht q

/-- Passing from the limiting Fréchet derivative to an arbitrary basis direction. -/
theorem fderiv_movingTrace_dir (q : Phase) (d : Direction) :
    fderiv ℝ (movingTrace g) q (dir 1 d) = mixedTrace ![d] g q := by
  have h := (hg.mixedTrace_tendsto ![d] (Bernstein.wCount_le _)).tendsto_at q
  simp only [Bernstein.mixed_single, Bernstein.directional] at h
  have hc : Continuous (fun A : Phase →L[ℝ] ℝ => A (dir 1 d)) :=
    continuous_id.clm_apply continuous_const
  exact tendsto_nhds_unique ((hc.tendsto _).comp
    (hg.fderiv_movingTrace_tendsto.tendsto_at q)) h

/-- Multiplication by the amplitude commutes with differentiating the trace. -/
theorem fderiv_focusTrace (q : Phase) :
    fderiv ℝ (focusTrace ε g) q = ε • fderiv ℝ (movingTrace g) q :=
  (((hg.movingTrace_c1.differentiable one_ne_zero) q).hasFDerivAt.const_mul ε).fderiv

/-- Identification of the spatial derivative used for the cusp. -/
theorem focusTrace_spatial (x v : Vel) (i : Fin 3) :
    fderiv ℝ (fun y : Vel => focusTrace ε g (y, v)) x (basisVec i) =
      ε * mixedTrace ![(true, i)] g (x, v) := by
  have h : HasFDerivAt (fun y : Vel => (y, v)) (ContinuousLinearMap.inl ℝ Vel Vel) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have h' := ((hg.focusTrace_c1.differentiable one_ne_zero (x,v)).hasFDerivAt.comp x h).fderiv
  change fderiv ℝ (focusTrace ε g ∘ (fun y : Vel => (y, v))) x (basisVec i) = _
  rw [h', hg.fderiv_focusTrace, ← hg.fderiv_movingTrace_dir]
  simp [dir]

end Controlled
end Landau
