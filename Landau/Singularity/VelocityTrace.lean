module

public import Landau.Singularity.TraceDirections
public import Landau.Uniqueness.Equivariance
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Velocity smoothness at time one

Every terminal word with at most one spatial letter can be differentiated
arbitrarily often with respect to velocity, since adjoining a Z letter
preserves this class of words. In particular both the physical trace and
its first spatial derivative are smooth on every velocity slice.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Landau
open Bernstein

namespace Singularity

/-- Coordinate expansion of a linear form on velocity space. -/
theorem velocity_linear_expand (T : Vel →L[ℝ] ℝ) (d : Vel) :
    T d = ∑ i, d i * T (basisVec i) := by
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, Uniqueness.basis_sum]

/-- The three coordinate bounds give a bound on the operator norm. -/
theorem velocity_linear_le {T : Vel →L[ℝ] ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, |T (basisVec i)| ≤ A) : ‖T‖ ≤ 3 * A := by
  refine T.opNorm_le_bound (by positivity) fun d => ?_
  rw [velocity_linear_expand]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, ‖d‖ * A := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Real.norm_eq_abs (T _)]
      exact mul_le_mul (PiLp.norm_apply_le d i) (h i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Taking a velocity derivative of a slice adjoins a Z to the word. -/
theorem mixed_velocity_dir {n : ℕ} (I : Word n) {F : Phase → ℝ} (hF : ContDiff ℝ ∞ F)
    (x v : Vel) (i : Fin 3) :
    fderiv ℝ (fun w => mixed I 1 F (x,w)) v (basisVec i) =
      mixed (prepend (false, i) I) 1 F (x,v) := by
  have he : HasFDerivAt (fun w : Vel => (x,w)) (ContinuousLinearMap.inr ℝ Vel Vel) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hd := (mixed_smooth I 1 hF).differentiable (by simp) (x,v)
  change fderiv ℝ (mixed I 1 F ∘ (fun w => (x,w))) v (basisVec i) = _
  rw [(hd.hasFDerivAt.comp v he).fderiv, mixed_cons _ _ _ hF]
  rfl

end Singularity

namespace Controlled
open Singularity

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g) {n : ℕ}
include hg

/-- The velocity differential on a fixed spatial slice passes to the
limit for words with zero or one spatial letter. -/
theorem mixedTrace_velocity_differential (I : Word n) (hI : wCount I ≤ 1) (x : Vel) :
    ContDiff ℝ 1 (fun v => mixedTrace I g (x,v)) ∧ TendstoUniformly
      (fun t => fderiv ℝ (fun v => mixed I 1 (g t) (x,v)))
      (fderiv ℝ (fun v => mixedTrace I g (x,v))) (𝓝[<] 1) := by
  refine trace_c1_of_increment
    (F := fun t v => mixed I 1 (g t) (x,v)) (A := 3 * (spatialWordConst C (n + 1) * ε))
    (fun t ht => (mixed_smooth I 1 (hg.smooth t ht)).comp (contDiff_const.prodMk contDiff_id))
    ((hg.mixedTrace_tendsto I hI).comp (fun v => (x,v))) ?_
  intro a ha b hb v
  rw [dist_eq_norm_sub, mul_assoc]
  refine velocity_linear_le
    (mul_nonneg (mul_pos (spatialWordConst_pos hg _) hg.pos).le (abs_nonneg _)) fun i => ?_
  have hj : wCount (prepend (false, i) I) ≤ 1 := by simpa [cost] using hI
  have hd := hg.mixed_dist (prepend (false, i) I) hj ha hb (x,v)
  rw [Real.dist_eq] at hd
  rw [sub_apply, mixed_velocity_dir I (hg.smooth a ha),
    mixed_velocity_dir I (hg.smooth b hb)]
  exact hd

/-- Each velocity component of the differential of a terminal word is
the trace of the corresponding longer word. -/
theorem mixedTrace_velocity_dir (I : Word n) (hI : wCount I ≤ 1) (x v : Vel) (i : Fin 3) :
    fderiv ℝ (fun w => mixedTrace I g (x,w)) v (basisVec i) =
      mixedTrace (prepend (false, i) I) g (x,v) := by
  have hj : wCount (prepend (false, i) I) ≤ 1 := by simpa [cost] using hI
  have hc : Continuous (fun A : Vel →L[ℝ] ℝ => A (basisVec i)) :=
    continuous_id.clm_apply continuous_const
  refine tendsto_nhds_unique ((hc.tendsto _).comp
    ((hg.mixedTrace_velocity_differential I hI x).2.tendsto_at v))
    (((hg.mixedTrace_tendsto (prepend (false, i) I) hj).tendsto_at (x,v)).congr' ?_)
  filter_upwards [eventually_preFocus] with t ht
  exact (mixed_velocity_dir I (hg.smooth t ht) x v i).symm

/-- The whole class of limiting words is closed under velocity
differentiation and hence smooth in that variable. -/
theorem mixedTrace_velocity_smooth (I : Word n) (hI : wCount I ≤ 1) (x : Vel) :
    ContDiff ℝ ∞ (fun v => mixedTrace I g (x,v)) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (hg.mixedTrace_velocity_differential I hI x).1.continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨(hg.mixedTrace_velocity_differential I hI x).1.differentiable one_ne_zero,
      by simp, fun d => ?_⟩
    simp_rw [velocity_linear_expand _ d, hg.mixedTrace_velocity_dir I hI]
    exact ContDiff.sum fun i _ => contDiff_const.mul
      (ih (prepend (false, i) I) (by simpa [cost] using hI))

/-- The physical trace is smooth in velocity for every spatial base point. -/
theorem focusTrace_velocity_smooth (x : Vel) :
    ContDiff ℝ ∞ (fun v => focusTrace ε g (x,v)) :=
  contDiff_const.mul (hg.mixedTrace_velocity_smooth (n := 0) Fin.elim0 (by simp) x)

/-- Even the spatial differential of the trace is smooth as a function
of velocity, despite its loss of differentiability in space at zero. -/
theorem focusTrace_spatial_velocity_smooth (x : Vel) :
    ContDiff ℝ ∞ (fun v => fderiv ℝ (fun y => focusTrace ε g (y,v)) x) := by
  rw [contDiff_clm_apply_iff]
  intro d
  simp_rw [velocity_linear_expand _ d, hg.focusTrace_spatial]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_const.mul
    (hg.mixedTrace_velocity_smooth ![(true,i)] (wCount_le _) x))

end Controlled
end Landau
