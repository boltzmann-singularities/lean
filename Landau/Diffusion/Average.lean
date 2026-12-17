module

public import Landau.Diffusion.Geometry
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Averaging the kernel against a velocity density

In §2 and in the approximation of §3.1 (`eq:g`, `eq:delay`), we need both
positive semidefiniteness and strict positivity before cutting off in
phase space. `average_posDef` proves the latter by exhibiting an open set
of relative velocities on which the quadratic form is strictly positive.
It is enough for the density to be positive, without a uniform lower bound.
The last results specialise to the translated density in §2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace Landau

/-- Every coordinate of the kernel is measurable, also through the origin. -/
theorem measurable_K (i j : Fin 3) : Measurable (fun u => K u i j) := by
  have h (k : Fin 3) : Measurable (fun u : Vel => u k) :=
    (PiLp.continuous_apply _ _ k).measurable
  exact measurable_norm.inv.mul (measurable_const.sub
    (((h i).mul (h j)).div (measurable_norm.pow_const (2 : ℕ))))

/-- Continuity of the quadratic form away from the singularity. -/
theorem continuousAt_form_K {u : Vel} (hu : u ≠ 0) (x y : Vel) :
    ContinuousAt (fun v => form (K v) x y) u := by
  simp only [form_K]
  have h := norm_ne_zero_iff.mpr hu
  refine (continuousAt_id.norm.inv₀ h).mul (continuousAt_const.sub ?_)
  exact ((continuousAt_id.inner (𝕜 := ℝ) continuousAt_const).mul
    (continuousAt_id.inner (𝕜 := ℝ) continuousAt_const)).div
    (continuousAt_id.norm.pow 2) (pow_ne_zero 2 h)

/-- The sum over the three unit relative velocities is twice the Euclidean form. -/
theorem sum_form_K_basisVec (x : Vel) :
    ∑ i, form (K (basisVec i)) x x = 2 * ‖x‖ ^ 2 := by
  have hb (i : Fin 3) : ⟪basisVec i, x⟫ = x i := by
    simp [basisVec, EuclideanSpace.inner_single_left]
  have he := (inner_eq_sum x x).symm.trans (real_inner_self_eq_norm_sq x)
  simp only [form_K, norm_basisVec, hb, real_inner_self_eq_norm_sq, inv_one, one_pow, div_one,
    one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, he]
  ring

/-- No nonzero vector can be radial in all three coordinate directions. -/
theorem exists_form_K_pos {x : Vel} (hx : x ≠ 0) :
    ∃ u : Vel, u ≠ 0 ∧ 0 < form (K u) x x := by
  have hp : 0 < ∑ i, form (K (basisVec i)) x x := by
    rw [sum_form_K_basisVec]
    exact mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hx) 2)
  by_contra h
  refine hp.not_ge (Finset.sum_nonpos fun i _ => le_of_not_gt fun hi => ?_)
  exact h ⟨basisVec i, norm_ne_zero_iff.mp (by simp), hi⟩

/-- Integrability hypothesis on the density in the relative velocity variable. -/
def HasPotential (h : Vel → ℝ) : Prop := Integrable (fun u => ‖u‖⁻¹ * h u)

/-- The matrix integral for a density written as a function of relative velocity. -/
def average (h : Vel → ℝ) : Mat := Matrix.of fun i j => ∫ u, K u i j * h u

variable {h : Vel → ℝ}

/-- The scalar Coulomb bound gives absolute convergence coordinatewise. -/
theorem HasPotential.entry (hh : HasPotential h) (hm : Measurable h) (i j : Fin 3) :
    Integrable (fun u => K u i j * h u) := by
  refine (Integrable.norm hh).mono' ((measurable_K i j).mul hm).aestronglyMeasurable
    (.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_K_le_inv u i j) (abs_nonneg _)

/-- The average is symmetric. -/
theorem average_isHermitian (h : Vel → ℝ) : (average h).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [star_trivial, average, Matrix.of_apply]
  exact integral_congr_ae (.of_forall fun u => by
    have hK : K u j i = K u i j := by simpa using (K_isHermitian u).apply i j
    exact congrArg (· * h u) hK)

private theorem form_integrand (h : Vel → ℝ) (x y : Vel) (u : Vel) :
    form (K u) x y * h u = ∑ i, ∑ j, K u i j * h u * x i * y j := by
  simp only [form, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Pointwise pairing commutes with the matrix integral. -/
theorem form_average_of_entries (he : ∀ i j, Integrable (fun u => K u i j * h u))
    (x y : Vel) : form (average h) x y = ∫ u, form (K u) x y * h u := by
  have hf (i j : Fin 3) : Integrable (fun u => K u i j * h u * x i * y j) :=
    ((he i j).mul_const _).mul_const _
  simp only [form_integrand]
  simp only [form, average, Matrix.of_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hf i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  simp only [integral_mul_const]

/-- The kernel quadratic form is absolutely integrable under the potential bound. -/
theorem HasPotential.form_integrable (hh : HasPotential h) (hm : Measurable h) (x y : Vel) :
    Integrable (fun u => form (K u) x y * h u) := by
  simp only [form_integrand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hh.entry hm i j).mul_const _).mul_const _

/-- The trace is twice the scalar potential, including the normalisation of (1.1). -/
theorem trace_average (hh : HasPotential h) (hm : Measurable h) :
    (average h).trace = 2 * ∫ u, ‖u‖⁻¹ * h u := by
  calc
    _ = ∫ u, (K u).trace * h u := by
      simp only [Matrix.trace, Matrix.diag_apply, average, Matrix.of_apply, Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => hh.entry hm i i]
    _ = _ := by simp only [trace_K, mul_assoc, integral_const_mul]

/-- The averaged matrix is positive semidefinite for a nonnegative density. -/
theorem average_posSemidef (hh : HasPotential h) (hm : Measurable h) (hn : 0 ≤ h) :
    (average h).PosSemidef := by
  refine posSemidef_of_form (average_isHermitian _) fun x => ?_
  rw [form_average_of_entries (hh.entry hm)]
  exact integral_nonneg fun u => mul_nonneg (form_K_nonneg u x) (hn u)

/-- Strict positivity before the phase-space cut-off in §3.1. -/
theorem average_posDef (hh : HasPotential h) (hm : Measurable h) (hp : ∀ u, 0 < h u) :
    (average h).PosDef := by
  refine posDef_of_form (average_isHermitian _) fun x hx => ?_
  rw [form_average_of_entries (hh.entry hm)]
  have hn : 0 ≤ (fun u => form (K u) x x * h u) :=
    fun u => mul_nonneg (form_K_nonneg u x) (hp u).le
  rw [integral_pos_iff_support_of_nonneg hn (hh.form_integrable hm x x)]
  obtain ⟨u, hu, hux⟩ := exists_form_K_pos hx
  apply Measure.measure_pos_of_mem_nhds volume (x := u)
  filter_upwards [continuousAt_const.eventually_lt (continuousAt_form_K hu x x) hux] with v hv
  exact (mul_pos hv (hp v)).ne'

/-- An averaged quadratic form is dominated by its scalar potential. -/
theorem form_average_le (hh : HasPotential h) (hm : Measurable h) (hn : 0 ≤ h) (x : Vel) :
    form (average h) x x ≤ (∫ u, ‖u‖⁻¹ * h u) * ‖x‖ ^ 2 := by
  rw [form_average_of_entries (hh.entry hm), ← integral_mul_const]
  refine integral_mono (hh.form_integrable hm x x) (Integrable.mul_const hh _) fun u => ?_
  exact (mul_le_mul_of_nonneg_right (form_K_le u x) (hn u)).trans_eq (by ring)

/-- The shift inside the coefficient convolution (2.1). -/
def shift (s : ℝ) (q : Phase) (u : Vel) : Phase := (q.1 - s • u, q.2 - u)

/-- The relative velocity shift is continuous. -/
@[fun_prop] theorem continuous_shift (s : ℝ) (q : Phase) : Continuous (shift s q) := by
  unfold shift
  fun_prop

/-- Diffusion at a phase point as a matrix average. -/
theorem diffusion_eq_average (s : ℝ) (g : Phase → ℝ) (q : Phase) :
    diffusion s g q = average (g ∘ shift s q) := rfl

/-- Strict positive definiteness of the uncut coefficient in (3.3). -/
theorem diffusion_posDef {s : ℝ} {g : Phase → ℝ} {q : Phase}
    (hi : HasPotential (g ∘ shift s q)) (hm : Measurable g) (hp : ∀ p, 0 < g p) :
    (diffusion s g q).PosDef :=
  average_posDef hi (hm.comp (continuous_shift _ _).measurable) fun _ => hp _

/-- Trace formula for the actual coefficient in §4.3. -/
theorem trace_diffusion {s : ℝ} {g : Phase → ℝ} {q : Phase}
    (hi : HasPotential (g ∘ shift s q)) (hm : Measurable g) :
    (diffusion s g q).trace = 2 * ∫ u, ‖u‖⁻¹ * g (shift s q u) :=
  trace_average hi (hm.comp (continuous_shift _ _).measurable)

end Landau
