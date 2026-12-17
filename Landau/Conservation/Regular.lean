module

public import Landau.Conservation.Invariant
public import Landau.Diffusion.Average

/-!
# A radial regularisation of the Coulomb matrix

Section 4.1, weak form of (1.1) (`eq:Landau`). We replace the singular
kernel by `(‖u‖² I − u ⊗ u) / (δ² + ‖u‖²)^(3/2)`. It retains both the
radial null direction and the exact cancellation for the energy test,
and is bounded by the Coulomb kernel in absolute value entry by entry.
`tendsto_reg` removes this regularisation, including at u = 0.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Landau.Conservation

/-- Regularised radial distance. -/
def radius (δ : ℝ) (u : Vel) : ℝ := Real.sqrt (δ ^ 2 + ‖u‖ ^ 2)

/-- An entry of the regularised diffusion matrix. -/
def reg (δ : ℝ) (i j : Fin 3) (u : Vel) : ℝ :=
  (‖u‖ ^ 2 * (if i = j then 1 else 0) - u i * u j) / radius δ u ^ 3

/-- A component of the divergence of the regularised matrix. -/
def drift (δ : ℝ) (i : Fin 3) (u : Vel) : ℝ := -2 * u i / radius δ u ^ 3

/-- Negative double divergence of the regularised matrix. -/
def source (δ : ℝ) (u : Vel) : ℝ := 6 * δ ^ 2 / radius δ u ^ 5

/-- The radial identity used to simplify derivatives. -/
theorem radius_sq (δ : ℝ) (u : Vel) : radius δ u ^ 2 = δ ^ 2 + ‖u‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The regularised radius dominates the regularisation parameter. -/
theorem le_radius (δ : ℝ) (u : Vel) : δ ≤ radius δ u :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- The regularised radius dominates the original radius. -/
theorem norm_le_radius (δ : ℝ) (u : Vel) : ‖u‖ ≤ radius δ u :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- Positivity of the regularised radius, including at u = 0. -/
theorem radius_pos {δ : ℝ} (hδ : 0 < δ) (u : Vel) : 0 < radius δ u :=
  hδ.trans_le (le_radius _ _)

/-- The regularisation is continuous in the spatial argument. -/
@[fun_prop] theorem continuous_radius (δ : ℝ) : Continuous (radius δ) := by
  unfold radius
  fun_prop

/-- Evenness of the regularised radius. -/
@[simp] theorem radius_neg (δ : ℝ) (u : Vel) : radius δ (-u) = radius δ u := by
  simp [radius]

/-- The radius at zero regularisation is the Euclidean norm. -/
@[simp] theorem radius_zero (u : Vel) : radius 0 u = ‖u‖ := by
  simp [radius, Real.sqrt_sq (norm_nonneg _)]

/-- Symmetry of the regularised matrix. -/
theorem reg_comm (δ : ℝ) (i j : Fin 3) (u : Vel) : reg δ i j u = reg δ j i u := by
  simp only [reg, eq_comm (a := i) (b := j), mul_comm (u i) (u j)]

/-- The regularised matrix is even in relative velocity. -/
@[simp] theorem reg_neg (δ : ℝ) (i j : Fin 3) (u : Vel) : reg δ i j (-u) = reg δ i j u := by
  simp [reg]

/-- The regularised drift is odd in relative velocity. -/
@[simp] theorem drift_neg (δ : ℝ) (i : Fin 3) (u : Vel) : drift δ i (-u) = -drift δ i u := by
  simp [drift, neg_div]

/-- The regularised matrix is a scalar multiple of the original one. -/
theorem reg_eq (δ : ℝ) (i j : Fin 3) (u : Vel) :
    reg δ i j u = (‖u‖ / radius δ u) ^ 3 * K u i j := by
  by_cases hu : u = 0
  · simp [hu, reg]
  have hn := norm_pos_iff.mpr hu
  have hr := hn.trans_le (norm_le_radius δ u)
  simp only [reg, K, Matrix.of_apply]
  field_simp

/-- The radial null direction survives the regularisation. -/
theorem reg_radial (δ : ℝ) (j : Fin 3) (u : Vel) : ∑ i, reg δ i j u * u i = 0 := by
  simp only [reg_eq, mul_assoc, ← Finset.mul_sum, ← form_basisVec, form_K_radial, mul_zero]

/-- The exact trace of the regularised matrix. -/
theorem trace_reg (δ : ℝ) (u : Vel) :
    ∑ i, reg δ i i u = 2 * ‖u‖ ^ 2 / radius δ u ^ 3 := by
  have h := (inner_eq_sum u u).symm.trans (real_inner_self_eq_norm_sq u)
  simp only [reg, ite_true, mul_one, ← Finset.sum_div, Finset.sum_sub_distrib, h,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- An integrable local singularity bounds every regularised entry. -/
theorem abs_reg_le_inv {δ : ℝ} (hδ : 0 < δ) (i j : Fin 3) (u : Vel) :
    |reg δ i j u| ≤ ‖u‖⁻¹ := by
  have hr := radius_pos hδ u
  have h := (div_le_one hr).mpr (norm_le_radius δ u)
  rw [reg_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖u‖ / radius δ u) ^ 3)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity) h)).trans
    (abs_K_le_inv _ _ _)

/-- Pointwise convergence of every entry as δ tends to zero. -/
theorem tendsto_reg (i j : Fin 3) (u : Vel) :
    Tendsto (fun δ => reg δ i j u) (𝓝 0) (𝓝 (K u i j)) := by
  by_cases hu : u = 0
  · simp [hu, reg]
  have h : Tendsto (fun δ => radius δ u) (𝓝 0) (𝓝 ‖u‖) := by
    have hc : Continuous (fun δ => radius δ u) := by unfold radius; fun_prop
    simpa only [radius_zero] using hc.tendsto 0
  have he := (((tendsto_const_nhds (x := ‖u‖)).div h (norm_ne_zero_iff.mpr hu)).pow 3).mul_const
    (K u i j)
  rw [div_self (norm_ne_zero_iff.mpr hu), one_pow, one_mul] at he
  simpa only [reg_eq, Pi.div_apply] using he

/-- The coefficient remaining after integrating the derivatives off the
distribution and onto an invariant. -/
def weakCoeff (δ : ℝ) (p : Invariant) (v w : Vel) : ℝ :=
  p.curvature * (∑ i, reg δ i i (v - w)) +
    2 * ∑ i, drift δ i (v - w) * p.grad i v

/-- For every positive regularisation scale, and even at zero, testing
the symmetrised equation against a collision invariant gives zero. -/
theorem weakCoeff_cancel (δ : ℝ) (p : Invariant) (v w : Vel) :
    weakCoeff δ p v w + weakCoeff δ p w v = 0 := by
  have hg : (∑ i, drift δ i (v - w) * p.grad i v) +
      (∑ i, drift δ i (w - v) * p.grad i w) =
      -2 * p.curvature * ‖v - w‖ ^ 2 / radius δ (v - w) ^ 3 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i, (-2 * p.curvature / radius δ (v - w) ^ 3) *
          ((v - w) i * (v - w) i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show w - v = -(v - w) by abel, drift_neg, neg_mul, ← sub_eq_add_neg,
          ← mul_sub, p.grad_sub, drift]
        ring
      _ = _ := by
        rw [← Finset.mul_sum, ← inner_eq_sum, real_inner_self_eq_norm_sq]
        ring
  rw [weakCoeff, weakCoeff, trace_reg, trace_reg, norm_sub_rev, show w - v = -(v - w) by abel,
    radius_neg, norm_neg]
  rw [show w - v = -(v - w) by abel] at hg
  rw [add_add_add_comm, ← mul_add 2, hg]
  ring

end Landau.Conservation
