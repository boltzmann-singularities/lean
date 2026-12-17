module

public import Landau.Bernstein.Maximum
public import Landau.Diffusion.Geometry
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Diffusion at a spatial maximum and the product rule

The matrix in §§3.1–3.3 may be singular where the cutoff vanishes.
Here we prove `diffuse_nonpos_of_max` by decomposing a positive semidefinite
matrix into rank-one forms. The product and square rules
`diffuse_mul` and `diffuse_sq` give the quadratic terms of `eq:comm` and
the energy inequality in §3.2.
-/

@[expose] public section
noncomputable section

namespace Landau.Bernstein

/-- The gradient Y = Z + W in the velocity coordinates at fixed position. -/
def yGrad (s : ℝ) (g : Phase → ℝ) (q : Phase) : Vel :=
  WithLp.toLp 2 (fun i => fderiv ℝ g q (yDir s i))

/-- Components of the Y gradient. -/
@[simp] theorem yGrad_apply (s : ℝ) (g : Phase → ℝ) (q : Phase) (i : Fin 3) :
    yGrad s g q i = fderiv ℝ g q (yDir s i) := rfl

private theorem contract_rank_one {m : ℕ} (v : Fin m → Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, (∑ k, Matrix.vecMulVec (v k) (star (v k))) i j * B i j) =
      ∑ k, ∑ i, ∑ j, v k i * v k j * B i j := by
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Contracting a nonpositive Hessian with a positive semidefinite matrix gives
a nonpositive diffusion term. -/
theorem diffuse_nonpos_of_hessian {g : Phase → ℝ} {q : Phase} {A : Mat}
    (hA : A.PosSemidef) (s : ℝ) (h : ∀ v, fderiv ℝ (fderiv ℝ g) q v v ≤ 0) :
    diffuse s A g q ≤ 0 := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  unfold diffuse
  rw [contract_rank_one v (fun i j => fderiv ℝ (fderiv ℝ g) q (yDir s i) (yDir s j))]
  refine Finset.sum_nonpos fun k _ => ?_
  have hk := h (∑ i, v k i • yDir s i)
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum] at hk
  rw [Finset.sum_comm] at hk
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hk

/-- The sign of the diffusion in the parabolic maximum principle. -/
theorem diffuse_nonpos_of_max {g : Phase → ℝ} {q : Phase} {A : Mat} (hA : A.PosSemidef)
    (s : ℝ) (hg : ContDiff ℝ 2 g) (hmax : ∀ p, g p ≤ g q) : diffuse s A g q ≤ 0 :=
  diffuse_nonpos_of_hessian hA s (hessian_nonpos_of_max hg hmax)

/-- The product rule in the Y gradient, component by component. -/
theorem yGrad_mul {g h : Phase → ℝ} {q : Phase} (s : ℝ) (i : Fin 3)
    (hg : DifferentiableAt ℝ g q) (hh : DifferentiableAt ℝ h q) :
    yGrad s (fun p => g p * h p) q i = g q * yGrad s h q i + h q * yGrad s g q i := by
  simp only [yGrad_apply, fderiv_fun_mul hg hh, add_apply,
    smul_apply, smul_eq_mul]

/-- Multiplication rule for the Hessian on phase space. -/
theorem hessian_mul {g h : Phase → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (q v w : Phase) :
    fderiv ℝ (fderiv ℝ (fun p => g p * h p)) q v w =
      g q * fderiv ℝ (fderiv ℝ h) q v w + h q * fderiv ℝ (fderiv ℝ g) q v w +
      fderiv ℝ g q v * fderiv ℝ h q w + fderiv ℝ h q v * fderiv ℝ g q w := by
  have dg := hg.differentiable (by norm_num)
  have dh := hh.differentiable (by norm_num)
  have d2g := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have d2h := (hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heq : fderiv ℝ (fun p => g p * h p) =
      g • fderiv ℝ h + h • fderiv ℝ g :=
    funext (fun p => fderiv_fun_mul (dg p) (dh p))
  rw [heq, fderiv_add ((dg q).smul (d2h q)) ((dh q).smul (d2g q)),
    fderiv_smul (dg q) (d2h q), fderiv_smul (dh q) (d2g q)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- The product rule for the frozen diffusion operator. -/
theorem diffuse_mul {A : Mat} (hA : A.PosSemidef) (s : ℝ) {g h : Phase → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (q : Phase) :
    diffuse s A (fun p => g p * h p) q = g q * diffuse s A h q + h q * diffuse s A g q +
      2 * form A (yGrad s g q) (yGrad s h q) := by
  rw [two_mul]
  conv_rhs => rhs; rhs; rw [form_comm hA.1]
  simp only [diffuse, hessian_mul hg hh, form, yGrad_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- In particular the gradient square has a favourable sign in the equation for Sₖ. -/
theorem diffuse_sq {A : Mat} (hA : A.PosSemidef) (s : ℝ) {g : Phase → ℝ}
    (hg : ContDiff ℝ 2 g) (q : Phase) :
    diffuse s A (fun p => g p ^ 2) q = 2 * g q * diffuse s A g q +
      2 * form A (yGrad s g q) (yGrad s g q) := by
  simp only [sq, diffuse_mul hA s hg hg]
  ring

/-- Linearity of the frozen operator on finite sums. -/
theorem diffuse_sum {ι : Type*} (s : ℝ) (A : Mat) (g : ι → Phase → ℝ) (F : Finset ι)
    (hg : ∀ i ∈ F, ContDiff ℝ 2 (g i)) (q : Phase) :
    diffuse s A (fun p => ∑ i ∈ F, g i p) q = ∑ i ∈ F, diffuse s A (g i) q := by
  have heq : fderiv ℝ (fun p => ∑ i ∈ F, g i p) = fun p => ∑ i ∈ F, fderiv ℝ (g i) p :=
    funext fun p => fderiv_fun_sum (fun i hi => (hg i hi).differentiable (by norm_num) p)
  have h2 (i : ι) (hi : i ∈ F) : DifferentiableAt ℝ (fderiv ℝ (g i)) q :=
    ((hg i hi).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
  unfold diffuse
  rw [heq, fderiv_fun_sum (A := fun i => fderiv ℝ (g i)) h2]
  simp only [sum_apply, Finset.mul_sum]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end Landau.Bernstein
