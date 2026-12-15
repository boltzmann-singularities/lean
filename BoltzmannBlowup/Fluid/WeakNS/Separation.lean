module

public import BoltzmannBlowup.Fluid.WeakNS.TimeTests

/-!
# Separated tests in the distributional equations

Tensor products of one temporal test and a spatial test are admissible
spacetime tests. For `eq:NS` this gives the distributional derivative
of the velocity pairing against each static solenoidal test.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.WeakNS

open Pressure

variable {S ν : ℝ} {u : Field} {φ : ℝ → ℝ} {g : Vel → ℝ} {W : Vector}

/-- A time factor multiplying a spatial test. -/
def tensor (φ : ℝ → ℝ) (g : Vel → ℝ) : Scalar := fun t => φ t • g

/-- The joint support of a separated test lies inside the product
of the individual supports. -/
theorem TimeTest.tensor_interior (h : TimeTest S φ) (hg : Test g) :
    Interior S (tensor φ g) := by
  have hK := h.compact.isCompact.prod hg.compact.isCompact
  have hs : Function.support (Function.uncurry (tensor φ g)) ⊆ tsupport φ ×ˢ tsupport g := by
    rintro ⟨t,x⟩ ht
    change φ t * g x ≠ 0 at ht
    exact ⟨subset_closure (left_ne_zero_of_mul ht),subset_closure (right_ne_zero_of_mul ht)⟩
  exact ⟨(h.smooth.comp contDiff_fst).mul (hg.smooth.comp contDiff_snd),
    HasCompactSupport.of_support_subset_isCompact hK hs,
    (closure_minimal hs hK.isClosed).trans (prod_mono h.inside (subset_univ _))⟩

/-- Ordinary time differentiation acts only on the temporal factor. -/
theorem TimeTest.dt_tensor (h : TimeTest S φ) (g : Vel → ℝ) (t : ℝ) :
    dt (tensor φ g) t = deriv φ t • g := by
  funext x
  exact ((h.smooth.differentiable (by simp) t).hasDerivAt.mul_const (g x)).deriv

private theorem pair_scale (v f : Vel → ℝ) (c : ℝ) : pair v (c • f) = c * pair v f := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_left_comm (v _) c,integral_const_mul]

/-- A scalar test factor can be pulled outside a spatial pairing. -/
theorem pairing_scale (v W : Vector) (c : ℝ) : pairing v (c • W) = c * pairing v W := by
  simp only [pairing,Pi.smul_apply,pair_scale,Finset.mul_sum]

/-- Multiplying a solenoidal field by a constant preserves incompressibility. -/
theorem Solenoidal.scale (hd : Solenoidal W) (hw : ∀ i, Test (W i)) (c : ℝ) :
    Solenoidal (c • W) := by
  unfold Solenoidal at *
  change ∑ i, D i (c • W i) = 0
  simp only [D_scale (hw _).smooth,← Finset.smul_sum,hd,smul_zero]

private theorem lap_scale (hg : Test g) (c : ℝ) : lap (c • g) = c • lap g := by
  simp only [lap,D_scale hg.smooth,D_scale (hg.coord _).smooth,Finset.smul_sum]

/-- Scaling the test scales the convection and diffusion pairing. -/
theorem action_scale (hw : ∀ i, Test (W i)) (ν : ℝ) (v : Vector) (c : ℝ) :
    action ν v (c • W) = c * action ν v W := by
  unfold action
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ν * pair (v i) (lap (c • W i)) +
    (∑ j, pair (v i * v j) (D j (c • W i))) = _
  simp only [lap_scale (hw i),D_scale (hw i).smooth,pair_scale,mul_add,Finset.mul_sum,
    mul_left_comm ν c]

/-- The distributional divergence equation with a separated test. -/
theorem Laws.div_test (h : Laws ν S u) (hg : Test g) (hφ : TimeTest S φ) :
    (∫ t in Icc 0 S, φ t * pairing (value u t) (fun i => D i g)) = 0 := by
  have he (t) : (fun i => D i (tensor φ g t)) = φ t • (fun i => D i g) :=
    funext fun i => D_scale hg.smooth i _
  simpa only [he,pairing_scale] using h.divergence _ (hφ.tensor_interior hg)

/-- The distributional momentum equation with a separated solenoidal test. -/
theorem Laws.momentum_test (h : Laws ν S u) (hw : ∀ i, Test (W i)) (hd : Solenoidal W)
    (hφ : TimeTest S φ) :
    (∫ t in Icc 0 S, deriv φ t * pairing (value u t) W +
      φ t * action ν (value u t) W) = 0 := by
  have he := h.momentum (fun i => tensor φ (W i))
    (fun i => hφ.tensor_interior (hw i)) (fun t => hd.scale hw (φ t))
  have ht (t) : (fun i => dt (tensor φ (W i)) t) = deriv φ t • W :=
    funext fun i => hφ.dt_tensor (W i) t
  have hs (t) : (fun i => tensor φ (W i) t) = φ t • W := rfl
  simpa only [ht,hs,pairing_scale,action_scale hw] using he

end BoltzmannBlowup.Fluid.WeakNS
