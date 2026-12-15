module

public import BoltzmannBlowup.Fluid.Classical.Primitive

/-!
# Free shears and commuting transformations

In §5 (`eq:control`) ordinary derivatives of a transported function are
estimated using the norm of a fixed linear shear. The moving frames
instead intertwine the free shear exactly, so no loss of powers occurs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- A free shear acting on all phase coordinates. -/
def shear (ε s : ℝ) : Phase →L[ℝ] Phase :=
  let X := ContinuousLinearMap.fst ℝ Vel Vel
  let V := ContinuousLinearMap.snd ℝ Vel Vel
  (X + (s / ε) • V).prod V

/-- Evaluation of the shear. -/
theorem shear_apply (ε s : ℝ) (p : Phase) :
    shear ε s p = (freeX ε s p.1 p.2,p.2) := rfl

/-- Common upper bound on the norm of all the shears used on a time interval. -/
def cost (ε S : ℝ) := 1 + |S / ε|

/-- The shear bound is at least one. -/
theorem cost_one (ε S : ℝ) : 1 ≤ cost ε S := le_add_of_nonneg_right (abs_nonneg _)

/-- Uniform norm bound for positive and negative shears. -/
theorem norm_shear {s S : ℝ} (ε : ℝ) (hs : |s| ≤ S) : ‖shear ε s‖ ≤ cost ε S := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (cost_one _ _)) fun z => ?_
  rw [shear_apply, Prod.norm_def]
  refine max_le ?_ ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg z) (cost_one _ _)))
  unfold freeX cost
  rw [add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add (norm_fst_le z) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_div]
  exact mul_le_mul (div_le_div_of_nonneg_right (hs.trans (le_abs_self _)) (abs_nonneg _))
    (norm_snd_le z) (norm_nonneg _) (by positivity)

/-- A (possibly time-dependent) free shear of a gas. -/
def shift (ε : ℝ) (r : ℝ → ℝ) (F : Gas) : Gas := fun t x v =>
  F t (freeX ε (r t) x v) v

/-- Free evolution of the initial slice. -/
def free (ε : ℝ) (g : Gas) : Gas := shift ε Neg.neg (fun _ => g 0)

variable {S t s : ℝ} {F : Gas}

/-- Ordinary derivatives of the precomposition by one free shear. -/
theorem shear_jet {f : Phase → ℝ} (h : ContDiff ℝ ∞ f) (ε : ℝ) (hs : |s| ≤ S)
    (m : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ m (f ∘ shear ε s) z‖ ≤
      cost ε S ^ m * ‖iteratedFDeriv ℝ m f (shear ε s z)‖ := by
  rw [(shear ε s).iteratedFDeriv_comp_right h z (by simp), mul_comm]
  refine ((iteratedFDeriv ℝ m f (shear ε s z)).norm_compContinuousLinearMap_le
    (fun _ : Fin m => shear ε s)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_shear ε hs) _) (norm_nonneg _)

/-- Free shears preserve rapid families. -/
theorem Slab.shifted (h : Slab S F) (ε : ℝ) {r : ℝ → ℝ} (hr : Continuous r)
    (hb : ∀ u ∈ Icc 0 S, |r u| ≤ S) : Slab S (shift ε r F) := by
  refine ⟨fun u hu => (h.smooth u hu).comp (shear ε (r u)).contDiff, fun m k => ?_, ?_⟩
  · obtain ⟨C,hC,hc⟩ := h.bound m k
    refine ⟨cost ε S ^ m * C,by unfold cost; positivity,fun u hu z => ?_⟩
    refine (mul_le_mul_of_nonneg_left
      (shear_jet (h.smooth u hu) ε (hb u hu) m z)
      (pow_nonneg (bracket_pos z.2).le k)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc u hu (shear ε (r u) z)) (by unfold cost; positivity)
  · exact h.continuous.comp
      (f := fun z : ℝ × Phase => (z.1, shear ε (r z.1) z.2))
      (by simp only [shear_apply, freeX]; fun_prop)
      (fun _ hz => ⟨hz.1,mem_univ _⟩)

/-- Free initial transport preserves rapid decay. -/
theorem Rapid.free (ε S : ℝ) {g : Gas} (h : Rapid (Function.uncurry (g 0))) :
    Slab S (Classical.free ε g) :=
  (Slab.stationary S h).shifted ε continuous_neg (fun _ hu => by
    rw [abs_neg, abs_of_nonneg hu.1]
    exact hu.2)

/-- Decompose a Duhamel term into two shears and a primitive. -/
theorem transport_eq (ε : ℝ) (F : Gas) :
    Mild.transportIntegral ε F = shift ε Neg.neg (primitive (shift ε id F)) := by
  funext t x v
  simp only [Mild.transportIntegral, shift, primitive, id_eq, Mild.freeX_add, sub_eq_add_neg]

/-- The Duhamel integral preserves rapid families. -/
theorem Slab.transport (h : Slab S F) (ε : ℝ) : Slab S (Mild.transportIntegral ε F) := by
  rw [transport_eq]
  have hh := h.shifted ε continuous_id (fun u hu => by
    rw [id_eq,abs_of_nonneg hu.1]
    exact hu.2)
  exact hh.time_primitive.shifted ε continuous_neg (fun u hu => by
    rw [abs_neg,abs_of_nonneg hu.1]
    exact hu.2)

/-- Commutation with a general shift along the flight. -/
theorem moving_advance (a : Motion) (ε T t s : ℝ) (x v : Vel) (f : Phase → ℝ) :
    (moving a ε T t x).pull (f ∘ shear ε (s-t)) v =
      (moving a ε T s (freeX ε (s-t) x v)).pull f v := by
  funext p
  simp only [View.pull, View.point, Function.comp_apply, shear_apply, moving, Motion.vel, freeX,
    map_add, map_smul]
  congr 3
  rw [smul_add, sub_div, sub_div, sub_div]
  module

end BoltzmannBlowup.Fluid.Classical
