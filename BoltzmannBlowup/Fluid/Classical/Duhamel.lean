module

public import BoltzmannBlowup.Fluid.Classical.Transport

/-!
# Two derivative estimates for the Duhamel integral

Section 5, `eq:control`. The ordinary bound costs a fixed constant per
derivative. For the moving fields the pullback commutes exactly, so the
estimate reduces to one in a frame fixed in free coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {S t : ℝ} {F : Gas}

/-- Addition under the pullback. -/
theorem View.pull_add (a : View) (f g : Phase → ℝ) (v : Vel) :
    a.pull (f + g) v = a.pull f v + a.pull g v := by
  funext p
  simp only [pull, Pi.add_apply, mul_add]

/-- Scalar multiplication under the pullback. -/
theorem View.pull_smul (a : View) (c : ℝ) (f : Phase → ℝ) (v : Vel) :
    a.pull (c • f) v = c • a.pull f v := by
  funext p
  simp only [pull, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Initial pullback of free transport. -/
theorem moving_free (a : Motion) (ε T t : ℝ) (x v : Vel) (g : Gas) :
    (moving a ε T t x).pull (Function.uncurry (free ε g t)) v =
      (moving a ε T 0 (freeX ε (-t) x v)).pull (Function.uncurry (g 0)) v := by
  have hh := moving_advance a ε T t 0 x v (Function.uncurry (g 0))
  rw [zero_sub] at hh
  exact hh

/-- Incoming free coordinates remove the outer shear in the moving frame. -/
theorem moving_integral (a : Motion) (ε T t : ℝ) (x v : Vel) (F : Gas) :
    (moving a ε T t x).pull (Function.uncurry (Mild.transportIntegral ε F t)) v =
      (moving a ε T 0 (freeX ε (-t) x v)).pull
        (Function.uncurry (primitive (shift ε id F) t)) v := by
  rw [transport_eq]
  have hh := moving_advance a ε T t 0 x v (Function.uncurry (primitive (shift ε id F) t))
  rw [zero_sub] at hh
  exact hh

/-- Pullback after the inner shear. -/
theorem moving_source (a : Motion) (ε T t s : ℝ) (x v : Vel) (F : Gas) :
    (moving a ε T 0 (freeX ε (-t) x v)).pull (Function.uncurry (shift ε id F s)) v =
      (moving a ε T s (freeX ε (s-t) x v)).pull (Function.uncurry (F s)) v := by
  have hh := moving_advance a ε T 0 s (freeX ε (-t) x v) v (Function.uncurry (F s))
  rw [sub_zero, Mild.freeX_add, ← sub_eq_add_neg] at hh
  exact hh

/-- Estimate of the transported integral in the moving frame. -/
theorem moving_bound (h : Slab S F) (ht : t ∈ Icc 0 S) (a : Motion)
    (ε T : ℝ) (x v : Vel) (m : ℕ) {b : ℝ → ℝ} (hb : IntegrableOn b (Icc 0 t))
    (he : ∀ s ∈ Icc 0 t, ‖iteratedFDeriv ℝ m
      ((moving a ε T s (freeX ε (s-t) x v)).pull (Function.uncurry (F s)) v) 0‖ ≤ b s) :
    ‖iteratedFDeriv ℝ m
      ((moving a ε T t x).pull (Function.uncurry (Mild.transportIntegral ε F t)) v) 0‖ ≤
        ∫ s in Icc 0 t, b s := by
  rw [moving_integral]
  have hh := h.shifted ε continuous_id (fun u hu => by
    rw [id_eq,abs_of_nonneg hu.1]
    exact hu.2)
  apply hh.time_bound ht _ _ m hb
  intro s hs
  rw [moving_source]
  exact he s hs

/-- Estimate of the transported integral for ordinary derivatives. -/
theorem ordinary_bound (h : Slab S F) (ht : t ∈ Icc 0 S)
    (ε : ℝ) (x v : Vel) (m : ℕ) {b : ℝ → ℝ} (hb : IntegrableOn b (Icc 0 t))
    (he : ∀ s ∈ Icc 0 t, ‖jet m F s (freeX ε (s-t) x v,v)‖ ≤ b s) :
    ‖jet m (Mild.transportIntegral ε F) t (x,v)‖ ≤
      cost ε S ^ m * (cost ε S ^ m * ∫ s in Icc 0 t, b s) := by
  have hh := h.shifted ε continuous_id (fun u hu => by
    rw [id_eq,abs_of_nonneg hu.1]
    exact hu.2)
  rw [transport_eq]
  have hc : 0 ≤ cost ε S ^ m := pow_nonneg (zero_le_one.trans (cost_one _ _)) _
  refine (shear_jet (hh.time_primitive.smooth t ht) ε
    (show |-t| ≤ S by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2) m (x,v)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hc
  rw [← integral_const_mul]
  refine hh.time_jet_bound ht _ m (hb.const_mul _) ?_
  intro s hs
  have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
  refine (shear_jet (h.smooth s hs') ε
    (show |s| ≤ S by rw [abs_of_nonneg hs.1]; exact hs'.2) m (shear ε (-t) (x,v))).trans ?_
  rw [shear_apply, shear_apply, Mild.freeX_add, ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (he s hs) hc

end BoltzmannBlowup.Fluid.Classical
