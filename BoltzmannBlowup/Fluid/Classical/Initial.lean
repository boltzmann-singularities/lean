module

public import BoltzmannBlowup.Fluid.Classical.Jet

/-!
# Initial estimates in the commuting frame

The data estimate in §5 (`eq:data`) bounds derivatives under simultaneous
linear perturbations. Precomposition with a smooth similarity family of
bounded derivatives gives the required initial bounds for moving frames.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

namespace Motion

/-- The identity corresponds to the zero perturbation. -/
theorem coordinates_zero (a : Motion) : a.coordinates 0 = 0 := by
  simp [coordinates, a.A_zero, a.b_zero]

/-- The similarity coordinates are smooth. -/
theorem smooth_coordinates (a : Motion) : ContDiff ℝ ∞ a.coordinates :=
  (a.smoothA.sub contDiff_const).prodMk a.smoothb

/-- Restricting the order of the coefficient bounds. -/
theorem Tame.mono {a : Motion} {m i : ℕ} {M : ℝ} (h : a.Tame m M) (hi : i ≤ m) :
    a.Tame i M :=
  ⟨fun j hj hji => h.parameters j hj (hji.trans hi),fun j hj => h.jacobian j (hj.trans hi)⟩

/-- At the initial time the pullback is exactly the transformed data
multiplied by the Jacobian. -/
theorem initial (a : Motion) (ε T : ℝ) (g : Gas) (x v : Vel) :
    (moving a ε T 0 x).pull (Function.uncurry (g 0)) v = fun p =>
      a.r p ^ 3 * Pulse.transform ε T g x v (a.coordinates p) := by
  funext p
  simp only [View.pull, moving, Function.uncurry, View.point, Motion.vel, Pulse.transform,
    coordinates, sub_zero, sub_apply, ContinuousLinearMap.id_apply,
    add_sub_cancel]

end Motion

/-- Smoothness of the initial simultaneous transformation. -/
theorem transform_smooth {g : Gas} (hg : ContDiff ℝ ∞ (Function.uncurry (g 0)))
    (ε T : ℝ) (x v : Vel) : ContDiff ℝ ∞ (Pulse.transform ε T g x v) :=
  hg.comp (show ContDiff ℝ ∞ (fun p : Pulse.Param =>
    (x + p.1 x - (T / ε) • p.2,v + p.1 v + p.2)) by fun_prop)

variable {ε T M : ℝ} {F : Gas} {g : ℕ → Gas}

/-- Restricting a family of simultaneous matrix estimates to similarities
with bounded derivatives loses only a factor depending on the order and
the motion bound. -/
theorem motion_bound_of_joint {W : Vel → Vel → ℝ} (hW : ∀ x v, 0 ≤ W x v)
    (hs : ∀ j, ContDiff ℝ ∞ (Function.uncurry (g j 0)))
    (hj : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x v,
      ‖iteratedFDeriv ℝ i (Pulse.transform ε T (g j) x v) 0‖ ≤ C * W x v)
    (m : ℕ) (hM : 1 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j (a : Motion), a.Tame m M → ∀ x v,
      ‖iteratedFDeriv ℝ m (Pulse.transform ε T (g j) x v ∘ a.coordinates) 0‖ ≤
        D * W x v := by
  obtain ⟨B,hB,hb⟩ := common_bound (m := m) (fun i _ => hj i)
  have hM' := zero_le_one.trans hM
  have hB' := zero_le_one.trans hB
  refine ⟨m.factorial * B * M ^ m, by positivity, fun j a ha x v => ?_⟩
  have ht := transform_smooth (hs j) ε T x v
  have hlow (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (Pulse.transform ε T (g j) x v) (a.coordinates 0)‖ ≤
        B * W x v := by
    obtain ⟨A,hA,_,h'⟩ := hb i hi
    rw [a.coordinates_zero]
    exact (h' j x v).trans (mul_le_mul_of_nonneg_right hA (hW x v))
  exact (chain_bound ht a.smooth_coordinates m 0 hM hlow ha.parameters).trans_eq (by ring)

/-- The full simultaneous matrix bounds suffice for the moving-frame
preparation. -/
theorem Data.of_joint
    (hr : ∀ n, Rapid (Function.uncurry (g n 0)))
    (hp : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ x v,
      |g n 0 x v - F 0 x v| ≤ η * envelope ε T 0 x v)
    (ho : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n x v,
      ‖jet m (g n) 0 (x,v)‖ ≤ C * bracket x ^ m * weight ε T 0 x v)
    (hj : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n x v,
      ‖iteratedFDeriv ℝ m (Pulse.transform ε T (g n) x v) 0‖ ≤ C * weight ε T 0 x v) :
    Data ε T F g :=
  ⟨hr, hp, ho, fun m _ hM => motion_bound_of_joint
    (fun x v => (weight_pos ε T 0 x v).le) (fun n => (hr n).smooth) hj m hM⟩

/-- Simultaneous control of the initial pullbacks for every motion in
the class with derivative bound `M`. -/
theorem Data.moving (h : Data ε T F g) (m : ℕ) (hM : 1 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j (a : Motion), a.Tame m M → ∀ x v,
      ‖iteratedFDeriv ℝ m ((Classical.moving a ε T 0 x).pull
        (Function.uncurry (g j 0)) v) 0‖ ≤ D * weight ε T 0 x v := by
  obtain ⟨B,hB,hb⟩ := common_bound (m := m) (fun i _ => h.joint i hM)
  have hM' := zero_le_one.trans hM
  have hB' := zero_le_one.trans hB
  refine ⟨2 ^ m * (M * B), by positivity, fun j a ha x v => ?_⟩
  have hw := weight_pos ε T 0 x v
  have ht := transform_smooth (h.rapid j).smooth ε T x v
  have hcomp (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (Pulse.transform ε T (g j) x v ∘ a.coordinates) 0‖ ≤
        B * weight ε T 0 x v := by
    obtain ⟨A,hA,_,h'⟩ := hb i hi
    exact (h' j a (ha.mono hi) x v).trans (mul_le_mul_of_nonneg_right hA hw.le)
  rw [a.initial]
  exact (product_bound' (a.smoothr.pow 3) (ht.comp a.smooth_coordinates) m 0 ha.jacobian
    hcomp).trans_eq (by ring)

end BoltzmannBlowup.Fluid.Classical
