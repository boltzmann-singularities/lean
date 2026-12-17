module

public import Landau.Linear.Grid
public import Landau.Linear.Lift

/-!
# Symmetric Euler scheme and its differential

For the linear equation of §3.1 (`eq:delay`), one step uses the arithmetic
mean of the six displacements along the signed columns and adds the
source integrated over one step with its time argument frozen.

The chain rule gives the key identity `Controlled.euler_lift`. It turns
the derivative of any iterate into an iterate with the lifted columns
and source, without a remainder or a change of step size.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step using the coefficients at the left endpoint. -/
def update (V : Fin 3 → ℝ → E → E) (F : ℝ → E → ℝ) (t r : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  1 / 6 * (∑ i, (u (x + r • V i t x) + u (x + (-r) • V i t x))) + dt r * F t x

/-- Iteration from the zero initial value in §3.1. -/
def euler (V : Fin 3 → ℝ → E → E) (F : ℝ → E → ℝ) (a r : ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 0
  | n + 1 => update V F (node a r n) r (euler V F a r n)

/-- A piecewise constant approximation defined at every time on the slab. -/
def sample (V : Fin 3 → ℝ → E → E) (F : ℝ → E → ℝ) (a r t : ℝ) : E → ℝ :=
  euler V F a r (tick a r t)

/-- A directional evaluation of the derivative, with the direction treated
as an additional independent coordinate. -/
def slope (u : E → ℝ) (z : E × E) : ℝ := fderiv ℝ u z.1 z.2

variable {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ} {a b r t : ℝ}

private theorem slope_shift {u : E → ℝ} {v : ℝ → E → E}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ (v t)) (z : E × E) (s : ℝ) :
    fderiv ℝ (fun x => u (x + s • v t x)) z.1 z.2 =
      slope u (z + s • liftField v t z) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) z.1).fun_add ((hv _).hasFDerivAt.fun_const_smul s)
  have hd := (hu _).hasFDerivAt.comp z.1 h
  change fderiv ℝ (u ∘ (fun y => id y + s • v t y)) z.1 z.2 = _
  rw [hd.fderiv]
  rfl

/-- Differentiation of a single Euler step gives a step on the tangent space. -/
theorem slope_update {u : E → ℝ} (hu : Differentiable ℝ u)
    (hv : ∀ i, Differentiable ℝ (V i t)) (hf : Differentiable ℝ (F t)) (r : ℝ) :
    slope (update V F t r u) =
      update (fun i => liftField (V i)) (liftSource F) t r (slope u) := by
  let P (s : ℝ) (i : Fin 3) (x : E) := u (x + s • V i t x)
  let Q (i : Fin 3) (x : E) := P r i x + P (-r) i x
  have hp (s : ℝ) (i : Fin 3) : Differentiable ℝ (P s i) :=
    hu.comp (differentiable_id.add ((hv i).const_smul s))
  have hq (i : Fin 3) : Differentiable ℝ (Q i) := (hp r i).add (hp (-r) i)
  funext z
  have hs : DifferentiableAt ℝ (fun x => ∑ i, Q i x) z.1 :=
    DifferentiableAt.fun_sum fun i _ => hq i _
  change fderiv ℝ (fun x => 1 / 6 * (∑ i, Q i x) + dt r * F t x) z.1 z.2 = _
  rw [fderiv_fun_add (hs.const_mul _) ((hf _).const_mul _), fderiv_const_mul hs,
    fderiv_const_mul (hf _), fderiv_fun_sum (A := Q) (fun i _ => hq i _),
    add_apply, smul_apply, sum_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  unfold update
  refine congrArg (fun z' : ℝ => 1 / 6 * z' + dt r * fderiv ℝ (F t) z.1 z.2)
    (Finset.sum_congr rfl fun i _ => ?_)
  unfold Q
  rw [fderiv_fun_add (hp r i _) (hp (-r) i _), add_apply]
  exact congrArg₂ (· + ·) (slope_shift hu (hv i) z r) (slope_shift hu (hv i) z (-r))

/-- A smooth spatial input has a smooth spatial update. -/
theorem update_smooth {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ∀ i, ContDiff ℝ ∞ (V i t)) (hf : ContDiff ℝ ∞ (F t)) (r : ℝ) :
    ContDiff ℝ ∞ (update V F t r u) := by
  have hp (i : Fin 3) (s : ℝ) : ContDiff ℝ ∞ (fun x => u (x + s • V i t x)) :=
    hu.comp (contDiff_id.add ((hv i).const_smul s))
  exact (contDiff_const.mul (ContDiff.sum fun i _ => (hp i r).add (hp i (-r)))).add
    (contDiff_const.mul hf)

namespace Controlled

/-- All spatial derivatives exist for every iterate in the slab. -/
theorem euler_smooth (c : Controlled a b V F) (r : ℝ) (n : ℕ) (hn : node a r n ≤ b) :
    ContDiff ℝ ∞ (euler V F a r n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    have h := (node_mono a r (Nat.le_succ n)).trans hn
    exact update_smooth (ih h) (fun i => (c.fields i).smooth _ (node_mem h))
      (c.source.smooth _ (node_mem h)) r

/-- A directional derivative of the Euler approximation is exactly another
Euler approximation, now in the doubled space. -/
theorem euler_lift (c : Controlled a b V F) (r : ℝ) (n : ℕ) (hn : node a r n ≤ b) :
    slope (euler V F a r n) = euler (fun i => liftField (V i)) (liftSource F) a r n := by
  induction n with
  | zero =>
    funext z
    simp [slope, euler, fderiv_const_apply]
  | succ n ih =>
    have h := (node_mono a r (Nat.le_succ n)).trans hn
    rw [euler, euler, slope_update ((c.euler_smooth _ _ h).differentiable (by simp))
      (fun i => ((c.fields i).smooth _ (node_mem h)).differentiable (by simp))
      ((c.source.smooth _ (node_mem h)).differentiable (by simp)), ih h]

/-- The exact lift identity on the piecewise constant approximations. -/
theorem sample_lift (c : Controlled a b V F) (hr : 0 < r) (ht : t ∈ Icc a b) :
    slope (sample V F a r t) = sample (fun i => liftField (V i)) (liftSource F) a r t :=
  c.euler_lift _ _ (gridTime_mem hr ht).2

/-- The zero increment away from the compact region is preserved at
every step. -/
theorem euler_zero (c : Controlled a b V F) (r : ℝ) (n : ℕ) (hn : node a r n ≤ b)
    (x : E) (hx : c.frame.base x ∉ c.region) : euler V F a r n x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := (node_mono a r (Nat.le_succ n)).trans hn
    obtain ⟨hf, hv⟩ := c.supported _ (node_mem h) _ hx
    simp [euler, update, hv, hf, ih h]

end Controlled
end Landau.Linear
