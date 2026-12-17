module

public import Boltzmann.Existence.Picard
public import Boltzmann.Limit.Kernel
public import Boltzmann.Data.Spacetime

/-!
# Localising the collision map in the weighted space

The unknown in §4 is recovered from a bounded function on the free
characteristics by multiplying by W and undoing the time scaling.
Clipping its values to [0,MW] retains joint continuity. This is used
only for the auxiliary fixed point, before the continuation argument.

Section 4 (`sec:construction`). See `Picard.clip_sub` and `Picard.clip_distance`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Picard
open Set Real

/-- The parameter space of lines in phase space. -/
abbrev Lines := Vel × Vel

/-- The transported envelope is jointly continuous. -/
theorem continuous_weight (p : ℝ) :
    Continuous (fun z : ℝ × Lines => W p z.1 z.2.1 z.2.2) := by
  have h : Continuous bracket := by unfold bracket; fun_prop
  unfold W H Y
  exact ((h.comp continuous_snd.snd).rpow_const (fun _ => Or.inl (bracket_pos _).ne')).mul
    ((h.comp (show Continuous (fun z : ℝ × Lines => z.2.1 + (1 - z.1) • z.2.2) by
      fun_prop)).rpow_const (fun _ => Or.inl (bracket_pos _).ne'))

/-- Undo the time scaling and the change to characteristic coordinates. -/
def recover (p c : ℝ) (u : State Lines) : Gas := fun t x v =>
  exp (c * t) * u (t,x - t • v,v) * W p t x v

/-- Localise pointwise only in the source. -/
def clip (p M : ℝ) (f : Gas) : Gas := fun t x v =>
  min (max (f t x v) 0) (M * W p t x v)

variable {p c M t : ℝ} {f g : Gas} {u v : State Lines}

/-- Exact line values of the physical unknown. -/
theorem recover_line (p c t : ℝ) (u : State Lines) (y w : Vel) :
    recover p c u t (y + t • w) w = exp (c * t) * u (t,y,w) * W p 0 y w := by
  rw [recover, add_sub_cancel_right, W_flight]

/-- Joint continuity of the recovered profile. -/
theorem continuous_recover (p c : ℝ) (u : State Lines) :
    Continuous (fun z : ℝ × Lines => recover p c u z.1 z.2.1 z.2.2) := by
  have hu : Continuous (fun z : ℝ × Lines => u (z.1, z.2.1 - z.1 • z.2.2, z.2.2)) :=
    u.continuous.comp (by fun_prop)
  exact ((by fun_prop : Continuous (fun z : ℝ × Lines => exp (c * z.1))).mul hu).mul
    (continuous_weight p)

/-- Pointwise clipping preserves continuity. -/
theorem continuous_clip (p M : ℝ)
    (hf : Continuous (fun z : ℝ × Lines => f z.1 z.2.1 z.2.2)) :
    Continuous (fun z : ℝ × Lines => clip p M f z.1 z.2.1 z.2.2) :=
  (hf.max continuous_const).min (continuous_const.mul (continuous_weight p))

/-- Clipped densities are nonnegative. -/
theorem clip_nonneg (hM : 0 ≤ M) (p : ℝ) (f : Gas) (t : ℝ) (x v : Vel) :
    0 ≤ clip p M f t x v :=
  le_min (le_max_right _ _) (mul_nonneg hM (W_pos _ _ _ _).le)

/-- The bound used in the bilinear estimates. -/
theorem clip_bound (hM : 0 ≤ M) (p t : ℝ) (f : Gas) :
    SliceBound p t M (clip p M f) := by
  intro x v
  rw [abs_of_nonneg (clip_nonneg hM _ _ _ _ _)]
  exact min_le_right _ _

/-- The source sees a zero density at every point of strict negativity. -/
theorem clip_eq_zero (hM : 0 ≤ M) (p : ℝ) {x v : Vel} (h : f t x v ≤ 0) :
    clip p M f t x v = 0 := by
  rw [clip, max_eq_right h, min_eq_left (mul_nonneg hM (W_pos _ _ _ _).le)]

/-- The source agrees with the original one throughout any controlled slice. -/
theorem clip_eq (h : SliceBound p t M f) (hn : ∀ x v, 0 ≤ f t x v) :
    clip p M f t = f t := by
  funext x v
  rw [clip, max_eq_left (hn x v), min_eq_left ((le_abs_self _).trans (h x v))]

/-- The projection onto a real interval is nonexpansive. -/
theorem clip_sub (p M t : ℝ) (f g : Gas) (x v : Vel) :
    |clip p M f t x v - clip p M g t x v| ≤ |f t x v - g t x v| := by
  unfold clip
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (abs_max_sub_max_le_abs _ _ _) (by rw [sub_self, abs_zero]; exact abs_nonneg _))

/-- Uniform Lipschitz estimate at a fixed time, including the exponential scale. -/
theorem clip_distance (p M c t : ℝ) (u v : State Lines) :
    SliceBound p t (exp (c * t) * dist u v)
      (clip p M (recover p c u) - clip p M (recover p c v)) := by
  intro x w
  refine (clip_sub p M t (recover p c u) (recover p c v) x w).trans ?_
  have hd : |u (t,x - t • w,w) - v (t,x - t • w,w)| ≤ dist u v := by
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  rw [recover, recover, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (exp_pos _),
    abs_of_pos (W_pos _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (exp_pos _).le) (W_pos _ _ _ _).le

end Boltzmann.Picard
