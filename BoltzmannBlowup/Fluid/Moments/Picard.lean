module

public import BoltzmannBlowup.Fluid.Moments.Transport

/-!
# Picard approximations for the perturbation

To justify the Gronwall estimate preceding `eq:integrated`, iterate the
signed equation for the perturbation and project each iterate onto
the interval with endpoints ±|F−G|. Projection cannot increase its
absolute value or its distance from the actual perturbation. This
keeps all the approximations in one weighted ball without assuming
an initial global bound on the unknown moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U A B C : ℝ} {F G P : Gas}

/-- Projection onto the symmetric interval of radius `|l|`. -/
def clip (l z : ℝ) := max (-|l|) (min |l| z)

/-- The projection respects the cap. -/
theorem clip_bound (l z : ℝ) : |clip l z| ≤ |l| := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg _)) (min_le_left _ _)⟩

/-- The projection does not increase the absolute value. -/
theorem clip_le (l z : ℝ) : |clip l z| ≤ |z| := by
  rw [abs_le]
  exact ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _))
    (neg_abs_le _)), max_le ((neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _))
    ((min_le_right _ _).trans (le_abs_self _))⟩

/-- The projection does not increase the distance from the perturbation. -/
theorem clip_distance (l z : ℝ) : |clip l z - l| ≤ |z - l| := by
  unfold clip
  rcases le_total z (-|l|) with h | h
  · rw [min_eq_right (h.trans (neg_le_self (abs_nonneg _))), max_eq_left h,
      abs_of_nonpos (sub_nonpos.mpr (neg_abs_le l)),
      abs_of_nonpos (sub_nonpos.mpr (h.trans (neg_abs_le l)))]
    linarith
  rcases le_total z |l| with hz | hz
  · rw [min_eq_right hz, max_eq_right h]
  · rw [min_eq_left hz, max_eq_right (neg_le_self (abs_nonneg _)),
      abs_of_nonneg (sub_nonneg.mpr (le_abs_self l)),
      abs_of_nonneg (sub_nonneg.mpr ((le_abs_self l).trans hz))]
    linarith

/-- The initial perturbation transported by the free flow. -/
def datum (ε : ℝ) (F G : Gas) : Gas := fun t x v => (F - G) 0 (freeX ε (-t) x v) v

/-- The difference of signed collision sources in a Picard step. -/
def forcing (ε : ℝ) (G P : Gas) : Gas := Mild.signed ε (G + P) - Mild.signed ε G

/-- One step of the projected iteration. -/
def step (ε : ℝ) (F G P : Gas) : Gas := fun t x v =>
  clip ((F - G) t x v) (datum ε F G t x v +
    Mild.transportIntegral ε (forcing ε G P) t x v)

/-- Start with zero perturbation. -/
def iterate (ε : ℝ) (F G : Gas) : ℕ → Gas
  | 0 => 0
  | n + 1 => step ε F G (iterate ε F G n)

/-- Data for the global comparison at a fixed Knudsen number. -/
structure Comparison (ε T U A B C : ℝ) (F G : Gas) : Prop where
  /-- Positive Knudsen number. -/
  knudsen : 0 < ε
  /-- Nonnegative focus time. -/
  focus : 0 ≤ T
  /-- Nonnegative endpoint. -/
  endpoint : 0 ≤ U
  /-- Nonnegative weighted bound. -/
  radius : 0 ≤ A
  /-- Nonnegative background moment. -/
  moment : 0 ≤ B
  /-- Uniform kernel estimates. -/
  kernel : Mild.KernelBounds ε T U C
  /-- The perturbed solution. -/
  full : Mild.Solution ε T U A F
  /-- The background solution. -/
  background : Mild.Solution ε T U A G
  /-- Uniform local second moment of the background. -/
  local_moment : ∀ t ∈ Icc 0 U, ∀ x, VBound 2 (G t x) B

namespace Comparison

/-- The perturbation is in the double ball. -/
theorem weighted (h : Comparison ε T U A B C F G) :
    Mild.Weighted ε T U (2*A) (F - G) :=
  (h.full.weighted.sub h.background.weighted).enlarge (by linarith)

/-- A perturbation in the double ball gives a total gas in the triple ball. -/
theorem total (h : Comparison ε T U A B C F G)
    (hP : Mild.Weighted ε T U (2*A) P) :
    Mild.Weighted ε T U (3*A) (G + P) :=
  (h.background.weighted.add hP).enlarge (by linarith)

/-- The source used at a step admits a common integrable time majorant. -/
theorem source (h : Comparison ε T U A B C F G)
    (hP : Mild.Weighted ε T U (2*A) P) : Mild.Source T U (forcing ε G P) :=
  (h.kernel.signed_source h.knudsen (mul_nonneg (by norm_num) h.radius) (h.total hP)).sub
    (h.kernel.signed_source h.knudsen h.radius h.background.weighted)

/-- The free perturbation is jointly continuous. -/
theorem datum_joint (h : Comparison ε T U A B C F G) :
    Mild.Joint (Icc 0 U) (datum ε F G) := by
  have h₀ := h.weighted.joint.phase (show (0 : ℝ) ∈ Icc 0 U from ⟨le_rfl,h.endpoint⟩)
  exact (h₀.comp (show Continuous (fun p : ℝ × Phase =>
    (freeX ε (-p.1) p.2.1 p.2.2,p.2.2)) by unfold freeX; fun_prop)).continuousOn

/-- Each projected iterate is continuous with uniform weighted control. -/
theorem iterated (h : Comparison ε T U A B C F G) (n : ℕ) :
    Mild.Weighted ε T U (2*A) (iterate ε F G n) := by
  induction n with
  | zero =>
    refine ⟨continuousOn_const, fun t _ x v => ?_⟩
    have ha := h.radius
    have hw := Gain.envelope_pos ε T t x v
    simp only [iterate, Pi.zero_apply, abs_zero]
    positivity
  | succ n ih =>
    have h₁ := h.weighted.joint
    have h₂ := h.datum_joint.add ((h.source ih).integral_joint ε)
    unfold Mild.Joint at h₁ h₂
    refine ⟨(h₁.abs.neg).sup (h₁.abs.inf h₂), fun t ht x v => ?_⟩
    exact (clip_bound _ _).trans (h.weighted.bound t ht x v)

/-- Replace the perturbation input by the true one to recover its
characteristic equation. -/
theorem fixed (h : Comparison ε T U A B C F G) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    (F - G) t x v = datum ε F G t x v +
      Mild.transportIntegral ε (forcing ε G (F - G)) t x v := by
  rw [forcing, add_sub_cancel]
  exact solution_sub h.kernel h.knudsen h.radius h.radius h.full h.background ht x v

/-- Comparing a projected step to the fixed point reduces to integrating
the difference of the two nonlinear sources. -/
theorem step_le (h : Comparison ε T U A B C F G)
    (hP : Mild.Weighted ε T U (2*A) P) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    |step ε F G P t x v - (F - G) t x v| ≤
      |Mild.transportIntegral ε (Mild.signed ε (G + P) - Mild.signed ε F) t x v| := by
  refine (clip_distance _ _).trans_eq ?_
  rw [h.fixed ht, add_sub_add_left_eq_sub]
  have he : forcing ε G P - forcing ε G (F - G) =
      Mild.signed ε (G + P) - Mild.signed ε F := by
    rw [forcing, forcing, add_sub_cancel, sub_sub_sub_cancel_right]
  rw [← he, transport_sub (h.source hP) (h.source h.weighted) ht]
  rfl

end Comparison

end BoltzmannBlowup.Fluid.Moments
