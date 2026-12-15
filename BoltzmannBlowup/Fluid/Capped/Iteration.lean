module

public import BoltzmannBlowup.Fluid.Capped.Slab
public import BoltzmannBlowup.Fluid.Capped.Exponential

/-!
# Positive Picard iterates for the capped equation

Each iterate solves a damped, forced transport equation. The linear
weighted-supremum growth estimate for the gain of `eq:BE` yields a common
bound for the entire sequence on every finite interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n A B U t : ℝ} {F G : Gas} {d e : Vel → Vel → ℝ}

/-- One application of the damped Duhamel formula. -/
def respond (ε n : ℝ) (d : Vel → Vel → ℝ) (F : Gas) : Gas := fun t x v =>
  Real.exp (-(frequency ε n * t)) * (d (freeX ε (-t) x v) v +
    Mild.transportIntegral ε (forcing ε n F) t x v)

/-- Free flight from the backtracked position recovers the endpoint. -/
theorem back (ε t : ℝ) (x v : Vel) :
    freeX ε t (freeX ε (-t) x v) v = x := by
  rw [Mild.freeX_add, add_neg_cancel, Mild.freeX_zero]

/-- Expression for one step in the coordinates of the initial phase point. -/
theorem respond_line (ε n : ℝ) (d : Vel → Vel → ℝ) (F : Gas) (t : ℝ) (y v : Vel) :
    respond ε n d F t (freeX ε t y v) v = Real.exp (-(frequency ε n * t)) *
      (d y v + ∫ s in Icc 0 t, forcing ε n F s (freeX ε s y v) v) := by
  rw [respond, Mild.freeX_add, neg_add_cancel, Mild.freeX_zero, Mild.transportIntegral_line]

/-- The response preserves continuity on the slab. -/
theorem Slab.respond_joint (h : Slab U B F) (hε : 0 < ε) (hn : 0 < n) (hd : Data d) :
    Mild.Joint (Icc 0 U) (respond ε n d F) := by
  have hc := (h.forcing_source hε hn).integral_joint ε
  have hd' : Continuous (fun p : ℝ × Phase => d (freeX ε (-p.1) p.2.1 p.2.2) p.2.2) :=
    hd.continuous.comp (show Continuous
      (fun p : ℝ × Phase => (freeX ε (-p.1) p.2.1 p.2.2,p.2.2)) by unfold freeX; fun_prop)
  exact ContinuousOn.mul (show ContinuousOn (fun p : ℝ × Phase =>
    Real.exp (-(frequency ε n * p.1))) (Icc 0 U ×ˢ univ) by fun_prop)
    (ContinuousOn.add hd'.continuousOn hc)

/-- The time integral of the positive forcing exists on every flight. -/
theorem Slab.forcing_integrable (h : Slab U B F) (hε : 0 < ε) (hn : 0 < n)
    (ht : t ∈ Icc 0 U) (y v : Vel) :
    IntegrableOn (fun s => forcing ε n F s (freeX ε s y v) v) (Icc 0 t) :=
  ((h.forcing_source hε hn).integrable ε y v).mono_set (Icc_subset_Icc le_rfl ht.2)

/-- Subtraction of responses along a common trajectory. -/
theorem Slab.respond_sub (h : Slab U B F) (k : Slab U B G) (hε : 0 < ε) (hn : 0 < n)
    (ht : t ∈ Icc 0 U) (d e : Vel → Vel → ℝ) (y v : Vel) :
    respond ε n d F t (freeX ε t y v) v - respond ε n e G t (freeX ε t y v) v =
      Real.exp (-(frequency ε n * t)) * (d y v - e y v + ∫ s in Icc 0 t,
        (forcing ε n F - forcing ε n G) s (freeX ε s y v) v) := by
  simp only [respond_line, Pi.sub_apply, integral_sub (h.forcing_integrable hε hn ht y v)
    (k.forcing_integrable hε hn ht y v)]
  ring

/-- The transported initial contribution is a lower bound on the response. -/
theorem Slab.respond_lower (h : Slab U B F) (hε : 0 < ε) (hn : 0 < n)
    (ht : t ∈ Icc 0 U) (d : Vel → Vel → ℝ) (x v : Vel) :
    Real.exp (-(frequency ε n * t)) * d (freeX ε (-t) x v) v ≤ respond ε n d F t x v := by
  unfold respond
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (Real.exp_pos _).le
  refine setIntegral_nonneg measurableSet_Icc (fun s hs => ?_)
  exact mul_nonneg (Real.exp_pos _).le
    ((h.slice s (Icc_subset_Icc le_rfl ht.2 hs) _).jump_nonneg hε hn v)

/-- Data parameters for the global sequence. -/
structure Setup (ε n A : ℝ) (d : Vel → Vel → ℝ) : Prop where
  /-- Positive time and space scaling parameter. -/
  knudsen : 0 < ε
  /-- Positive density cap. -/
  cap : 0 < n
  /-- Admissibility of the initial data. -/
  data : Data d
  /-- Equilibrium bound at the common radius. -/
  background : Slice A M
  /-- Initial slices at the common radius. -/
  initial : ∀ x, Slice A (d x)

/-- Iteration started at the spatially homogeneous equilibrium. -/
def iterate (ε n : ℝ) (d : Vel → Vel → ℝ) : ℕ → Gas
  | 0 => fun _ => Moments.equilibrium
  | j+1 => respond ε n d (iterate ε n d j)

/-- A bound at each time gives a single bound on the full slab. -/
theorem Setup.full (h : Setup ε n A d) (hc : Mild.Joint (Icc 0 U) F)
    (hb : ∀ s ∈ Icc 0 U, ∀ x, Slice (major A (growth ε n) s) (F s x)) :
    Slab U (major A (growth ε n) U) F :=
  ⟨major_pos h.background.pos _ _,hc,fun s hs x =>
    (hb s hs x).enlarge (major_mono h.background.pos.le (growth_pos h.knudsen h.cap).le hs.2)⟩

private theorem respond_upper (h : Setup ε n A d) (hc : Mild.Joint (Icc 0 U) F)
    (hb : ∀ s ∈ Icc 0 U, ∀ x, Slice (major A (growth ε n) s) (F s x))
    (ht : t ∈ Icc 0 U) (x v : Vel) :
    respond ε n d F t x v ≤ major A (growth ε n) t * bracket v ^ (-(12:ℝ)) := by
  have hI := h.full hc hb
  have hν := frequency_pos h.knudsen h.cap
  rw [← back ε t x v, respond_line]
  refine comparison hν.le ht.1 h.background.pos.le (Real.rpow_nonneg (bracket_pos v).le _)
    ((h.initial _).upper v) (hI.forcing_integrable h.knudsen h.cap ht _ v) ?_
  intro s hs
  exact mul_le_mul_of_nonneg_left
    ((hb s (Icc_subset_Icc le_rfl ht.2 hs) _).jump_bound h.knudsen h.cap v) (Real.exp_pos _).le

/-- Each iterate is continuous, nonnegative and bounded by the same
time-dependent polynomial majorant. -/
theorem Setup.bounds (h : Setup ε n A d) (U : ℝ) (j : ℕ) :
    Mild.Joint (Icc 0 U) (iterate ε n d j) ∧
      ∀ t ∈ Icc 0 U, ∀ x, Slice (major A (growth ε n) t) (iterate ε n d j t x) := by
  induction j with
  | zero =>
    refine ⟨(continuous_M.comp continuous_snd.snd).continuousOn, fun t ht _ =>
      h.background.enlarge (le_major h.background.pos.le
        (growth_pos h.knudsen h.cap).le ht.1)⟩
  | succ j ih =>
    have hI := h.full ih.1 ih.2
    have hc := hI.respond_joint h.knudsen h.cap h.data
    refine ⟨hc, fun t ht x => ⟨major_pos h.background.pos _ _,hc.measurable ht x,
      ?_, respond_upper h ih.1 ih.2 ht x⟩⟩
    exact fun v => (mul_nonneg (Real.exp_pos _).le ((h.initial _).nonneg v)).trans
      (hI.respond_lower h.knudsen h.cap ht d x v)

/-- The velocity bound is uniform on finite intervals, independently of the iterate. -/
theorem Setup.slab (h : Setup ε n A d) (U : ℝ) (j : ℕ) :
    Slab U (major A (growth ε n) U) (iterate ε n d j) :=
  h.full (h.bounds U j).1 (h.bounds U j).2

end BoltzmannBlowup.Fluid.Capped
