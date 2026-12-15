module

public import BoltzmannBlowup.Fluid.Moments.Fubini

/-!
# Measurability of the kinetic source

In the time integrals of §5 (`eq:integrated`), the exceptional
slice at the focus is irrelevant. For measurability we work with
representatives extended by clamping time to the closed interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {α : Type*} [MeasurableSpace α] {f g : α → Vel → ℝ} {w : α → Vel}

/-- Parameter-dependent collision integrands are measurable. -/
theorem measurable_gain_term (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hw : Measurable w) :
    Measurable (fun p : α × CollisionSpace => QplusTerm (f p.1) (g p.1) (w p.1) p.2) := by
  let a (p : α × CollisionSpace) := (p.1, postV (w p.1) p.2.1 p.2.2.val)
  let b (p : α × CollisionSpace) := (p.1, postW (w p.1) p.2.1 p.2.2.val)
  have ha : Measurable a := by unfold a postV; fun_prop
  have hb : Measurable b := by unfold b postW; fun_prop
  exact (hf.comp ha).mul (hg.comp hb)

/-- Joint measurability of the symmetric collision operator. -/
theorem measurable_Q (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (hw : Measurable w) :
    Measurable (fun a => Q (f a) (g a) (w a)) := by
  have h₁ : Measurable (fun a => Qplus (f a) (g a) (w a)) :=
    (measurable_gain_term hf hg hw).stronglyMeasurable.integral_prod_right'.measurable
  have h₂ : Measurable (fun a => mass (f a)) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have h₃ : Measurable (fun a => mass (g a)) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  have h₄ : Measurable (fun a => f a (w a)) := hf.comp (measurable_id.prodMk hw)
  have h₅ : Measurable (fun a => g a (w a)) := hg.comp (measurable_id.prodMk hw)
  exact h₁.sub (((h₄.mul h₃).add (h₅.mul h₂)).div_const _)

/-- Phase-space collision operator. -/
def collision (F G : Vel → Vel → ℝ) (x : Vel) := Q (F x) (G x)

/-- Phase-space measurability of collisions. -/
theorem measurable_collision {F G : Vel → Vel → ℝ} (hF : Measurable (Function.uncurry F))
    (hG : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (collision F G)) := by
  have h : Measurable (fun p : Phase × Vel => (p.1.1,p.2)) := by fun_prop
  exact measurable_Q (f := fun z : Phase => F z.1) (g := fun z : Phase => G z.1)
    (hF.comp h) (hG.comp h) measurable_snd

/-- Measurability of the full spacetime representative. -/
def Joint (F : Gas) : Prop := Measurable (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2)

namespace Joint

variable {F G : Gas}

/-- A measurable slice at each time. -/
theorem slice (h : Joint F) (t : ℝ) : Measurable (Function.uncurry (F t)) :=
  Measurable.comp h (show Measurable (fun z : Phase => (t,z)) by fun_prop)

/-- Sum of two measurable representatives. -/
theorem add (hF : Joint F) (hG : Joint G) : Joint (F + G) := Measurable.add hF hG

/-- Difference of two measurable representatives. -/
theorem sub (hF : Joint F) (hG : Joint G) : Joint (F - G) := Measurable.sub hF hG

/-- Scalar multiple of a measurable representative. -/
theorem scale (hF : Joint F) (c : ℝ) : Joint (fun t x v => c * F t x v) :=
  Measurable.const_mul hF _

/-- Evaluation at measurable spacetime coordinates. -/
theorem eval (h : Joint F) {t : α → ℝ} {x v : α → Vel}
    (ht : Measurable t) (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun a => F (t a) (x a) (v a)) :=
  Measurable.comp h (ht.prodMk (hx.prodMk hv))

/-- The collision integral is measurable in spacetime. -/
theorem collide (hF : Joint F) (hG : Joint G) : Joint (fun t => collision (F t) (G t)) := by
  have h : Measurable (fun p : (ℝ × Phase) × Vel => (p.1.1, p.1.2.1, p.2)) := by fun_prop
  exact measurable_Q (f := fun p : ℝ × Phase => F p.1 p.2.1)
    (g := fun p : ℝ × Phase => G p.1 p.2.1)
    (Measurable.comp hF h) (Measurable.comp hG h) measurable_snd.snd

/-- Spatial translations preserve measurability. -/
theorem translate (hF : Joint F) (a : Vel) : Joint (fun t x v => F t (x + a) v) :=
  hF.eval measurable_fst (measurable_snd.fst.add_const a) measurable_snd.snd

/-- The norm of a phase slice is measurable as a function of time. -/
theorem norm (hF : Joint F) (j : ℝ) : Measurable (fun t => phaseNorm j (F t)) := by
  have h : Measurable (fun p : ℝ × Phase => bracket p.2.2 ^ j) := by
    unfold bracket
    fun_prop
  exact (h.mul (Measurable.norm hF)).stronglyMeasurable.integral_prod_right'.measurable

end Joint

/-- Extend from a closed time interval by the two endpoint values. -/
def extend (U : ℝ) (F : Gas) : Gas := fun t => F (max 0 (min U t))

/-- Extension agrees with the given function throughout the interval. -/
theorem extend_eq {U t : ℝ} (F : Gas) (ht : t ∈ Icc 0 U) : extend U F t = F t := by
  simp only [extend, min_eq_right ht.2, max_eq_right ht.1]

/-- The extension of a continuous solution is measurable. -/
theorem joint_extend {U : ℝ} {F : Gas} (hU : 0 ≤ U)
    (hF : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Icc 0 U ×ˢ univ)) :
    Joint (extend U F) := by
  let p (z : ℝ × Phase) := (max 0 (min U z.1), z.2)
  have hm (z : ℝ × Phase) : p z ∈ Icc 0 U ×ˢ univ :=
    ⟨⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩, trivial⟩
  exact (hF.comp_continuous (show Continuous p by unfold p; fun_prop) hm).measurable

end BoltzmannBlowup.Fluid.Moments
