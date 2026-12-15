module

public import BoltzmannBlowup.Fluid.Energy.GammaDerivative

/-!
# Spatial derivatives of collision sources

The transport argument of §2, `sec:regular`, uses the product rule on
the quadratic collision operator and exact commutation with its linear
part. `Step.collide` and `Chain.linearise` record these two rules,
including joint continuity at the time endpoints.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

variable {S : ℝ} {f f' g g' : Series} {i : Fin 3} {l : List (Fin 3)}

/-- A bounded continuous phase field evaluated at a moving velocity. -/
theorem Strip.moving (hf : Strip S f) (w : ℝ × Phase → Vel) (hw : Continuous w) :
    ContinuousOn (fun z : ℝ × Phase => atX (f z.1) z.2.1 (w z)) (Icc 0 S ×ˢ univ) :=
  hf.cont.comp (s := Icc 0 S ×ˢ univ) (f := fun z => (z.1, z.2.1, w z))
    (by fun_prop)
    (fun _ hz => ⟨hz.1, mem_univ _⟩)

/-- Integrability of the collision integrand for two bounded continuous
fields, with no exceptional position or velocity. -/
theorem Strip.integrable (hf : Strip S f) (hg : Strip S g) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x v : Vel) :
    Integrable (gammaTerm (atX (f t) x) (atX (g t) x) v) collisionMeasure := by
  obtain ⟨_, _, hb⟩ := hf.bound
  obtain ⟨_, _, hc⟩ := hg.bound
  exact integrable_gammaTerm (hf.velocity ht x) (hg.velocity ht x)
    (fun w => hb t ht (x, w)) (fun w => hc t ht (x, w)) v

/-- The bilinear collision is bounded and jointly continuous. -/
theorem Strip.collide (hf : Strip S f) (hg : Strip S g) :
    Strip S (fun t => collision (f t) (g t)) := by
  obtain ⟨A, hA, ha⟩ := hf.bound
  obtain ⟨B, hB, hb⟩ := hg.bound
  constructor
  · refine continuousOn_of_dominated
      (F := fun z : ℝ × Phase => gammaTerm (atX (f z.1) z.2.1) (atX (g z.1) z.2.1) z.2.2)
      (fun z hz => (hf.integrable hg hz.1 z.2.1 z.2.2).aestronglyMeasurable) ?_
      (partner_integrable.const_mul (2 * A * B)) ?_
    · intro z hz
      refine ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs]
      exact gammaTerm_abs_le (f := atX (f z.1) z.2.1) (g := atX (g z.1) z.2.1)
        (fun w => ha z.1 hz.1 (z.2.1, w)) (fun w => hb z.1 hz.1 (z.2.1, w)) _ _
    · refine ae_of_all _ fun p => ?_
      let v := fun z : ℝ × Phase => z.2.2
      let v' := fun z : ℝ × Phase => postV z.2.2 p.1 p.2
      let w' := fun z : ℝ × Phase => postW z.2.2 p.1 p.2
      have hv : Continuous v := by unfold v; fun_prop
      have hv' : Continuous v' := by unfold v' postV; fun_prop
      have hw' : Continuous w' := by unfold w' postW; fun_prop
      exact (continuousOn_const (c := sqrtM p.1)).mul
        (((((hf.moving v' hv').mul (hg.moving w' hw')).add
          ((hg.moving v' hv').mul (hf.moving w' hw'))).div_const 2).sub
          ((((hf.moving v hv).mul (hg.moving _ (continuous_const (y := p.1)))).add
            ((hg.moving v hv).mul (hf.moving _ (continuous_const (y := p.1))))).div_const 2))
  · have := partnerMass_nonneg
    refine ⟨2 * A * B * partnerMass, by positivity, fun t ht z => ?_⟩
    exact gamma_bound (f := atX (f t) z.1) (g := atX (g t) z.1)
      (fun w => ha t ht (z.1, w)) (fun w => hb t ht (z.1, w)) z.2

/-- An axial derivative of a collision source has two product rule terms. -/
theorem Step.collide (hf : Step S i f f') (hg : Step S i g g') :
    Step S i (fun t => collision (f t) (g t))
      (fun t z => collision (f' t) (g t) z + collision (f t) (g' t) z) := by
  refine ⟨hf.src.collide hg.src, (hf.tgt.collide hg.src).add (hf.src.collide hg.tgt), ?_⟩
  intro t ht x v s
  obtain ⟨_, _, ha⟩ := hf.src.bound
  obtain ⟨_, _, ha'⟩ := hf.tgt.bound
  obtain ⟨_, _, hb⟩ := hg.src.bound
  obtain ⟨_, _, hb'⟩ := hg.tgt.bound
  let X := fun r : ℝ => x + r • axis i
  exact gamma_derivative (f := fun r => atX (f t) (X r)) (f' := fun r => atX (f' t) (X r))
    (g := fun r => atX (g t) (X r)) (g' := fun r => atX (g' t) (X r))
    (fun _ => hf.src.velocity ht _) (fun _ => hf.tgt.velocity ht _)
    (fun _ => hg.src.velocity ht _) (fun _ => hg.tgt.velocity ht _)
    (fun _ _ => ha _ ht _) (fun _ _ => ha' _ ht _) (fun _ _ => hb _ ht _) (fun _ _ => hb' _ ht _)
    (fun r w => hf.deriv t ht x w r) (fun r w => hg.deriv t ht x w r) s v

/-- A time-independent Maxwellian has zero spatial derivative. -/
theorem maxwell_step (S : ℝ) (i : Fin 3) :
    Step S i (fun _ z => sqrtM z.2) (fun _ _ => 0) := by
  obtain ⟨K, hK, hb⟩ := sqrtM_bound
  refine ⟨⟨?_, K, hK.le, fun _ _ z => hb z.2⟩,
    ⟨continuousOn_const, 0, le_rfl, fun _ _ _ => (abs_zero).le⟩, ?_⟩
  · exact (continuous_sqrtM.comp continuous_snd.snd).continuousOn
  · exact fun _ _ _ v s => hasDerivAt_const s (sqrtM v)

private theorem collision_zero (g : Phase → ℝ) (z : Phase) :
    collision (fun _ => 0) g z = 0 := by
  simp [collision, Γ, gammaTerm, QplusTerm, atX]

/-- The linearised operator commutes exactly with each axial derivative. -/
theorem Step.linearise (h : Step S i f g) :
    Step S i (fun t => linear (f t)) (fun t => linear (g t)) := by
  have hc := (maxwell_step S i).collide h
  simp only [collision_zero, zero_add] at hc
  exact hc

/-- Commute the linearised term through a chain of spatial derivatives. -/
theorem Chain.linearise (h : Chain S l f g) :
    Chain S l (fun t => linear (f t)) (fun t => linear (g t)) := by
  induction l generalizing g with
  | nil =>
    obtain ⟨rfl, hf⟩ := h
    exact ((maxwell_step S 0).src.collide hf).nil
  | cons i l ih =>
    obtain ⟨_, hp, hg⟩ := h
    exact ⟨_, ih hp, hg.linearise⟩

end BoltzmannBlowup.Fluid.Energy
