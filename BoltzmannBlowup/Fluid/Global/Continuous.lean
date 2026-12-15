module

public import BoltzmannBlowup.Fluid.Global.Cost
public import BoltzmannBlowup.Fluid.Capped.Main

/-!
# Continuity of the trajectory comparison costs

Remark 4 (`sec:conclude`). The cap is strictly positive, and the two
collision terms are continuous on the whole interval. We integrate
the comparison over a compact velocity ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

open Averaging

variable {ε a b : ℝ} {F G : Gas} {f g : Vel → Vel → ℝ}

/-- Nonnegativity of the normalised source. -/
theorem logCost_nonneg {u : Vel → ℝ} (hu : ∀ v, 0 ≤ u v) (a : ℝ) (v : Vel) :
    0 ≤ logCost a u v :=
  div_nonneg (abs_nonneg _) (add_nonneg zero_le_one (hu _))

/-- Nonnegativity of the comparison cost. -/
theorem cost_nonneg {u w : Vel → ℝ} (hu : ∀ v, 0 ≤ u v) (hw : ∀ v, 0 ≤ w v)
    (a b : ℝ) (v : Vel) : 0 ≤ cost a b u w v :=
  le_min (add_nonneg (logCost_nonneg hu _ _) (logCost_nonneg hw _ _))
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Continuity of the gain at all nonnegative times. -/
theorem gain_joint (hf : Capped.Solution ε a f F) :
    Mild.Joint (Ici 0) (fun t x v => Qplus (F t x) (F t x) v) := by
  apply Capped.global_joint
  intro U hU
  obtain ⟨_,h⟩ := hf.slab hU
  exact h.gain_joint

/-- The velocity-independent collision frequency as a joint function on phase space. -/
theorem rho_joint (hf : Capped.Solution ε a f F) :
    Mild.Joint (Ici 0) (fun t x _ => rho F t x) := by
  apply Capped.global_joint
  intro U hU
  obtain ⟨_,h⟩ := hf.slab hU
  exact h.rho_joint

/-- Continuity of the cap multiplier. -/
theorem factor_joint (hf : Capped.Solution ε a f F) :
    Mild.Joint (Ici 0) (fun t x _ => Capped.factor a (rho F t x)) := by
  have hd := rho_joint hf
  unfold Mild.Joint at hd ⊢
  exact (continuousOn_const.add (hd.div_const a)).inv₀
    (fun p hp => (Capped.denominator hf.cap
      (integral_nonneg fun v => (hf.positive _ hp.1 _ v).le)).ne')

/-- Absolute logarithmic source along the approximating evolution. -/
theorem logCost_joint (hf : Capped.Solution ε a f F) :
    Mild.Joint (Ici 0) (fun t x => logCost a (F t x)) := by
  have hd := rho_joint hf
  have hp := gain_joint hf
  have hk := factor_joint hf
  have hh := hf.joint
  unfold Mild.Joint at hd hp hk hh ⊢
  simp only [logCost,Mild.Q_self]
  exact (hk.mul (hp.sub (hh.mul hd))).abs.div (continuousOn_const.add hh)
    (fun p hs => (add_pos zero_lt_one (hf.positive _ hs.1 _ _)).ne')

/-- Joint continuity of the minimum of the two comparison bounds. -/
theorem cost_joint (hf : Capped.Solution ε a f F) (hg : Capped.Solution ε b g G) :
    Mild.Joint (Ici 0) (fun t x => cost a b (F t x) (G t x)) := by
  have h₁ := logCost_joint hf
  have h₂ := logCost_joint hg
  have k₁ := factor_joint hf
  have k₂ := factor_joint hg
  unfold Mild.Joint at h₁ h₂ k₁ k₂ ⊢
  exact (h₁.add h₂).inf (((k₁.mul (gain_joint hf)).sub (k₂.mul (gain_joint hg))).abs.add
    ((k₁.mul (rho_joint hf)).sub (k₂.mul (rho_joint hg))).abs)



/-- Integration in a compact velocity ball preserves joint continuity. -/
theorem ball_continuous (h : Mild.Joint (Ici 0) F) (R : ℝ) :
    ContinuousOn (fun z : ST => ∫ v, F z.1 z.2 v ∂BV R) (Ici 0 ×ˢ univ) := by
  intro z hz
  let S : Set ST := Ici 0 ×ˢ univ
  let K := Metric.closedBall z 1 ∩ S
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_Ici.prod isClosed_univ)
  have hC : ContinuousOn (fun p : ST × Vel => F p.1.1 p.1.2 p.2) (K ×ˢ Metric.closedBall 0 R) :=
    ContinuousOn.comp h (f := fun p : ST × Vel => (p.1.1,p.1.2,p.2))
      (by fun_prop) (fun _ hp => ⟨hp.1.2.1,trivial⟩)
  obtain ⟨B,hB⟩ := (hc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hC
  have hi : Integrable (fun _ : Vel => B) (BV R) :=
    integrableOn_const (isCompact_closedBall (0:Vel) R).measure_lt_top.ne
  refine continuousWithinAt_of_dominated (F := fun p : ST => F p.1 p.2) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (h.measurable hp.1 p.2).aestronglyMeasurable
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds z zero_lt_one),
      self_mem_nhdsWithin] with p hp hS
    exact (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun v hv =>
      hB (p,v) ⟨⟨hp,hS⟩,hv⟩
  exact .of_forall fun v => ContinuousOn.comp h (f := fun p : ST => (p.1,p.2,v))
    (by fun_prop) (s := S) (fun _ hp => ⟨hp.1,trivial⟩) z hz

/-- The absolute source cost is continuous after velocity integration. -/
theorem logBall_continuous (hf : Capped.Solution ε a f F) (R : ℝ) :
    ContinuousOn (fun z : ℝ × Vel => logBall R a (F z.1 z.2)) (Ici 0 ×ˢ univ) :=
  ball_continuous (logCost_joint hf) R

/-- The comparison cost is continuous after velocity integration. -/
theorem costBall_continuous (hf : Capped.Solution ε a f F) (hg : Capped.Solution ε b g G) (R : ℝ) :
    ContinuousOn (fun z : ℝ × Vel => costBall R a b (F z.1 z.2) (G z.1 z.2)) (Ici 0 ×ˢ univ) :=
  ball_continuous (cost_joint hf hg) R

end Global

end BoltzmannBlowup.Fluid
