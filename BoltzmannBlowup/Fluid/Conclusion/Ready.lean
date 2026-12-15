module

public import BoltzmannBlowup.Fluid.Conclusion.Small
public import BoltzmannBlowup.Fluid.Regular.Through

/-!
# Preparation of a single solution

Before diagonal extraction we work with a fixed regular fluid
trajectory u on the longer interval. The `Small` estimates lose
one power of ε for the current and two for the relative entropy, as
in the choice of parameters following `eq:diff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

open BoltzmannBlowup.Fluid.Regular

variable {ε T U S a d : ℝ} {u : Field} {G : ℝ → Gas} {F : Gas}

/-- The estimates retained for diagonal selection. -/
structure Ready (ε T S d : ℝ) (u : Field) (F : Gas) : Prop where
  /-- Smooth, positive, rapidly decreasing data. -/
  initial : Initial F
  /-- The classical equation before the focus. -/
  solution : ClassicalSolution ε T F
  /-- Strong trace and entropy identity. -/
  trace : Moments.Trace ε T F
  /-- The scaled entropy has the desired leading term. -/
  entropy_bound : |(ε^2)⁻¹ * entropy (F 0) - (∫ x, ‖u 0 x‖^2)/2| ≤ ε^2+d
  /-- Preparation relative to the initial velocity. -/
  phase_bound : Moments.Bound 2 (initialError ε u F) (ε^3+d)
  /-- Uniform bounds on the shorter interval. -/
  transport : ∀ t ∈ Icc 0 S, ∀ x,
    |rho F t x - 1| ≤ ε^4+d ∧ ‖current ε F t x - u t x‖ ≤ ε^3+d

private theorem entropy_prepared (hε : 0 < ε) (h : Background ε T U d u G)
    (ha : a ∈ parameters ε) (hs : Small ε S (G a) F) :
    |(ε^2)⁻¹ * entropy (F 0) - (∫ x, ‖u 0 x‖^2)/2| ≤ ε^2+d := by
  refine (abs_sub_le _ ((ε^2)⁻¹ * entropy (G a 0)) _).trans
    (add_le_add ?_ (h.entropy_bound _ ha).2)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (ε^2)⁻¹),
    inv_mul_le_iff₀ (by positivity),← pow_add]
  exact hs.entropy_gap


private theorem phase_prepared (hε : 0 < ε) (hU : 0 ≤ U) (hu : Continuous (u 0))
    (h : Background ε T U d u G) (ha : a ∈ parameters ε) (hs : Small ε S (G a) F) :
    Moments.Bound 2 (initialError ε u F) (ε^3+d) := by
  have hG : Measurable (Function.uncurry (initialError ε u (G a))) := by
    have hg := (h.phase _ ha 0 ⟨le_rfl,hU⟩).continuous
    change Measurable (fun z : Phase => ε⁻¹ * (Function.uncurry (G a 0) z - M z.2)
      - M z.2 * ⟪z.2,u 0 z.1⟫)
    have hm := continuous_M
    exact Continuous.measurable (by fun_prop)
  have hg : Moments.Bound 2 (initialError ε u (G a)) d :=
    ⟨hG,(h.initial _ ha).1,(h.initial _ ha).2⟩
  have hp := (hs.phase.scale ε⁻¹).add hg
  rw [abs_of_pos (inv_pos.mpr hε),show ε⁻¹ * ε^4 = ε^3 by field_simp] at hp
  have he : initialError ε u F =
      (fun x v => ε⁻¹ * (F 0 - G a 0) x v) + initialError ε u (G a) := by
    funext x v
    simp only [initialError,Pi.add_apply,Pi.sub_apply]
    ring
  rwa [he]

/-- A small perturbation of a regular gas preserves the required preparation. -/
theorem ready (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hS : S < T)
    (hu : Continuous (u 0)) (h : Background ε T U d u G) (ha : a ∈ parameters ε)
    (hs : Small ε S (G a) F) (hi : Initial F) (hf : ClassicalSolution ε T F)
    (ht : Moments.Trace ε T F) : Ready ε T S d u F := by
  refine ⟨hi,hf,ht,entropy_prepared hε h ha hs,phase_prepared hε (hT.le.trans hU) hu h ha hs,?_⟩
  intro t ht x
  have ht' : t ∈ Ico 0 T := ⟨ht.1,ht.2.trans_lt hS⟩
  obtain ⟨hf₁,hf₂,-⟩ := hf.collision t ht' x
  obtain ⟨hg₁,hg₂,-⟩ := (h.classical hU ha).collision t ht' x
  obtain ⟨h₁,h₂⟩ := hs.moments hε ht x hf₁ hg₁ hf₂ hg₂
  obtain ⟨h₃,h₄⟩ := h.approx _ ha _ ⟨ht.1,ht'.2.le.trans hU⟩ x
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add h₁ h₃),
    by rw [← dist_eq_norm]; rw [← dist_eq_norm] at h₂ h₄
       exact (dist_triangle _ _ _).trans (add_le_add h₂ h₄)⟩

end BoltzmannBlowup.Fluid
