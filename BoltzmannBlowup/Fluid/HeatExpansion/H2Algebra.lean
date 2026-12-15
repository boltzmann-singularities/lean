module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Core

/-!
# The collision product rule on the tensor core

For §2 (`sec:regular`, `eq:approx`), `Core.collide` gives closure of the
tensor core. `Core.product_rule` proves the Leibniz identity using
bilinearity at fixed velocity and the ordinary scalar product rule.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace Core

variable {f g h : Phase → ℝ}

/-- The polarised collision is symmetric. -/
theorem comm (f g : Phase → ℝ) : collision f g = collision g f := by
  funext z
  unfold collision Γ
  refine integral_congr_ae (ae_of_all _ fun _ => ?_)
  unfold gammaTerm
  ring

/-- Evaluating a collision on two elementary tensors. -/
theorem collision_tensor (u p w q : Vel → ℝ) :
    collision (fun z => u z.1 * p z.2) (fun z => w z.1 * q z.2) =
      fun z => u z.1 * w z.1 * Γ p q z.2 := by
  funext z
  rw [collision,Γ,Γ,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun _ => ?_)
  unfold gammaTerm QplusTerm atX
  ring

/-- Distributing over a sum in the first slot. -/
theorem add_left (hf : Core f) (hg : Core g) (hh : Core h) :
    collision (f + g) h = collision f h + collision g h := by
  funext z
  rw [Pi.add_apply,collision,collision,collision,Γ,Γ,Γ,
    ← integral_add ((hf.velocity z.1).integrable (hh.velocity z.1) z.2)
      ((hg.velocity z.1).integrable (hh.velocity z.1) z.2)]
  refine integral_congr_ae (ae_of_all _ fun _ => ?_)
  simp only [gammaTerm,QplusTerm,atX,Pi.add_apply]
  ring

/-- Distributing over a sum in the second slot. -/
theorem add_right (hf : Core f) (hg : Core g) (hh : Core h) :
    collision f (g + h) = collision f g + collision f h := by
  rw [comm,add_left hg hh hf,comm _ f,comm h f]

/-- Closure of the spatial tensor core under collision. -/
theorem collide (hf : Core f) (hg : Core g) : Core (collision f g) := by
  induction hf with
  | tensor hu hp =>
    induction hg with
    | tensor hw hq =>
      rw [collision_tensor]
      exact tensor (test_mul hu hw) (hp.gamma hq)
    | add hg hh ih₁ ih₂ =>
      rw [add_right (tensor hu hp) hg hh]
      exact ih₁.add ih₂
  | add hf hh ih₁ ih₂ =>
    rw [add_left hf hh hg]
    exact ih₁.add ih₂

private theorem strip (hf : Core f) : Strip 0 (fun _ => f) := by
  induction hf with
  | @tensor u q hu hq =>
    obtain ⟨A,ha⟩ := hu.compact.exists_bound_of_continuous hu.smooth.continuous
    obtain ⟨B,hb⟩ := hq.bounded
    have hA := (norm_nonneg _).trans (ha 0)
    have hB := (abs_nonneg _).trans (hb 0)
    refine ⟨((tensor hu hq).continuous.comp continuous_snd).continuousOn,A*B,by positivity,
      fun _ _ z => ?_⟩
    rw [abs_mul,← Real.norm_eq_abs]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) hA
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

private theorem step (hf : Core f) (i : Idx) :
    Step 0 i (fun _ => f) (fun _ => slot [i] f) := by
  refine ⟨hf.strip,(hf.derivative [i]).strip,fun _ _ x v s => ?_⟩
  have hs : HasDerivAt (fun r : ℝ => x + r • axis i) (axis i) s := by
    simpa using (((hasDerivAt_id' s).smul_const (axis i)).const_add x)
  exact (((hf.spatial v).smooth.differentiable (by simp)
    (x + s • axis i)).hasFDerivAt).comp_hasDerivAt s hs

/-- The bilinear Leibniz rule follows from differentiation under the velocity integral. -/
theorem product_rule (hf : Core f) (hg : Core g) (i : Idx) :
    slot [i] (collision f g) = collision (slot [i] f) g + collision f (slot [i] g) := by
  funext z
  have ht : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  have hd := ((hf.collide hg).step i).deriv 0 ht z.1 z.2 0
  have h := ((hf.step i).collide (hg.step i)).deriv 0 ht z.1 z.2 0
  simpa only [zero_smul,add_zero,Pi.add_apply] using hd.unique h

/-- Composition of derivative slots, using words in the same order as the jets. -/
theorem slot_append (l m : List Idx) (f : Phase → ℝ) : slot (l ++ m) f = slot l (slot m f) :=
  funext fun z => congrFun (Expansion.xDeriv_append l m (fun y => f (y,z.2))) z.1

/-- The energy of the difference is computed from differences of the jets. -/
theorem slot_sub (hf : Core f) (hg : Core g) (l : List Idx) :
    slot l (f - g) = slot l f - slot l g := by
  have he := (hf.sub hg).slot_add hg l
  rw [sub_add_cancel] at he
  exact eq_sub_iff_add_eq.mpr he.symm

/-- A difference of collisions expands into two terms with a difference factor. -/
theorem difference {f' g' : Phase → ℝ} (hf : Core f) (hg : Core g) (hf' : Core f')
    (hg' : Core g') :
    collision f g - collision f' g' =
      collision (f-f') g + collision f' (g-g') := by
  have h₁ := (hf.sub hf').add_left hf' hg
  have h₂ := hf'.add_right (hg.sub hg') hg'
  rw [sub_add_cancel] at h₁ h₂
  rw [h₁,h₂,← add_assoc,add_sub_cancel_right]

end Core

end BoltzmannBlowup.Fluid.H2
