module

public import BoltzmannBlowup.Fluid.Mild.Source
public import BoltzmannBlowup.Fluid.Regular.Contraction
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# Contraction on the whole time slab

Section 5, `sec:perturbation`. An exponential integrating weight absorbs
the full L¹ time bound at once. To make the map globally Lipschitz we
truncate its input at the prescribed envelope. The estimate at the fixed
point will put it inside the region where truncation is the identity.
The main declaration is `KernelBounds.response`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

variable {ε T U B C : ℝ} {F G : Gas}

/-- The weighted contraction principle in slab coordinates. -/
theorem joint_fixed_point {W : Gas} {R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ t ∈ Icc 0 U, ∀ x v, 0 ≤ W t x v) (hc : Joint (Icc 0 U) W)
    (P : Gas → Gas) (hp : ∀ F, Joint (Icc 0 U) F → Joint (Icc 0 U) (P F))
    (hi : Control U W (P 0) R) (ht : ∀ F G, Joint (Icc 0 U) F → Joint (Icc 0 U) G →
      ∀ D : ℝ, 0 ≤ D → Control U W (F - G) D → Control U W (P F - P G) (D / 2)) :
    ∃ F, Joint (Icc 0 U) F ∧ (∀ t ∈ Icc 0 U, ∀ x v, P F t x v = F t x v) ∧
      Control U W F (2 * R) := by
  let flat := fun (F : Gas) (p : ℝ × Phase) => F p.1 p.2.1 p.2.2
  let gas := fun (f : ℝ × Phase → ℝ) (t : ℝ) (x v : Vel) => f (t,x,v)
  obtain ⟨f,hf,he,hb⟩ := Regular.weighted_fixed_point (S := Icc 0 U ×ˢ univ)
    (W := flat W) hR (fun p h => hw p.1 h.1 p.2.1 p.2.2) hc (fun f => flat (P (gas f)))
    (fun f => hp (gas f)) (fun p h => hi p.1 h.1 p.2.1 p.2.2)
    (fun f g hf hg D hD hd p h => ht (gas f) (gas g) hf hg D hD
      (fun t hr x v => hd (t,x,v) ⟨hr,trivial⟩) p.1 h.1 p.2.1 p.2.2)
  exact ⟨gas f,hf,fun t hr x v => he (show (t,x,v) ∈ Icc 0 U ×ˢ univ from ⟨hr,trivial⟩),
    fun t hr x v => hb (t,x,v) ⟨hr,trivial⟩⟩

/-- Truncation of a gas at the envelope of the iteration ball. -/
def clip (ε T B : ℝ) (F : Gas) : Gas := fun t x v =>
  max (min (F t x v) (B * envelope ε T t x v)) (-(B * envelope ε T t x v))

/-- The truncation does not increase the distance on any velocity slice. -/
theorem clip_lipschitz (ε T B : ℝ) (F G : Gas) (t : ℝ) (x v : Vel) :
    |clip ε T B F t x v - clip ε T B G t x v| ≤ |F t x v - G t x v| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (F t x v - G t x v))] using
    abs_min_sub_min_le_max (F t x v) (B * envelope ε T t x v) (G t x v) (B * envelope ε T t x v)

/-- Truncation maps every jointly continuous function into the weighted ball. -/
theorem clip_weighted (hB : 0 ≤ B) (hf : Joint (Icc 0 U) F) :
    Weighted ε T U B (clip ε T B F) := by
  have hc := (continuous_envelope ε T).const_mul B
  refine ⟨(ContinuousOn.inf hf hc.continuousOn).sup hc.neg.continuousOn, ?_⟩
  intro t ht x v
  have hw := mul_nonneg hB (Gain.envelope_pos ε T t x v).le
  exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (neg_le_self hw)⟩

/-- Truncation is the identity inside the ball, including its boundary. -/
theorem Weighted.clip_eq (hf : Weighted ε T U B F) {t : ℝ} (ht : t ∈ Icc 0 U) :
    clip ε T B F t = F t := by
  ext x v
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf.bound t ht x v)
  exact (max_eq_left (h₁.trans (min_eq_left h₂).ge)).trans (min_eq_left h₂)

/-- Subtract transported integrals by subtracting their sources. -/
theorem transportIntegral_sub (hf : Source T U F) (hg : Source T U G) (ε : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    transportIntegral ε F t x v - transportIntegral ε G t x v =
      transportIntegral ε (F - G) t x v := by
  let y := freeX ε (-t) x v
  have he : freeX ε t y v = x := by unfold y; rw [freeX_add, add_neg_cancel, freeX_zero]
  rw [← he, transportIntegral_line, transportIntegral_line, transportIntegral_line]
  have hs := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  exact (integral_sub ((hf.integrable ε y v).mono_set hs)
    ((hg.integrable ε y v).mono_set hs)).symm

/-- The exponentially weighted envelope for a prescribed Lipschitz constant. -/
def iterationWeight (ε T K : ℝ) : Gas := fun t x v =>
  clock T (2 * (K * 1)) t * envelope ε T t x v

/-- Continuity of the weight used for contraction. -/
theorem iterationWeight_joint (hU : 0 ≤ U) (ε T K : ℝ) :
    Joint (Icc 0 U) (iterationWeight ε T K) :=
  ((clock_continuous hU T (2 * (K * 1))).comp (s := Icc 0 U ×ˢ univ) continuousOn_fst
    (fun _ h => h.1)).mul (continuous_envelope ε T).continuousOn

/-- A difference of auxiliary collision responses contracts in this weight. -/
theorem KernelBounds.response (h : KernelBounds ε T U C) (hε : 0 < ε)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hf : Weighted ε T U B F) (hg : Weighted ε T U B G)
    {D : ℝ} (hD : 0 ≤ D)
    (hd : Control U (iterationWeight ε T ((ε ^ 2)⁻¹ * (4 * B * C))) (F - G) D) :
    Control U (iterationWeight ε T ((ε ^ 2)⁻¹ * (4 * B * C)))
      (transportIntegral ε (modified ε F) - transportIntegral ε (modified ε G)) (D / 2) := by
  have hC := h.pos
  let K := (ε ^ 2)⁻¹ * (4 * B * C)
  have hK : 0 ≤ K := by unfold K; positivity
  have hs := h.modified_source hε hB hf
  have hr := h.modified_source hε hB hg
  intro t ht x v
  simp only [Pi.sub_apply, transportIntegral_sub hs hr ε ht, iterationWeight]
  rw [← mul_assoc]
  refine response_bound hT hK hD (envelope_flightWeight ε T U)
    ((hs.sub hr).integrable ε) ?_ t ht x v
  intro s hu y
  refine h.modified_lipschitz hB hf hg hu (mul_nonneg hD (clock_pos _ _ _).le) ?_
  intro z
  exact (hd s hu.1 y z).trans_eq (mul_assoc _ _ _).symm

end BoltzmannBlowup.Fluid.Mild
