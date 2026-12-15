module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Geometry

/-!
# Derivative bounds for germs of angular factors

In (3.4), `eq:pulse`, the angular ratios are only needed near the
origin of the increment space. We use globally smooth representatives
of their germs to apply the ordinary Leibniz estimates in `Pulse.Jet`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- Local derivatives controlled through a fixed order. -/
def Bound (m : ℕ) (f : Phase → ℝ) (B : ℝ) : Prop :=
  ∃ g : Phase → ℝ, f =ᶠ[𝓝 0] g ∧ ContDiff ℝ ∞ g ∧ ∀ i ≤ m, ‖iteratedFDeriv ℝ i g 0‖ ≤ B

namespace Bound

variable {m : ℕ} {f g : Phase → ℝ} {A B : ℝ}

/-- Return to the original germ. -/
theorem le (h : Bound m f A) (i : ℕ) (hi : i ≤ m) :
    ‖iteratedFDeriv ℝ i f 0‖ ≤ A := by
  obtain ⟨_,he,_,hb⟩ := h
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hb i hi

/-- The upper bound is nonnegative. -/
theorem nonneg (h : Bound m f A) : 0 ≤ A := (norm_nonneg _).trans (h.le m le_rfl)

/-- A larger constant is admissible. -/
theorem mono (h : Bound m f A) (hab : A ≤ B) : Bound m f B := by
  obtain ⟨u,he,hu,hb⟩ := h
  exact ⟨u,he,hu,fun i hi => (hb i hi).trans hab⟩

/-- Bound for a locally zero factor. -/
theorem zero (h : f =ᶠ[𝓝 0] 0) (ha : 0 ≤ A) : Bound m f A := by
  refine ⟨0,h,contDiff_const,fun i _ => ?_⟩
  rw [jet_zero (f := (0:Phase → ℝ)) (x := 0) EventuallyEq.rfl i,norm_zero]
  exact ha

/-- Multiplication of germs costs only the usual Leibniz factor. -/
theorem mul (hf : Bound m f A) (hg : Bound m g B) :
    Bound m (fun q => f q * g q) (2^m * A * B) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  obtain ⟨u,he,hu,ha'⟩ := hf
  obtain ⟨v,he',hv,hb'⟩ := hg
  refine ⟨_,he.mul he',hu.mul hv,fun i hi => ?_⟩
  refine (jet_mul hu hv (A := A) (B := B) (m := i)
    (fun j hj => ha' j (hj.trans hi)) (fun j hj => hb' j (hj.trans hi))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) ha) hb

/-- An overall nonnegative factor does not cost any derivatives. -/
theorem scale (h : Bound m f A) (hb : 0 ≤ B) :
    Bound m (fun q => B * f q) (B*A) := by
  obtain ⟨u,he,hu,ha⟩ := h
  refine ⟨fun q => B * u q,?_,contDiff_const.mul hu,fun i hi => ?_⟩
  · filter_upwards [he] with q hq
    rw [hq]
  · rw [jet_mul_const hu hb]
    exact mul_le_mul_of_nonneg_left (ha i hi) hb

/-- Addition of two germs. -/
theorem add (hf : Bound m f A) (hg : Bound m g B) :
    Bound m (fun q => f q + g q) (A+B) := by
  obtain ⟨u,he,hu,ha⟩ := hf
  obtain ⟨v,he',hv,hb⟩ := hg
  refine ⟨_,he.add he',hu.add hv,fun i hi => ?_⟩
  rw [iteratedFDeriv_add (hu.of_le (by simp)) (hv.of_le (by simp)),Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (ha i hi) (hb i hi))

/-- Every bounded family of model parameters gives a uniform bound
with the amplitude at the base point kept explicit. -/
theorem model {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : E × Phase → ℝ} (hG : ContDiff ℝ ∞ G) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ p : E, ‖p‖ ≤ 4 → ∀ f : Phase → ℝ, ∀ B : ℝ, 0 ≤ B →
      (f =ᶠ[𝓝 0] fun q => B * G (p,q)) → Bound m f (C*B) := by
  obtain ⟨C,hC,hc⟩ := model_bound hG m
  exact ⟨C,hC,fun p hp f B hb he =>
    ⟨_,he,contDiff_const.mul (hG.comp (contDiff_const.prodMk contDiff_id)),
      hc p hp _ B hb EventuallyEq.rfl⟩⟩

end Bound

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
