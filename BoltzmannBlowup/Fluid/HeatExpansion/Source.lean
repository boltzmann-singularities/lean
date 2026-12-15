module

public import BoltzmannBlowup.Fluid.HeatExpansion.MicroFamily
public import BoltzmannBlowup.Fluid.HeatExpansion.Family
public import BoltzmannBlowup.Fluid.Energy.ChainCollision

/-!
# Microscopic bounds for separated collision sources

For §2 (`sec:regular`, `eq:approx`) each spatially differentiated
collision source splits into finitely many velocity modes. We transfer
the velocity estimates to the full differentiated fields. The proofs
allow one factor to be the spatially constant equilibrium.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion Energy BoltzmannBlowup.Fluid.Regular

namespace MicroFamily

variable {ι : Type*} {S : ℝ} {F G : ι → Gas} {P Q : Vel → ℝ} {u : ι → Scalar}

private theorem velocity_strip (h : Function.HasTemperateGrowth P) :
    Strip 0 (fun _ z => weighted P z.2) := by
  obtain ⟨K,hK,hk⟩ := weighted_bounded h
  have hc : Continuous (weighted P) := continuous_sqrtM.mul h.1.continuous
  exact ⟨(hc.comp continuous_snd.snd).continuousOn,K,hK,fun _ _ z => hk z.2⟩

private theorem gamma_mode (hu : Spatial S u) (hP : Function.HasTemperateGrowth P)
    (hQ : Function.HasTemperateGrowth Q) :
    MicroFamily S (fun a t x v => u a t x * Γ (weighted P) (weighted Q) v) := by
  have hs := (velocity_strip hP).collide (velocity_strip hQ)
  have ht : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  have h₁ := square_weighted hP
  have h₂ := square_weighted hQ
  obtain ⟨_,_,hb⟩ := hs.bound
  exact tensor hu (hs.velocity ht 0) (fun v => hb 0 ht (0,v)) (h₁.gamma h₂)
    (gamma_basis h₁ h₂)

private theorem gamma_scale_pair (P Q : Vel → ℝ) (a b : ℝ) (v : Vel) :
    (a*b) * Γ (weighted P) (weighted Q) v =
      Γ (weighted (fun w => a * P w)) (weighted (fun w => b * Q w)) v := by
  rw [Γ,Γ,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  unfold gammaTerm QplusTerm weighted
  ring

private theorem gamma_comm (P Q : Vel → ℝ) (v : Vel) : Γ P Q v = Γ Q P v := by
  rw [Γ,Γ]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  unfold gammaTerm
  ring

private theorem gamma_add_right {R : Vel → ℝ} (hP : Function.HasTemperateGrowth P)
    (hQ : Function.HasTemperateGrowth Q) (hR : Function.HasTemperateGrowth R) (v : Vel) :
    Γ (weighted P) (weighted Q) v + Γ (weighted P) (weighted R) v =
      Γ (weighted P) (weighted (fun w => Q w + R w)) v := by
  rw [Γ,Γ,Γ,← integral_add (integrable_gamma_weighted hP hQ v)
    (integrable_gamma_weighted hP hR v)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  unfold gammaTerm QplusTerm weighted
  ring

private theorem growth (h : Separated S F) (a : ι) (t : ℝ) (x : Vel) :
    Function.HasTemperateGrowth (F a t x) := by
  induction h with
  | term _ hP => exact (Function.HasTemperateGrowth.const _).mul hP
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

private theorem gamma_term (hu : Multiplier S u) (hP : Function.HasTemperateGrowth P)
    (h : Separated S F) :
    MicroFamily S (fun a t x => Γ (weighted (fun w => u a t x * P w))
      (weighted (F a t x))) := by
  induction h with
  | @term w Q hw hQ =>
    refine (gamma_mode (hw.mul_multiplier hu) hP hQ).congr fun a t _ x v => ?_
    rw [mul_comm (w a t x)]
    exact gamma_scale_pair P Q _ _ v
  | add h₁ h₂ ih₁ ih₂ =>
    refine (ih₁.add ih₂).congr fun a t _ x v => ?_
    exact gamma_add_right ((Function.HasTemperateGrowth.const _).mul hP)
      (growth h₁ a t x) (growth h₂ a t x) v

/-- A collision of two separated coefficients is uniformly microscopic. -/
theorem gamma (hf : Separated S F) (hg : Separated S G) :
    MicroFamily S (fun a t x => Γ (weighted (F a t x)) (weighted (G a t x))) := by
  induction hf with
  | term hu hP => exact gamma_term hu.multiplier hP hg
  | @add f g h₁ h₂ ih₁ ih₂ =>
    refine (ih₁.add ih₂).congr fun a t _ x v => ?_
    rw [gamma_comm (weighted (f a t x)),gamma_comm (weighted (g a t x)),
      gamma_add_right (growth hg a t x) (growth h₁ a t x) (growth h₂ a t x)]
    exact gamma_comm _ _ _

/-- The same result holds with the spatially constant Maxwellian in the first slot. -/
theorem linear (h : Separated S F) :
    MicroFamily S (fun a t x => Γ sqrtM (weighted (F a t x))) := by
  have hc : Multiplier S (fun _ : ι => fun _ _ => (1:ℝ)) :=
    multiplier_const zero_le_one (fun _ => (abs_one).le)
  have he : weighted (fun _ => (1:ℝ) * 1) = sqrtM := by ext; simp [weighted]
  simpa only [he] using gamma_term hc (Function.HasTemperateGrowth.const (1:ℝ)) h

end MicroFamily

end BoltzmannBlowup.Fluid.Thermal.Profile
