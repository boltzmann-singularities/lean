module

public import BoltzmannBlowup.Fluid.LerayMicro.Local

/-!
# Evaluation of the renormalised moment balance

The endpoint and streaming terms from the kinetic equation of
Remark 4 (`sec:conclude`) are integrated first in velocity. The
same velocity cutoff applies on each subinterval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.MomentBalance

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy Source
open Pressure (D)

/-- Velocity probe in the renormalised kinetic equation. -/
def test (W : Vel → ℝ) (ε : ℝ) (v : Vel) := W v * cutoff ε v

/-- Right hand side after integration in velocity. -/
def rhs (ε : ℝ) (F : Gas) (W ψ : Vel → ℝ) (z : ST) :=
  (∑ i, D i ψ z.2 * transport ε F W i z) + ψ z.2 * Dynamic.defect ε F W z

variable {ε U t : ℝ} {F : Gas} {z : ST} {W ψ : Vel → ℝ}

/-- The product probe is smooth with compact support. -/
theorem test_kernel (hw : W = Dynamic.energy ∨ ∃ j, W = coord j) (hε : 0 < ε) :
    Korn.Kernel (test W ε) :=
  ⟨(mode hw).growth.1.mul (cutoff_smooth ε),(cutoff_compact hε).mul_left (f := W)⟩

/-- Exact kinetic balance on the full slab. -/
theorem kinetic (h : Renormalized ε 0 U F)
    (hw : W = Dynamic.energy ∨ ∃ j, W = coord j) (hs : Korn.Kernel ψ) :
    Renormalized.Balance 0 U
      (boundary beta F ψ (test W ε))
      (LerayEntropy.change ε beta gamma F ψ (test W ε)) :=
  static_balance h normalizer hs (test_kernel hw h.knudsen)

/-- Separating the spatial test in the endpoint velocity integral. -/
theorem boundary_scalar (ε : ℝ) (F : Gas) (W ψ : Vel → ℝ) (t : ℝ) (x : Vel) :
    (∫ v, boundary beta F ψ (test W ε) t (x,v))/ε = ψ x * moment ε F W (t,x) := by
  rw [Dynamic.moment,← mul_div_assoc,← integral_const_mul]
  refine congrArg (· / ε) <| integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [boundary,test]
  ring

/-- The scaled endpoint moment is integrable and gives the trace term. -/
theorem endpoint (h : Renormalized ε 0 U F)
    (hw : W = Dynamic.energy ∨ ∃ j, W = coord j) (hs : Korn.Kernel ψ) (ht : t ∈ Icc 0 U) :
    Integrable (fun x => ψ x * moment ε F W (t,x)) ∧
    (∫ x, ψ x * moment ε F W (t,x)) =
      (∫ p, boundary beta F ψ (test W ε) t p ∂volume.prod volume) / ε := by
  have hi := (kinetic h hw hs).boundary t ht
  have he := boundary_scalar ε F W ψ t
  simp_rw [← he]
  exact ⟨hi.integral_prod_left.div_const _,by rw [integral_div,integral_prod _ hi]⟩

/-- Rescaling the streaming integral recovers the acoustic transport. -/
theorem transport_scalar (ε : ℝ) (F : Gas) (W : Vel → ℝ) (z : ST) (i : Fin 3) :
    (∫ v, Renormalized.normalized beta F z.1 (z.2,v) / ε * (v i * test W ε v)) / ε =
      transport ε F W i z := by
  rw [transport,← integral_div,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  unfold test
  simp only [div_eq_mul_inv]
  ring

/-- Rescaling the source integral recovers precisely the conservation defect. -/
theorem defect_scalar (ε : ℝ) (F : Gas) (W : Vel → ℝ) (z : ST) :
    (∫ v, (ε^2)⁻¹ * Renormalized.source gamma F z.1 (z.2,v) * test W ε v) / ε =
      Dynamic.defect ε F W z := by
  rw [Dynamic.defect,← integral_div,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  unfold test
  simp only [div_eq_mul_inv]
  ring

/-- Integrating the scaled right hand side on one physical fibre. -/
theorem rhs_scalar (hf : Leading.Fiber ε F z.1 z.2)
    (hw : W = Dynamic.energy ∨ ∃ j, W = coord j) (ψ : Vel → ℝ) :
    (∫ v, LerayEntropy.change ε beta gamma F ψ (test W ε) z.1 (z.2,v)) / ε =
      rhs ε F W ψ z := by
  have hm : Measurable gamma := by unfold gamma; fun_prop
  rw [hf.integrated normalizer beta_meas hm ψ (test_kernel hw hf.pos),
    add_div,Finset.sum_div,mul_div_assoc,defect_scalar,rhs]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by
    rw [mul_div_assoc,transport_scalar])

end BoltzmannBlowup.Fluid.LerayMicro.MomentBalance
