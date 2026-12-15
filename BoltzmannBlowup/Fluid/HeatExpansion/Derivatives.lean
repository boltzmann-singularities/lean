module

public import BoltzmannBlowup.Fluid.HeatExpansion.Uniform

/-!
# The partial derivatives in the printed defect

In §2 (`sec:regular`, `eq:approx`), first follow each coefficient
along a stationary trajectory. A second characteristic with spatial
speed v then determines the directional derivative by subtraction.
`partials` identifies all four terms even at a time boundary.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion Energy BoltzmannBlowup.Fluid.Regular

variable {S t : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

private theorem transport {B d b : ℝ} {g : Gas} (hg : Controlled S g B) (hS : 0 < S)
    (ht : t ∈ Icc 0 S) (x v : Vel)
    (hd : HasDerivWithinAt (fun s => g s x v) d (Icc 0 S) t)
    (hf : HasDerivWithinAt (fun s => g s (freeX 1 s (x - t • v) v) v) (d + b) (Icc 0 S) t) :
    fderiv ℝ (fun y => g t y v) x v = b := by
  let y := x - t • v
  let F (s r : ℝ) := g s (freeX 1 r y v) v
  let D (s r : ℝ) := form (fun i => xJet [i] (g s) (freeX 1 r y v) v) v
  have hy : freeX 1 t y v = x := by simp [freeX,y]
  have h₁ : HasDerivWithinAt (fun s => F s t) d (Icc 0 S) t := by
    simpa only [F,hy] using hd
  have h₂ (s : ℝ) (hs : s ∈ Icc 0 S) (r : ℝ) : HasDerivAt (F s) (D s r) r := by
    simpa only [inv_one,one_mul] using! static_flight_derivative (hg.smooth s hs v) [] 1 y v r
  have hc : ContinuousOn (Function.uncurry D) (Icc 0 S ×ˢ univ) := by
    unfold Function.uncurry D form
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.const_mul ?_ _
    exact (hg.xcont [i] (by simp)).comp
      (f := fun z : ℝ × ℝ => (z.1,freeX 1 z.2 y v,v))
      (by unfold freeX; fun_prop) (fun _ hp => ⟨hp.1,trivial⟩)
  have h := derivative_diagonal h₁ h₂ (hc (t,t) ⟨ht,trivial⟩)
  have hu := uniqueDiffOn_Icc hS t ht
  have he : d + D t t = d + b := (h.derivWithin hu).symm.trans (hf.derivWithin hu)
  simpa only [D,hy,xJet,xDeriv,form_functional] using add_left_cancel he

/-- The temporal derivatives and the two spatial derivatives in the v-direction
are the corresponding sampled polynomials times the half-Maxwellian. -/
theorem partials (hS : 0 < S) (hu : HydroSolution S U p) (h : Heat S U θ)
    {a : ℝ} (ha : |a| ≤ 1) (ht : t ∈ Icc 0 S) (x v : Vel) :
    let P := value S U p θ a
    derivWithin (fun s => (P s x).g₀ v) (Icc 0 S) t = sqrtM v * (P t x).timeZero v ∧
    derivWithin (fun s => (P s x).g₁ v) (Icc 0 S) t = sqrtM v * (P t x).timeFirst v ∧
    fderiv ℝ (fun y => (P t y).g₀ v) x v = sqrtM v * (P t x).jet.transportZero v ∧
    fderiv ℝ (fun y => (P t y).g₁ v) x v = sqrtM v * (P t x).transportFirst v := by
  obtain ⟨_,_,hb⟩ := uniform hu h
  obtain ⟨h₀,h₁,_⟩ := hb a ha
  obtain ⟨d₀,d₁⟩ := derivative_coefficients hu h a 0 x v ht
  simp only [freeX,div_zero,zero_smul,add_zero,inv_zero,zero_mul] at d₀ d₁
  have hu' := uniqueDiffOn_Icc hS t ht
  have hd₀ := d₀.const_mul (sqrtM v)
  have hd₁ := d₁.const_mul (sqrtM v)
  refine ⟨hd₀.derivWithin hu',hd₁.derivWithin hu',?_⟩
  obtain ⟨f₀,f₁⟩ := derivative_coefficients hu h a 1 (x - t • v) v ht
  have hy : freeX 1 t (x - t • v) v = x := by simp [freeX]
  simp only [hy,inv_one,one_mul] at f₀ f₁
  exact ⟨transport h₀ hS ht x v hd₀ ((f₀.const_mul _).congr_deriv (mul_add _ _ _)),
    transport h₁ hS ht x v hd₁ ((f₁.const_mul _).congr_deriv (mul_add _ _ _))⟩

end BoltzmannBlowup.Fluid.Thermal.Profile
