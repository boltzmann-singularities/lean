module

public import BoltzmannBlowup.Fluid.LerayEntropy.Orthogonal

/-!
# Cubic moment of the limiting fluctuation

In the stress test for Remark 4 of `sec:conclude`, the part
of the cubic polynomial orthogonal to the momentum is a sum
of a Hermite mode and a thermal flux. Both have explicit preimages
under the linearized collision operator.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

open LerayAveraging (slab)

variable {f g ψ : Vel → ℝ} {U C : ℝ} {e : ℕ → ℝ}
    {F : ℕ → Gas} {h : Gas} {q : Rate}

/-- Pairing of the limiting fluctuation with a weighted velocity polynomial. -/
def action (h : Gas) (ψ : Vel → ℝ) (U : ℝ) (w : Vel → ℝ) :=
  ∫ z, probe volume h ψ (weighted w) z ∂slab U

private def form (h : Gas) (ψ f : Vel → ℝ) (z : Space Vel) :=
  flatten h z * tensorTest ψ (weighted f) z

private theorem form_int (hh : MemLp (flatten h) 2 (window volume U)) (hs : Korn.Kernel ψ)
    (hf : Function.HasTemperateGrowth f) :
    Integrable (form h ψ f) (window volume U) :=
  hh.integrable_mul (test_mem hs.memLp (memLp_sqrtM_mul hf) U)

private theorem action_eq (hh : MemLp (flatten h) 2 (window volume U)) (hs : Korn.Kernel ψ)
    (hf : Function.HasTemperateGrowth f) :
    action h ψ U f = ∫ z, form h ψ f z ∂window volume U :=
  (probe_integral hh hs.memLp (w := weighted f) (memLp_sqrtM_mul hf)).2

private theorem action_sub (hh : MemLp (flatten h) 2 (window volume U)) (hs : Korn.Kernel ψ)
    (hf : Function.HasTemperateGrowth f) (hg : Function.HasTemperateGrowth g) :
    action h ψ U (fun v => f v - g v) = action h ψ U f - action h ψ U g := by
  erw [action_eq hh hs (hf.sub hg),action_eq hh hs hf,action_eq hh hs hg,
    ← integral_sub (form_int hh hs hf) (form_int hh hs hg)]
  exact integral_congr_ae <| ae_of_all _ fun z => by
    simp only [form,tensorTest,weighted,Pi.sub_apply,mul_sub]

private theorem action_add (hh : MemLp (flatten h) 2 (window volume U)) (hs : Korn.Kernel ψ)
    (hf : Function.HasTemperateGrowth f) (hg : Function.HasTemperateGrowth g) :
    action h ψ U (fun v => f v + g v) = action h ψ U f + action h ψ U g := by
  erw [action_eq hh hs (hf.add hg),action_eq hh hs hf,action_eq hh hs hg,
    ← integral_add (form_int hh hs hf) (form_int hh hs hg)]
  exact integral_congr_ae <| ae_of_all _ fun z => by
    simp only [form,tensorTest,weighted,Pi.add_apply,mul_add]

private theorem action_scale (hh : MemLp (flatten h) 2 (window volume U)) (hs : Korn.Kernel ψ)
    (hf : Function.HasTemperateGrowth f) (a : ℝ) :
    action h ψ U (fun v => a * f v) = a * action h ψ U f := by
  erw [action_eq hh hs ((Function.HasTemperateGrowth.const a).mul hf),
    action_eq hh hs hf,← integral_const_mul]
  exact integral_congr_ae <| ae_of_all _ fun z => by
    simp only [form,tensorTest,weighted,Pi.mul_apply]
    ring

/-- Macroscopic velocity component tested against a fixed spatial function. -/
def tested (u : Field) (ψ : Vel → ℝ) (U : ℝ) (i : Fin 3) :=
  ∫ z, fieldComponent u i z * ψ z.2 ∂slab U

/-- The first velocity coordinate projects onto half the macroscopic velocity. -/
theorem action_coord (h : Gas) (ψ : Vel → ℝ) (U : ℝ) (i : Fin 3) :
    action h ψ U (fun v => v i) = (1/2:ℝ) * tested (velocity h) ψ U i := by
  unfold action tested
  rw [← integral_const_mul]
  refine integral_congr_ae <| ae_of_all _ fun z => ?_
  simp only [fieldComponent,velocity_apply,momentum,probe,weighted]
  rw [← integral_const_mul,← integral_mul_const,← integral_const_mul]
  exact integral_congr_ae <| ae_of_all _ fun v => by ring

private def correction (i j k : Fin 3) (v : Vel) :=
  (delta j k * v i + delta i k * v j) - 2/3 * delta i j * v k

private theorem correction_growth (i j k : Fin 3) :
    Function.HasTemperateGrowth (correction i j k) :=
  (((Function.HasTemperateGrowth.const _).mul (temperate_coord i)).add
    ((Function.HasTemperateGrowth.const _).mul (temperate_coord j))).sub
      ((Function.HasTemperateGrowth.const _).mul (temperate_coord k))

private theorem correction_action (hh : MemLp (flatten h) 2 (window volume U))
    (hs : Korn.Kernel ψ) (i j k : Fin 3) :
    action h ψ U (correction i j k) =
      (1/2:ℝ) * (delta j k * tested (velocity h) ψ U i + delta i k * tested (velocity h) ψ U j -
        2/3 * delta i j * tested (velocity h) ψ U k) := by
  have h₁ := (Function.HasTemperateGrowth.const (delta j k)).mul (temperate_coord i)
  have h₂ := (Function.HasTemperateGrowth.const (delta i k)).mul (temperate_coord j)
  have h₃ := (Function.HasTemperateGrowth.const (2/3 * delta i j)).mul (temperate_coord k)
  unfold correction
  erw [action_sub hh hs (h₁.add h₂) h₃,action_add hh hs h₁ h₂,
    action_scale hh hs (temperate_coord i),action_scale hh hs (temperate_coord j),
    action_scale hh hs (temperate_coord k),action_coord,action_coord,action_coord]
  ring

private theorem inverse (i j k : Fin 3) :
    ∃ f, LinearAction f
      (fun v => v k * stress (axis i) (axis j) v - correction i j k v) := by
  have ha := (linear_inverse_cubic (axis i) (axis j) (axis k)).add
    ((linear_heat (axis k)).scale (-2 * delta i j))
  refine ⟨_,ha.congr (fun _ => rfl) ?_⟩
  intro v
  simp only [correction,hermite,cubic,cubicTrace,heat,Expansion.C,stress,axes]
  simp only [inner_axis]
  ring

/-- Cubic streaming moment of the traceless stress. -/
theorem action_stress (hc : Convergence e F h q) (hf : Family e F C) (hU : 0 ≤ U)
    (hs : Korn.Kernel ψ) (i j k : Fin 3) :
    (∫ z, probe volume h ψ (transportTest (stress (axis i) (axis j)) k) z ∂slab U) =
      (1/2:ℝ) * (delta j k * tested (velocity h) ψ U i + delta i k * tested (velocity h) ψ U j -
        2/3 * delta i j * tested (velocity h) ψ U k) := by
  obtain ⟨f,ha⟩ := inverse i j k
  have hm := (hc.phase U hU).limit
  have ht := (temperate_coord k).mul (temperate_stress (axis i) (axis j))
  have hg := correction_growth i j k
  have he := range_zero hc hf hU hs ha (memLp_sqrtM_mul (ht.sub hg))
  rw [← correction_action hm hs i j k]
  exact sub_eq_zero.mp ((action_sub hm hs ht hg).symm.trans he)

end BoltzmannBlowup.Fluid.LerayEntropy.Leading
