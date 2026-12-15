module

public import BoltzmannBlowup.Fluid.UniformPerturb.Terms
public import BoltzmannBlowup.Fluid.Mild.Split

/-!
# Uniform derivative bound for the remainder

For the spatial difference of the remainder in `eq:remainder`,
the constant in the threshold estimate depends only on the common
bounds on the two collision terms. Keeping its explicit value gives
the last estimate of `eq:control` with the family quantifier.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}

/-- Explicit dependence of the spatial increment of the remainder on
the source constants, valid also at the exceptional time. -/
theorem remainder_increment {J K c δ : ℝ} {d : Bool} {g : Gas}
    (hT : 0 ≤ T) (h : RemainderData ε T U D J K g H F)
    (hf : Perturbation ε T U B c δ d g H F) (t : ℝ) (ht : t ∈ Icc 0 U) (x y v : Vel) :
    |remainder ε T g H F t x v - remainder ε T g H F t y v| ≤
      2 * D * clock T (2 * remainderRate ε J K) U * tail v * ‖y-x‖ := by
  let R := remainder ε T g H F
  let S := remainderSource ε T g H F
  let z := y-x
  have hD := zero_lt_one.trans_le h.one
  have hJ := h.solution.pos
  have hK := h.background.pos
  have hk : 0 ≤ remainderRate ε J K := by unfold remainderRate; positivity
  have h₀ (w u : Vel) : R 0 w u = 0 := Initial.zero hf.initial w u
  have he : Evolution ε U R S := ⟨hf.remainder_integrable, fun s hs w u => by
    rw [h₀,zero_add]; exact hf.remainder_eq s hs w u⟩
  have hw : FlightWeight ε U 1 (fun _ _ => tail) :=
    ⟨zero_lt_one, fun _ _ _ u => (tail_pos u).le, fun _ _ _ _ _ _ => by simp⟩
  have hc : Perturb.Comparison ε T U (D*‖z‖) (remainderRate ε J K)
      (fun _ _ => tail) (inc z R) (inc z S) := by
    refine ⟨(he.shift z).integrable,(he.shift z).mild,fun w u => ?_,?_⟩
    · rw [inc,h₀,h₀,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (tail_pos _).le
    intro s hs w b hb hv u
    exact h.difference hs (by rw [add_sub_cancel_left]; exact hb) (hv u)
  have hb : Control U (fun _ _ => tail) (inc z R) (D+D) := by
    intro s hs w u
    rw [inc,add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.value _ hs _ _) (h.value _ hs _ _))
  have h' := hc.bound hT (by positivity) hk hw ⟨_,by positivity,hb⟩ t ht x v
  rw [inc,show x + z = y by unfold z; abel] at h'
  exact h'.trans_eq (by unfold z; ring)

/-- The derivative bound for the remainder is uniform in both the pulse and
the gas. No differentiability assumption is needed for the increment estimate. -/
theorem Family.remainder_gradient (h : Family ε T U B D G)
    (hk : Perturb.Kernel ε T U C) (hA : B ≤ A) :
    ∃ K > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F → SpatialBound ε T U B A F →
      ∀ t ∈ Icc 0 U, ∀ x v,
        ‖fderiv ℝ (fun y => Mild.remainder ε T (G a) H F t y v) x‖ ≤ K * tail v := by
  obtain ⟨L,J,K,hh⟩ := h.remainder hk hA
  let M := 2 * L * clock T (2 * remainderRate ε J K) U
  have hp : 0 < |M|+1 := by positivity
  refine ⟨_,hp,?_⟩
  intro a H F hm hs t ht x v
  have hr := hh hm hs
  obtain ⟨_,_,_,_,_,_,_,hf⟩ := hm
  refine norm_fderiv_le_of_lip' ℝ (mul_nonneg hp.le (tail_pos _).le) ?_
  refine .of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact (remainder_increment h.focus.le hr hf t ht x y v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)) (tail_pos v).le) (norm_nonneg _))

end BoltzmannBlowup.Fluid.UniformPerturb
