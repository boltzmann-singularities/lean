module

public import BoltzmannSoft.Regularity.Difference
public import BoltzmannSoft.Phase.Euclidean
public import BoltzmannSoft.Phase.Dyadic

/-!
# Integration by parts for finite differences in phase space

Theorem 1, `theo:main`, §2.4. Under integration the adjoint of a
difference with step h is the difference with step −h. The identity
`paired_energy` therefore requires an L² density but no integrable
derivatives. It keeps the undifferentiated density in one factor for
use with the weighted mass estimate (`eq:sup`, (2.7)).
-/

@[expose] public section
noncomputable section

open MeasureTheory
open BoltzmannSoft.Regular

namespace BoltzmannSoft.PhaseDifference

variable {F G : Phase → ℝ}

/-- Differences preserve L². -/
theorem diff_memLp (hf : MemLp F 2 (volume.prod volume)) (l : List Phase) :
    MemLp (diff F l) 2 (volume.prod volume) := by
  induction l with
  | nil => exact hf
  | cons h l ih =>
    exact (ih.comp_measurePreserving (measurePreserving_add_right (volume.prod volume) h)).sub ih

private theorem single_pair (hf : MemLp F 2 (volume.prod volume))
    (hg : MemLp G 2 (volume.prod volume)) (h : Phase) :
    (∫ z, (F (z+h) - F z) * G z ∂volume.prod volume) =
      ∫ z, F z * (G (z + -h) - G z) ∂volume.prod volume := by
  have ha : Integrable (fun z => F (z+h) * G z) (volume.prod volume) :=
    (hf.comp_measurePreserving (measurePreserving_add_right (volume.prod volume) h)).integrable_mul hg
  have hb : Integrable (fun z => F z * G (z + -h)) (volume.prod volume) :=
    hf.integrable_mul (hg.comp_measurePreserving (measurePreserving_add_right (volume.prod volume) (-h)))
  have hc : Integrable (fun z => F z * G z) (volume.prod volume) := hf.integrable_mul hg
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub ha hc, integral_sub hb hc]
  congr 1
  simpa only [add_neg_cancel_right] using
    (integral_add_right_eq_self (μ := volume.prod volume) (fun z => F z * G (z + -h)) h)

/-- The discrete adjoint relation for repeated directional increments. -/
theorem repeated_pair (hf : MemLp F 2 (volume.prod volume))
    (hg : MemLp G 2 (volume.prod volume)) (h : Phase) (j : ℕ) :
    (∫ z, diff F (List.replicate j h) z * G z ∂volume.prod volume) =
      ∫ z, F z * diff G (List.replicate j (-h)) z ∂volume.prod volume := by
  induction j generalizing G with
  | zero => rfl
  | succ j ih =>
    have hG : MemLp (fun w => G (w + -h) - G w) 2 (volume.prod volume) :=
      (hg.comp_measurePreserving (measurePreserving_add_right (volume.prod volume) (-h))).sub hg
    rw [List.replicate_succ, List.replicate_succ]
    refine (single_pair (diff_memLp hf (List.replicate j h)) hg h).trans ?_
    simpa only [diff_cons] using ih hG

private theorem diff_append (F : Phase → ℝ) (l m : List Phase) :
    diff (diff F m) l = diff F (l ++ m) := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    funext z
    simp only [List.cons_append, diff, ih]

/-- Five backwards differences followed by five forwards differences. -/
def pairedSteps (h : Phase) : List Phase := List.replicate 5 (-h) ++ List.replicate 5 h

/-- The Euclidean Fourier increment is the complexification of a real phase difference. -/
theorem increment_phase_eq (g : Phase → ℝ) (e : EuclideanPhase)
    (h : ℝ) (j : ℕ) (z : EuclideanPhase) :
    increment (fun x : EuclideanPhase => (g x.ofLp : ℂ)) (h • e) j z =
      (diff g (List.replicate j (h • e.ofLp)) z.ofLp : ℂ) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    simp only [increment, List.replicate_succ, diff, ih, WithLp.ofLp_add,
      WithLp.ofLp_smul, Complex.ofReal_sub]

/-- Switching from the Hilbert product to the product of Lebesgue measures. -/
theorem integral_ofLp (g : Phase → ℝ) :
    (∫ z : EuclideanPhase, g z.ofLp) = ∫ x, g x ∂volume.prod volume :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Vel Vel).integral_comp' g

/-- Moving five differences onto the second factor expresses the energy
as an integral of the undifferentiated density times ten differences. -/
theorem paired_energy (hf : MemLp F 2 (volume.prod volume)) (e : EuclideanPhase) (h : ℝ) :
    (∫ z : EuclideanPhase, ‖increment (fun x => (F x.ofLp : ℂ)) (h • e) 5 z‖ ^ 2) =
      ∫ z, F z * diff F (pairedSteps (h • e.ofLp)) z ∂volume.prod volume := by
  let a := h • e.ofLp
  let l := List.replicate 5 a
  simp only [increment_phase_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [sq]
  refine (integral_ofLp (fun z => diff F l z * diff F l z)).trans ?_
  simpa only [pairedSteps, diff_append, a, l] using repeated_pair hf (diff_memLp hf l) a 5

end BoltzmannSoft.PhaseDifference
