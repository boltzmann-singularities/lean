module

public import BoltzmannBlowup.Spatial.AxisDerivative
public import BoltzmannBlowup.MainTheorem

/-!
# Local Hölder loss for the spatial Hessian

Remark 2, `rem:sobolev`, after (1.4). The two witnesses from §2.8 on the
first axis give points in a three-dimensional ball. Evaluation on two
copies of the first unit vector bounds the scalar second derivative
increment by the operator norm of the spatial Hessian increment.

Main declarations `FocusingSolution.spatial_holder_unbounded` and
`focused_constant_spatial_holder`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace BoltzmannBlowup

/-- The first-axis obstruction forces unbounded spatial Hölder quotients
of the full second Fréchet derivative at velocity zero. -/
theorem FocusingSolution.spatial_holder_unbounded {k : Kernel} {d : ℝ} {f : Gas}
    (hf : FocusingSolution k d f) (hholder : HolderBreakdown f) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ x y : Vel, ‖x‖ < δ ∧ ‖y‖ < δ ∧ x ≠ y ∧
        M < ‖iteratedFDeriv ℝ 2 (fun z : Vel => f t z 0) x -
          iteratedFDeriv ℝ 2 (fun z : Vel => f t z 0) y‖ / ‖x - y‖ ^ (3 / 4 : ℝ) := by
  intro δ hδ M
  obtain ⟨t, ht, ht₀, r, s, hr, hs, hrs, h⟩ := hholder δ hδ M
  have hp : ContDiff ℝ ∞ (fun z : Vel => (z, (0 : Vel))) := contDiff_id.prodMk contDiff_const
  have hsm : ContDiff ℝ ∞ (fun z : Vel => f t z 0) :=
    (phase_slice_smooth hf.smooth (show t ∈ Ico (0 : ℝ) 1 from ⟨ht₀.le, ht.2⟩)).comp hp
  let x : ℝ → Vel := fun a => EuclideanSpace.single (0 : Fin 3) a
  have hx (a : ℝ) : ‖x a‖ = |a| := by
    simp only [x, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
  have hdist : ‖x s - x r‖ = |s - r| := by
    simp only [x, EuclideanSpace.single, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
  let D := iteratedFDeriv ℝ 2 (fun z : Vel => f t z 0)
  let e : Fin 2 → Vel := fun _ => x 1
  have hprod : ∏ i : Fin 2, ‖e i‖ = 1 :=
    Finset.prod_eq_one fun _ _ => (hx 1).trans abs_one
  have hD : |iteratedDeriv 2 (firstAxisTrace f t) s - iteratedDeriv 2 (firstAxisTrace f t) r| ≤
      ‖D (x s) - D (x r)‖ := by
    rw [iteratedDeriv_firstAxisTrace (f := f) (t := t) hsm 2 s,
      iteratedDeriv_firstAxisTrace (f := f) (t := t) hsm 2 r]
    have hb := (D (x s) - D (x r)).le_opNorm e
    rw [Real.norm_eq_abs, hprod, mul_one] at hb
    exact hb
  refine ⟨t, ht, ht₀, x s, x r, (hx s).trans_lt hs, (hx r).trans_lt hr, ?_, ?_⟩
  · intro he
    rw [he, sub_self, norm_zero] at hdist
    exact (abs_pos.mpr (sub_ne_zero.mpr hrs.ne')).ne hdist
  · rw [hdist]
    exact h.trans_le (div_le_div_of_nonneg_right hD (Real.rpow_nonneg (abs_nonneg _) _))

/-- For the constant kernel, every spatial ball about zero has unbounded
local C^(2,3/4) seminorm along positive times approaching one from below. -/
theorem focused_constant_spatial_holder {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ x y : Vel, ‖x‖ < δ ∧ ‖y‖ < δ ∧ x ≠ y ∧
        M < ‖iteratedFDeriv ℝ 2 (fun z : Vel => focused Kernel.constant d t z 0) x -
          iteratedFDeriv ℝ 2 (fun z : Vel => focused Kernel.constant d t z 0) y‖ /
            ‖x - y‖ ^ (3 / 4 : ℝ) :=
  (focused_solution Kernel.constant hd hs).spatial_holder_unbounded (constant_kernel_blowup hd hs).1

end BoltzmannBlowup
