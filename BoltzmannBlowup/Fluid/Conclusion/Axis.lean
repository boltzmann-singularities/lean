module

public import BoltzmannBlowup.Fluid.Statement
public import BoltzmannBlowup.Spatial.MVT

/-!
# Derivative tests along the first spatial axis

We reuse the exact difference formula on the first coordinate line
for `eq:diff`. A uniform bound for the gas and a local bound on the
third derivative would control the second derivative on a smaller
neighbourhood. This argument does not require any control of the
first derivative at the endpoint.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {T : ℝ} {F : Gas}

/-- The scalar trace of the zero-velocity slice. -/
def axisSlice (F : Gas) (t r : ℝ) : ℝ := F t (r • axis 0) 0

/-- A central difference at the origin detects an actual second derivative. -/
theorem central_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {h : ℝ} (hh : 0 < h) :
    ∃ r : ℝ, |r| ≤ h ∧ f h + f (-h) - 2 * f 0 = h^2 * iteratedDeriv 2 f r := by
  obtain ⟨r,hr,he⟩ := axisDelta_mvt hh 2 hf (-h)
  refine ⟨r,abs_le.mpr ⟨hr.1,hr.2.trans (by push_cast; linarith)⟩,?_⟩
  rw [← he]
  simp only [axisDelta,neg_add_cancel,zero_add]
  ring

private theorem second_at_some_point {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) {h : ℝ} (hh : 0 < h) :
    ∃ r : ℝ, |r| ≤ h ∧ |iteratedDeriv 2 f r| ≤ 4 * B / h^2 := by
  obtain ⟨r,hr,he⟩ := central_derivative hf hh
  refine ⟨r,hr,(le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm,← abs_of_pos (pow_pos hh 2),← abs_mul,← he]
  exact abs_le.mpr ⟨by linarith only [abs_le.mp (hb h),abs_le.mp (hb (-h)),abs_le.mp (hb 0)],
    by linarith only [abs_le.mp (hb h),abs_le.mp (hb (-h)),abs_le.mp (hb 0)]⟩

/-- Local unboundedness of the second derivative implies breakdown at order three. -/
theorem AxisUnbounded.third (hu : AxisUnbounded 2 T F)
    (hs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (axisSlice F t))
    {B : ℝ} (hb : ∀ t ∈ Ioo 0 T, ∀ r, |axisSlice F t r| ≤ B) : AxisUnbounded 3 T F := by
  intro η hη L
  by_contra! he
  obtain ⟨t,ht,ht₀,r,hr,hf⟩ := hu (η/2) (half_pos hη) (4*B / (η/2)^2 + |L| * η)
  have ht' : t ∈ Ioo 0 T := ⟨ht₀,ht.2⟩
  obtain ⟨s,hs',hp⟩ := second_at_some_point (hs _ ht') (hb _ ht') (half_pos hη)
  have hd := (hs _ ht').differentiable_iteratedDeriv 2
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (2:ℕ)))
  have hl : ∀ x ∈ Ioo (-η) η, ‖deriv (iteratedDeriv 2 (axisSlice F t)) x‖ ≤ |L| := by
    intro x hx
    rw [Real.norm_eq_abs,← iteratedDeriv_succ]
    exact (he t ⟨by linarith only [ht.1,hη],ht.2⟩ ht₀ x (abs_lt.mpr hx)).trans (le_abs_self _)
  have hd' := (convex_Ioo (-η) η).norm_image_sub_le_of_norm_deriv_le (fun x _ => hd x) hl
    (show s ∈ Ioo (-η) η from abs_lt.mp (hs'.trans_lt (half_lt_self hη)))
    (show r ∈ Ioo (-η) η from abs_lt.mp (hr.trans (half_lt_self hη)))
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hd'
  have hw := (abs_sub _ _).trans (show |r|+|s| ≤ η by linarith only [hr,hs'])
  refine hf.not_ge ?_
  change |iteratedDeriv 2 (axisSlice F t) r| ≤ _
  have hq := hd'.trans (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hp, abs_le.mp hq],
    by linarith only [abs_le.mp hp, abs_le.mp hq]⟩

end BoltzmannBlowup.Fluid
