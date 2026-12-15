module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveClip

/-!
# A contact inequality for velocity collisions

For the positivity assertion in §2 (`sec:regular`, `eq:approx`), the
collision source at the projection is nonnegative wherever the original
fluctuation violates the obstacle. The difference of the two sources
is controlled in velocity L². `velocity_reaction` combines the two
statements without differentiating the projection.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace Positive

/-- Collision source on one velocity slice. -/
def rhs (ε : ℝ) (f : Vel → ℝ) (v : Vel) :=
  (2 / ε^2) * Γ sqrtM f v + ε⁻¹ * Γ f f v

/-- Growth constant in the defect estimate for squared slice bound B. -/
def growth (ε B : ℝ) : ℝ := 1 + 2 * ((2/ε^2)^2 * 8 + (ε⁻¹)^2 * 16 * B)

variable {ε B : ℝ} {f g : Vel → ℝ}

private theorem expansion (ε : ℝ) (hf : SquareBound volume f B) :
    ∀ᵐ v, Γ (fun u => sqrtM u + ε * f u) (fun u => sqrtM u + ε * f u) v =
      ε^2 * Γ f f v + 2 * ε * Γ sqrtM f v := by
  filter_upwards [integrable_term hf hf,integrable_term unit_sqrtM hf] with v hi hj
  rw [Γ,Γ,Γ,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [gammaTerm,QplusTerm]
  linear_combination sqrtM p.1 * sqrtM_pair v p

/-- At the boundary of admissibility the clipped source has no loss and
the gain is nonnegative. -/
theorem contact (hε : 0 < ε) (hf : SquareBound volume f B) :
    ∀ᵐ v, fault ε v (f v) * rhs ε (clipped ε f) v ≤ 0 := by
  let g := clipped ε f
  filter_upwards [expansion ε (clip_bound hε hf)] with v hv
  by_cases h : lower ε v ≤ f v
  · rw [(fault_zero ε v _).mpr h,zero_mul]
  have hz : sqrtM v + ε * g v = 0 := clip_contact hε v _ (lt_of_not_ge h)
  have hn : 0 ≤ Γ (fun u => sqrtM u + ε * g u) (fun u => sqrtM u + ε * g u) v := by
    refine integral_nonneg fun p => ?_
    rw [gammaTerm_self,hz,zero_mul,sub_zero]
    exact mul_nonneg (sqrtM_pos _).le (mul_nonneg (clip_nonneg hε _ _) (clip_nonneg hε _ _))
  refine mul_nonpos_of_nonpos_of_nonneg (fault_nonpos _ _ _) ?_
  rw [show rhs ε g v =
      (Γ (fun u => sqrtM u + ε * g u) (fun u => sqrtM u + ε * g u) v) / ε^3 by
    rw [hv,rhs]
    field_simp
    ring]
  exact div_nonneg hn (by positivity)

private theorem diff {p q : Vel → ℝ} {A C : ℝ}
    (hp : SquareBound volume p A) (hq : SquareBound volume q C) :
    SquareBound volume (p-q) (gap p q) :=
  SquareBound.of_int (hp.meas.sub hq.meas) (hp.sub hq).int

private theorem difference (ε : ℝ) (hf : SquareBound volume f B)
    (hg : SquareBound volume g B) :
    SquareBound volume (rhs ε f - rhs ε g) ((growth ε B - 1) * gap f g) := by
  have h₁ := gap_bound unit_sqrtM hf unit_sqrtM hg
  have h₀ : gap sqrtM sqrtM = 0 := by simp [gap]
  rw [h₀,zero_mul,zero_add,one_mul] at h₁
  have hl := (diff (unit_sqrtM.gamma hf) (unit_sqrtM.gamma hg)).widen h₁
  have hq := (diff (hf.gamma hf) (hg.gamma hg)).widen (gap_bound hf hf hg hg)
  have hs := (hl.scale (2/ε^2)).add (hq.scale ε⁻¹)
  convert hs using 1
  · funext v
    simp only [rhs,Pi.sub_apply]
    ring
  · unfold growth
    ring

private theorem rhs_bound (ε : ℝ) (hf : SquareBound volume f B) :
    SquareBound volume (rhs ε f)
      (2 * ((2/ε^2)^2 * (4 * (1 * B)) + (ε⁻¹)^2 * (4 * (B * B)))) :=
  ((unit_sqrtM.gamma hf).scale _).add ((hf.gamma hf).scale _)

/-- The rate of production of the squared negative part is at most a
constant times its current squared norm. -/
theorem velocity_reaction (hε : 0 < ε) (hf : SquareBound volume f B) :
    2 * (∫ v, fault ε v (f v) * rhs ε f v) ≤ growth ε B * gap f (clipped ε f) := by
  let g := clipped ε f
  have hg := clip_bound hε hf
  have hw := diff hf hg
  have hd := difference ε hf hg
  have hb : (∫ v, fault ε v (f v) * rhs ε f v) ≤
      ∫ v, (f-g) v * (rhs ε f - rhs ε g) v := by
    refine integral_mono_ae (hw.mul (rhs_bound ε hf)) (hw.mul hd) ?_
    filter_upwards [contact hε hf] with v hv
    change fault ε v (f v) * rhs ε f v ≤
      fault ε v (f v) * (rhs ε f v - rhs ε (clipped ε f) v)
    rw [mul_sub]
    linarith only [hv]
  exact ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans
    (hw.pair hd)).trans_eq (by ring)

end Positive

end BoltzmannBlowup.Fluid.H2
