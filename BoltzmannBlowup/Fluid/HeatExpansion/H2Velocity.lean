module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Core

/-!
# A closedness lemma for velocity collisions

In §2 (`sec:regular`, `eq:approx`) the velocity collision bound holds
for arbitrary measurable representatives in L². For such inputs absolute
integrability of the partner integral is only asserted almost everywhere.
`velocity_closed` identifies strong L² limits of collisions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

variable {f g u w : Vel → ℝ} {A B : ℝ}

/-- Almost-everywhere absolute convergence of the collision integral
under velocity L² hypotheses alone. -/
theorem integrable_term (hf : SquareBound volume f A) (hg : SquareBound volume g B) :
    ∀ᵐ v, Integrable (gammaTerm f g v) collisionMeasure := by
  have hj := hf.difference hg
  filter_upwards [hj.int.prod_right_ae] with v hv
  have hm := hj.meas.comp (show Measurable (fun p : CollisionSpace => (v,p)) by fun_prop)
  exact unit_partner.mul (SquareBound.of_int hm hv)

/-- The square of the velocity L² distance. -/
def gap (u w : Vel → ℝ) := ∫ v, (u v - w v) ^ 2

private theorem subtract_square (hf : SquareBound volume f A) (hg : SquareBound volume g B) :
    SquareBound volume (f-g) (gap f g) :=
  SquareBound.of_int (hf.meas.sub hg.meas) (hf.sub hg).int

private theorem sum_square (hf : SquareBound volume f A) (hg : SquareBound volume g B) :
    SquareBound volume f (2 * (gap f g + B)) := by
  have hs : SquareBound volume (f-g+g) (2 * (gap f g + B)) :=
    (subtract_square hf hg).add hg
  rwa [sub_add_cancel] at hs

/-- A velocity L² bound for the difference of two collisions. -/
theorem gap_bound {D E : ℝ} (hf : SquareBound volume f A) (hg : SquareBound volume g B)
    (hu : SquareBound volume u D) (hw : SquareBound volume w E) :
    gap (Γ f g) (Γ u w) ≤ 8 * (gap f u * B + D * gap g w) := by
  have h₁ := subtract_square hf hu
  have h₂ := subtract_square hg hw
  have he : Γ f g - Γ u w =ᵐ[volume] Γ (f-u) g + Γ u (g-w) := by
    filter_upwards [integrable_term hf hg,integrable_term hu hw,
      integrable_term h₁ hg,integrable_term hu h₂] with v ha hb hc hd
    simp only [Pi.sub_apply,Pi.add_apply,Γ]
    rw [← integral_sub ha hb,← integral_add hc hd]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [gammaTerm,QplusTerm,Pi.sub_apply]
    ring
  have hi := integral_congr_ae (he.mono fun v hv => congrArg (fun r : ℝ => r ^ 2) hv)
  refine hi.trans_le ?_
  exact ((h₁.gamma hg).add (hu.gamma h₂)).le.trans_eq (by ring)

private theorem triangle {s : Vel → ℝ} {C : ℝ} (hf : SquareBound volume f A)
    (hg : SquareBound volume g B) (hs : SquareBound volume s C) :
    gap f g ≤ 2 * (gap s g + gap s f) := by
  have hb : SquareBound volume (s-g-(s-f)) (2 * (gap s g + gap s f)) :=
    (subtract_square hs hg).sub (subtract_square hs hf)
  rw [show s-g-(s-f) = f-g by abel] at hb
  exact hb.le

/-- The velocity integral gives the strong L² limit of the collisions. -/
theorem velocity_closed {F G : ℕ → Vel → ℝ} {s : Vel → ℝ} {C : ℝ}
    (hF : ∀ n, Mode (F n)) (hG : ∀ n, Mode (G n))
    (hu : SquareBound volume u A) (hw : SquareBound volume w B)
    (hs : SquareBound volume s C)
    (tu : Tendsto (fun n => gap (F n) u) atTop (𝓝 0))
    (tw : Tendsto (fun n => gap (G n) w) atTop (𝓝 0))
    (ts : Tendsto (fun n => gap (Γ (F n) (G n)) s) atTop (𝓝 0)) :
    Γ u w =ᵐ[volume] s := by
  have ht : Tendsto (fun n => 2 * (gap (Γ (F n) (G n)) s +
      8 * (gap (F n) u * (2 * (gap (G n) w + B)) + A * gap (G n) w))) atTop (𝓝 0) := by
    have h₁ := tu.mul ((tw.add_const B).const_mul 2)
    simpa only [zero_mul,mul_zero,zero_add] using
      (ts.add ((h₁.add (tw.const_mul A)).const_mul 8)).const_mul 2
  have h₀ : gap (Γ u w) s ≤ 0 := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n => ?_
    have hf := (hF n).square
    have hg := (hG n).square
    exact (triangle (hu.gamma hw) hs (hf.gamma hg)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (gap_bound hf (sum_square hg hw) hu hw)) (by norm_num))
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((hu.gamma hw).sub hs).int).mp
    (le_antisymm h₀ (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [he] with v hv
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)

end BoltzmannBlowup.Fluid.H2
