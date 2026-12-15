module

public import BoltzmannBlowup.Fluid.GainCompact.Kernel

/-!
# Square of the angular average of a translated difference

In Remark 4 after `sec:conclude`, duality tests the gain against
translated differences of bounded functions. The squared L² norm
of their angular average with a relative speed cutoff equals a
pairing with a convolution. Continuity of the translated kernel
then gives a uniform small bound.
The main declarations are `square_identity` and `translated_square`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.GainCompact

open Energy

variable {h : Vel → ℝ} {A : ℝ}

/-- Measurability of the angular average with a relative speed cutoff. -/
theorem measurable_limited (D : ℝ) (hm : Measurable h) : Measurable (limited D h) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (measurable_angle hm)
    measurable_const

/-- The angular average is integrable on pairs with bounded relative speed. -/
theorem integrable_limited (D : ℝ) (hi : Integrable h) :
    Integrable (limited D h) (volume.prod volume) := by
  let C := (closedBall (0 : Vel) D).indicator (fun _ => (1 : ℝ))
  have hc : Integrable C :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hp := (measurePreserving_prod_sub (volume : Measure Vel) (volume : Measure Vel)).comp
    (after_preserving.comp
      (measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering))
  have hj := (hp.integrable_comp_of_integrable (hi.mul_prod hc)).integral_prod_left
  refine hj.congr (ae_of_all _ fun q => ?_)
  change (∫ σ, h (afterPair (q.1,q.2,σ)).1 *
    C ((afterPair (q.1,q.2,σ)).2 - (afterPair (q.1,q.2,σ)).1) ∂scattering) = _
  have he (p : Vel × CollisionSpace) :
      ‖(afterPair p).2 - (afterPair p).1‖ = ‖p.1 - p.2.1‖ := by
    rw [norm_sub_rev, relative_norm]
  by_cases hq : ‖q.1 - q.2‖ ≤ D
  · simp only [C, Set.indicator, mem_closedBall, dist_zero_right, he, ite_eq_left hq, mul_one,
      limited]
    rfl
  · simp only [C, Set.indicator, mem_closedBall, dist_zero_right, he, ite_eq_right hq, mul_zero,
      limited, integral_zero]

/-- Invariance of the cutoff average under a second collision. -/
theorem limited_after (D : ℝ) (h : Vel → ℝ) (p : Vel × CollisionSpace) :
    limited D h (afterPair p) = limited D h (beforePair p) := by
  simp only [limited, angle_after, relative_norm, beforePair]
  rfl

/-- Evaluate the square by moving one angular average to the other factor. -/
theorem square_identity (D : ℝ) (hm : Measurable h) (hi : Integrable h) (hb : ∀ v, |h v| ≤ A) :
    (∫ q, limited D h q ^ 2 ∂volume.prod volume) =
      ∫ v, (∫ w, limited D h (v,w)) * h v := by
  obtain ⟨_,he⟩ := exchange (measurable_limited D hm) (integrable_limited D hi) hm hb
  have hj : Integrable (fun q => limited D h q * h q.1) (volume.prod volume) :=
    (integrable_limited D hi).mul_bdd (hm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun q => hb _)
  have hk : Measurable (fun q : Vel × Vel => limited D h q * h q.1) :=
    (measurable_limited D hm).mul (hm.comp measurable_fst)
  calc
    _ = ∫ q, limited D h q * angle h q ∂volume.prod volume := by
      apply integral_congr_ae
      refine ae_of_all _ fun q => ?_
      by_cases hq : ‖q.1 - q.2‖ ≤ D <;> simp [limited, hq, sq]
    _ = ∫ p, limited D h (afterPair p) * h p.1 ∂collisionVolume := he.symm
    _ = ∫ q, limited D h q * h q.1 ∂volume.prod volume := by
      simp_rw [limited_after]
      exact preserved_integral before_preserving hk
    _ = _ := by
      rw [integral_prod _ hj]
      exact integral_congr_ae (ae_of_all _ fun v => integral_mul_const (h v)
        (fun w => limited D h (v,w)))

/-- A uniform bound on the convolution controls the full squared norm. -/
theorem square_le (D : ℝ) (hm : Measurable h) (hi : Integrable h)
    (hb : ∀ v, |h v| ≤ A) {δ : ℝ} (hs : ∀ v, |∫ w, limited D h (v,w)| ≤ δ) :
    SquareBound (volume.prod volume) (limited D h) (δ * ∫ v, |h v|) := by
  have hu := integrable_limited D hi
  have hj := hu.mul_bdd (measurable_angle hm).aestronglyMeasurable
    (c := A) (ae_of_all _ fun q => angle_bound hb q)
  refine ⟨measurable_limited D hm, hj.congr ?_, ?_⟩
  · refine ae_of_all _ fun q => ?_
    by_cases hq : ‖q.1 - q.2‖ ≤ D <;> simp [limited, hq, sq]
  rw [square_identity D hm hi hb, ← integral_const_mul]
  apply integral_mono _ (hi.abs.const_mul δ)
  · intro v
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hs v) (abs_nonneg _)))
  · exact hu.integral_prod_left.mul_bdd hm.aestronglyMeasurable (c := A)
      (ae_of_all _ fun v => hb v)

/-- Uniform smallness of the squared angular average on the translated
difference of any bounded test of bounded absolute mass. -/
theorem translated_square (D L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : Vel), ∀ u : Vel → ℝ, Measurable u → Integrable u →
      (∀ v, |u v| ≤ 1) → (∫ v, |u v|) ≤ L →
      SquareBound (volume.prod volume) (limited D (fun v => u (v - a) - u v))
        (δ * (L + L)) := by
  filter_upwards [test_translate (kernel_ac D) hδ] with a ha u hm hi hb hu
  let h (v : Vel) := u (v - a) - u v
  have mh : Measurable h := by unfold h; fun_prop
  have ih : Integrable h := (hi.comp_sub_right _).sub hi
  have bh (v : Vel) : |h v| ≤ 1 + 1 :=
    (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  have hs (v : Vel) : |∫ w, limited D h (v,w)| ≤ δ := by
    rw [limited_integral D mh bh]
    simpa only [h, add_sub_assoc] using
      ha (fun z => u (v + z)) (by fun_prop) (fun _ => hb _)
  refine (square_le D mh ih bh hs).widen (mul_le_mul_of_nonneg_left ?_ hδ.le)
  refine (integral_mono ih.abs ((hi.abs.comp_sub_right a).add hi.abs)
    (fun v => abs_sub _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.abs.comp_sub_right a) hi.abs,
    integral_sub_right_eq_self (fun v => |u v|)]
  exact add_le_add hu hu

end BoltzmannBlowup.Fluid.GainCompact
