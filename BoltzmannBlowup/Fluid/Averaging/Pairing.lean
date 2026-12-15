module

public import BoltzmannBlowup.Fluid.Averaging.Packet

/-!
# Pairing the averaging operator with its adjoint

For Remark 4 of `sec:conclude`, translate the integration point along the
first flight. The product of two test values becomes a correlation
against the displacement kernel. In particular the estimate is uniform
in the time scaling, which only enters the argument of a bounded test.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Averaging

variable {w : ST → ℝ} {B : ℝ}

private def pairAt (e : ℝ) (w : ST → ℝ) (z : ST) (p : Pair) : ℝ :=
  w (z - travel e p.2.1 p.1) * w (z - travel e p.2.2 p.1)

private def correlation (e : ℝ) (w : ST → ℝ) (z : ST) (p : Pair) : ℝ :=
  w z * w (z + scale e (displacement p))

private theorem pairAt_integrable (hw : Packet volume B w) (e h R : ℝ) :
    Integrable (Function.uncurry (pairAt e w)) (volume.prod (pairs h R)) := by
  have hp := hw.shifts (pairs h R) (d := fun p => travel e p.2.1 p.1) (by unfold travel; fun_prop)
  exact (hp.mul (f := fun p => w (p.1 - travel e p.2.2.2 p.2.1))
    (hw.measurable.comp (by unfold travel; fun_prop)) (fun _ => hw.bound _)).integrable

private theorem correlation_integrable (hw : Packet volume B w) (e h R : ℝ) :
    Integrable (Function.uncurry (correlation e w)) (volume.prod (pairs h R)) := by
  have hp : Packet (volume.prod (pairs h R)) B (fun p : ST × Pair => w p.1) := by
    simpa only [sub_zero] using hw.shifts (pairs h R)
      (d := fun _ => (0 : ST)) measurable_const
  exact (hp.mul (f := fun p => w (p.1 + scale e (displacement p.2)))
    (hw.measurable.comp (by unfold scale displacement; fun_prop)) (fun _ => hw.bound _)).integrable

private theorem pairAt_translate (e : ℝ) (w : ST → ℝ) (p : Pair) :
    (∫ z, pairAt e w z p) = ∫ z, correlation e w z p := by
  rw [← integral_add_right_eq_self (fun z => pairAt e w z p) (travel e p.2.1 p.1)]
  simp only [pairAt, correlation, add_sub_cancel_right, add_sub_assoc, travel_sub]

private theorem pairAt_square (hw : Packet volume B w) (e h R : ℝ) (z : ST) :
    (∫ p, pairAt e w z p ∂pairs h R) = ∫ v, adjoint e h w (z, v) ^ 2 ∂BV R := by
  have hn := (abs_nonneg _).trans (hw.bound z)
  have hp : Packet (pairs h R) (B * B) (pairAt e w z) := by
    refine .finite ?_ (fun p => ?_)
    · exact (hw.measurable.comp
        (show Measurable (fun p : Pair => z - travel e p.2.1 p.1) by unfold travel; fun_prop)).mul
        (hw.measurable.comp
          (show Measurable (fun p : Pair => z - travel e p.2.2 p.1) by unfold travel; fun_prop))
    rw [pairAt, abs_mul]
    exact mul_le_mul (hw.bound _) (hw.bound _) (abs_nonneg _) hn
  rw [integral_prod _ hp.integrable]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  rw [sq]
  exact integral_prod_mul (fun s => w (z - travel e s v)) (fun s => w (z - travel e s v))

private theorem kernel_pair (hw : Packet volume B w) (e h R : ℝ) (z : ST) :
    (∫ p, correlation e w z p ∂pairs h R) =
      w z * ∫ y, w (z + scale e y) ∂kernel h R := by
  have hm : Measurable (fun y => w (z + scale e y)) :=
    hw.measurable.comp (by unfold scale; fun_prop)
  rw [kernel, integral_map displacement_continuous.measurable.aemeasurable
    hm.aestronglyMeasurable]
  exact integral_const_mul _ _

/-- The squared adjoint norm is a space-time correlation with the paired-flight kernel. -/
theorem Packet.adjoint_square (hw : Packet volume B w) (e h R : ℝ) :
    (∫ p, Averaging.adjoint e h w p ^ 2 ∂volume.prod (BV R)) =
      ∫ z, w z * ∫ y, w (z + scale e y) ∂kernel h R := by
  rw [integral_prod _ (hw.adjoint e h R).square]
  simp_rw [← pairAt_square hw, ← kernel_pair hw]
  rw [integral_integral_swap (f := pairAt e w) (pairAt_integrable hw e h R),
    integral_integral_swap (f := correlation e w) (correlation_integrable hw e h R)]
  exact integral_congr_ae (.of_forall (pairAt_translate e w))

private theorem kernel_test (hw : Packet volume 1 w) {e h R : ℝ} {a : ST} {δ : ℝ}
    (ht : ∀ u : ST → ℝ, Measurable u → (∀ z, |u z| ≤ 1) →
      |∫ z, u (z - a) - u z ∂kernel h R| ≤ δ) (z : ST) :
    |∫ y, testDiff e a w (z + scale e y) ∂kernel h R| ≤ δ := by
  have hv := ht (fun y => w (z + scale e y))
    (hw.measurable.comp (by unfold scale; fun_prop)) (fun _ => hw.bound _)
  have he (y : ST) : z + scale e (y - a) = z + scale e y - scale e a := by
    rw [add_sub_assoc]
    simp [scale, mul_sub]
  simpa only [he, testDiff] using hv

/-- The adjoint of a translated test difference tends to zero in L², uniformly
in the test and in the time scaling. -/
theorem small_adjoint (h R : ℝ) {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : ST), ∀ e : ℝ, ∀ w : ST → ℝ, Packet volume 1 w →
      (∫ z, |w z|) ≤ M →
        (∫ p, adjoint e h (testDiff e a w) p ^ 2 ∂volume.prod (BV R)) ≤ δ := by
  let η := δ / (2 * M)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [test_translate (kernel_ac h R) hη] with a ha e w hw hm
  let u := testDiff e a w
  have hu := hw.diff e a
  rw [hu.adjoint_square]
  have hi : Integrable (fun z => u z * ∫ y, u (z + scale e y) ∂kernel h R) := by
    unfold u
    simp_rw [← kernel_pair hu]
    exact (correlation_integrable hu e h R).integral_prod_left
  refine (integral_mono hi (hu.integrable.abs.mul_const η) (fun z => ?_)).trans ?_
  · exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (kernel_test hw ha _) (abs_nonneg _))
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right ((hw.diff_norm e a).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))) hη.le).trans ?_
  exact (mul_div_cancel₀ δ (by positivity : 2 * M ≠ 0)).le

end BoltzmannBlowup.Fluid.Averaging
