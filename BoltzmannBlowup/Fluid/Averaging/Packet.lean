module

public import BoltzmannBlowup.Fluid.Averaging.Kernel

/-!
# Bounded integrable test functions and flights

For Remark 4 in `sec:conclude` all averaging tests can be taken bounded
and integrable. Translation invariance on space-time gives absolute
integrability of the shifted products used in the paired-flight identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Averaging

/-- A bounded, measurable and integrable real test function. -/
structure Packet {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : ℝ) (u : X → ℝ) :
    Prop where
  /-- Borel measurability of the chosen representative. -/
  measurable : Measurable u
  /-- Finite L¹ norm. -/
  integrable : Integrable u μ
  /-- Uniform pointwise bound. -/
  bound : ∀ x, |u x| ≤ B

variable {X P : Type*} [MeasurableSpace X] [MeasurableSpace P]
  {μ : Measure X} {ν : Measure P} {B C : ℝ} {u : X → ℝ}

/-- Product with another bounded measurable function. -/
theorem Packet.mul (hu : Packet μ B u) {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    Packet μ (B * C) (fun x => u x * f x) where
  measurable := hu.measurable.mul hf
  integrable := hu.integrable.mul_bdd hf.aestronglyMeasurable (c := C) (.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hb x)
  bound x := by
    rw [abs_mul]
    exact mul_le_mul (hu.bound x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (hu.bound x))

/-- A packet has a finite square integral. -/
theorem Packet.square (hu : Packet μ B u) : Integrable (fun x => u x ^ 2) μ := by
  simpa only [sq] using (hu.mul hu.measurable hu.bound).integrable

/-- Bounded tests on a finite measure space are integrable. -/
theorem Packet.finite [IsFiniteMeasure μ] (hm : Measurable u) (hb : ∀ x, |u x| ≤ B) :
    Packet μ B u :=
  ⟨hm, Integrable.of_bound hm.aestronglyMeasurable B
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x), hb⟩

/-- Integration in a finite auxiliary measure preserves the test class. -/
theorem Packet.average [IsFiniteMeasure ν] {f : X × P → ℝ}
    (hf : Packet (μ.prod ν) B f) :
    Packet μ (B * ν.real univ) (fun x => ∫ p, f (x,p) ∂ν) where
  measurable := hf.measurable.stronglyMeasurable.integral_prod_right'.measurable
  integrable := hf.integrable.integral_prod_left
  bound x := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hf.bound (x,p))

variable {w : ST → ℝ}

/-- A measurable family of shifts preserves integrability against any finite parameter law. -/
theorem Packet.shifts (hw : Packet volume B w) (ν : Measure P) [IsFiniteMeasure ν]
    {d : P → ST} (hd : Measurable d) :
    Packet (volume.prod ν) B (fun p : ST × P => w (p.1 - d p.2)) := by
  have hm := hw.measurable.comp (measurable_fst.sub (hd.comp measurable_snd))
  refine ⟨hm, (integrable_prod_iff' hm.aestronglyMeasurable).mpr ?_, fun _ => hw.bound _⟩
  refine ⟨.of_forall fun p => hw.integrable.comp_sub_right (d p), ?_⟩
  change Integrable (fun p => ∫ z, ‖w (z - d p)‖) ν
  simp_rw [integral_sub_right_eq_self (fun z => ‖w z‖)]
  exact integrable_const _

/-- Test difference adapted to the time scaling. -/
def testDiff (e : ℝ) (a : ST) (w : ST → ℝ) (z : ST) : ℝ :=
  w (z - scale e a) - w z

/-- The difference of two translated tests is still a test. -/
theorem Packet.diff (hw : Packet volume B w) (e : ℝ) (a : ST) :
    Packet volume (B + B) (testDiff e a w) where
  measurable := (hw.measurable.comp (measurable_id.sub_const _)).sub hw.measurable
  integrable := (hw.integrable.comp_sub_right _).sub hw.integrable
  bound _ := (abs_sub _ _).trans (add_le_add (hw.bound _) (hw.bound _))

/-- A uniform L¹ estimate on test differences. -/
theorem Packet.diff_norm (hw : Packet volume B w) (e : ℝ) (a : ST) :
    (∫ z, |testDiff e a w z|) ≤ 2 * ∫ z, |w z| := by
  refine (integral_mono (hw.diff e a).integrable.abs
    ((hw.integrable.abs.comp_sub_right (scale e a)).add hw.integrable.abs)
    (fun _ => abs_sub _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hw.integrable.abs.comp_sub_right _) hw.integrable.abs,
    integral_sub_right_eq_self (fun z => |w z|), two_mul]

/-- The adjoint averaging operator, with no division by the length of the time interval. -/
def adjoint (e h : ℝ) (w : ST → ℝ) (z : ST × Vel) : ℝ :=
  ∫ s, w (z.1 - travel e s z.2) ∂times h

/-- Absolute integrability before taking the adjoint time integral. -/
theorem Packet.flights (hw : Packet volume B w) (e h R : ℝ) :
    Packet ((volume.prod (BV R)).prod (times h)) B
      (fun z : (ST × Vel) × ℝ => w (z.1.1 - travel e z.2 z.1.2)) := by
  have hp := measurePreserving_prodAssoc (volume : Measure ST) (BV R) (times h)
  have hh := hw.shifts ((BV R).prod (times h))
    (d := fun p => travel e p.2 p.1) (by unfold travel; fun_prop)
  exact ⟨hh.measurable.comp hp.measurable,
    (hp.integrable_comp hh.integrable.aestronglyMeasurable).mpr hh.integrable, fun _ => hw.bound _⟩

/-- Integrability and boundedness of the adjoint on the velocity ball. -/
theorem Packet.adjoint (hw : Packet volume B w) (e h R : ℝ) :
    Packet (volume.prod (BV R)) (B * (times h).real univ) (adjoint e h w) :=
  (hw.flights e h R).average

end BoltzmannBlowup.Fluid.Averaging
