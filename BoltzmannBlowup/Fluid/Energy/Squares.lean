module

public import BoltzmannBlowup.Fluid.Energy.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Squared L² estimates on product spaces

We record bounds on the actual representatives of the functions in the
energy computation in §2, `sec:regular`. `SquareBound` combines the
integrability and inequality to make the uses of Fubini explicit.
`SquareBound.tensor`, `SquareBound.comp` and `SquareBound.unit_pair`
give the operations needed for the collision integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BoltzmannBlowup.Fluid.Energy

/-- A measurable representative with a bound for the integral of its square. -/
structure SquareBound {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (B : ℝ) :
    Prop where
  /-- Measurability on the whole domain. -/
  meas : Measurable f
  /-- Square integrability. -/
  int : Integrable (fun x => f x ^ 2) μ
  /-- Energy estimate. -/
  le : (∫ x, f x ^ 2 ∂μ) ≤ B

namespace SquareBound

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f g : α → ℝ} {A B : ℝ}

/-- A function bounded by its own energy. -/
theorem of_int (hm : Measurable f) (hi : Integrable (fun x => f x ^ 2) μ) :
    SquareBound μ f (∫ x, f x ^ 2 ∂μ) := ⟨hm, hi, le_rfl⟩

/-- Any admissible bound is nonnegative. -/
theorem nonneg (hf : SquareBound μ f A) : 0 ≤ A :=
  (integral_nonneg fun _ => sq_nonneg _).trans hf.le

/-- Increase the bound. -/
theorem widen (hf : SquareBound μ f A) (h : A ≤ B) : SquareBound μ f B :=
  ⟨hf.meas, hf.int, hf.le.trans h⟩

/-- The Mathlib L² condition follows. -/
theorem memLp (hf : SquareBound μ f A) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.meas.aestronglyMeasurable).mpr hf.int

/-- Integrability of the product of representatives. -/
theorem mul (hf : SquareBound μ f A) (hg : SquareBound μ g B) :
    Integrable (fun x => f x * g x) μ :=
  hf.memLp.integrable_mul hg.memLp

/-- An integrable majorant of a square gives a bound. -/
theorem of_le (hm : Measurable f) (hi : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x ^ 2 ≤ g x) (hB : (∫ x, g x ∂μ) ≤ B) :
    SquareBound μ f B := by
  have hs : Integrable (fun x => f x ^ 2) μ := by
    refine hi.mono' (hm.pow_const 2).aestronglyMeasurable ?_
    exact h.mono fun x hx => by simpa only [Real.norm_eq_abs, abs_sq] using hx
  exact ⟨hm, hs, (integral_mono_ae hs hi h).trans hB⟩

/-- Scalar multiplication and squared bounds. -/
theorem scale (hf : SquareBound μ f A) (c : ℝ) :
    SquareBound μ (fun x => c * f x) (c ^ 2 * A) := by
  refine ⟨hf.meas.const_mul _, ?_, ?_⟩
  · simp_rw [mul_pow]
    exact hf.int.const_mul _
  · simp_rw [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hf.le (sq_nonneg c)

/-- Addition costs a factor two for the squared norm. -/
theorem add (hf : SquareBound μ f A) (hg : SquareBound μ g B) :
    SquareBound μ (fun x => f x + g x) (2 * (A + B)) := by
  refine of_le (hf.meas.add hg.meas)
    ((hf.int.const_mul 2).add (hg.int.const_mul 2)) (ae_of_all _ fun x => ?_) ?_
  · simp only [Pi.add_apply]
    nlinarith only [sq_nonneg (f x - g x)]
  · simp only [Pi.add_apply]
    rw [integral_add (hf.int.const_mul _) (hg.int.const_mul _),
      integral_const_mul, integral_const_mul]
    linarith only [hf.le, hg.le]

/-- The difference estimate. -/
theorem sub (hf : SquareBound μ f A) (hg : SquareBound μ g B) :
    SquareBound μ (fun x => f x - g x) (2 * (A + B)) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

/-- The arithmetic mean is a contraction on pairs with the same bound. -/
theorem average (hf : SquareBound μ f A) (hg : SquareBound μ g A) :
    SquareBound μ (fun x => (f x + g x) / 2) A := by
  convert (hf.add hg).scale (1 / 2) using 1
  · funext x
    ring
  · ring

/-- Tensor products multiply squared norms. -/
theorem tensor [SFinite μ] [SFinite ν] {h : β → ℝ}
    (hf : SquareBound μ f A) (hh : SquareBound ν h B) :
    SquareBound (μ.prod ν) (fun z => f z.1 * h z.2) (A * B) := by
  refine ⟨(hf.meas.comp measurable_fst).mul (hh.meas.comp measurable_snd), ?_, ?_⟩
  · simp_rw [mul_pow]
    exact hf.int.mul_prod hh.int
  · simp_rw [mul_pow]
    rw [integral_prod_mul (fun x => f x ^ 2) (fun y => h y ^ 2)]
    exact mul_le_mul hf.le hh.le (integral_nonneg fun _ => sq_nonneg _) hf.nonneg

/-- Composition with a measure-preserving transformation. -/
theorem comp {p : β → α} (hf : SquareBound μ f A) (hp : MeasurePreserving p ν μ) :
    SquareBound ν (fun z => f (p z)) A := by
  refine ⟨hf.meas.comp hp.measurable, (hp.integrable_comp hf.int.aestronglyMeasurable).mpr hf.int,
    ?_⟩
  rw [← integral_map_of_stronglyMeasurable hp.measurable
    (hf.meas.pow_const 2).stronglyMeasurable, hp.map_eq]
  exact hf.le

/-- Young's inequality for the real scalar product. -/
theorem pair (hf : SquareBound μ f A) (hg : SquareBound μ g B) :
    2 * (∫ x, f x * g x ∂μ) ≤ A + B := by
  rw [← integral_const_mul]
  apply (integral_mono ((hf.mul hg).const_mul 2) (hf.int.add hg.int)
    (fun x => by simp only [Pi.add_apply]; nlinarith only [sq_nonneg (f x - g x)])).trans
  simp only [Pi.add_apply]
  rw [integral_add hf.int hg.int]
  exact add_le_add hf.le hg.le

/-- Cauchy–Schwarz with a test factor of norm at most one. -/
theorem unit_pair (hf : SquareBound μ f 1) (hg : SquareBound μ g B) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ B := by
  have h := ((hf.scale (∫ x, f x * g x ∂μ)).pair hg)
  simp_rw [mul_assoc, integral_const_mul, mul_one] at h
  nlinarith only [h]

/-- A bound on the L¹ norm of the product. -/
theorem integral_norm_mul (hf : SquareBound μ f A) (hg : SquareBound μ g B) :
    (∫ x, ‖f x * g x‖ ∂μ) ≤ A + B := by
  apply (integral_mono (hf.mul hg).norm (hf.int.add hg.int)
    (fun x => by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (f x + g x), sq_nonneg (f x), sq_nonneg (g x)],
        by nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x), sq_nonneg (g x)]⟩)).trans
  simp only [Pi.add_apply]
  rw [integral_add hf.int hg.int]
  exact add_le_add hf.le hg.le

/-- Partial integration against an L² unit vector is a contraction. -/
theorem project [SFinite μ] [SFinite ν] {u : β → ℝ} {h : α × β → ℝ}
    (hu : SquareBound ν u 1) (hh : SquareBound (μ.prod ν) h B) :
    SquareBound μ (fun x => ∫ y, u y * h (x, y) ∂ν) B := by
  have hm : StronglyMeasurable (fun p : α × β => u p.2 * h p) :=
    ((hu.meas.comp measurable_snd).mul hh.meas).stronglyMeasurable
  refine of_le hm.integral_prod_right'.measurable hh.int.integral_prod_left ?_ ?_
  · filter_upwards [hh.int.prod_right_ae] with x hx
    exact hu.unit_pair (of_int (hh.meas.comp (show Measurable (fun y => (x, y))
      by fun_prop)) hx)
  · rw [← integral_prod _ hh.int]
    exact hh.le

end SquareBound

end BoltzmannBlowup.Fluid.Energy
