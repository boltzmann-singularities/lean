module

public import BoltzmannBlowup.Fluid.Advection.Duhamel

/-!
# Square-integrability of the temperature response

In §2 (`sec:regular`), `response_regular` uses Cauchy–Schwarz in time
and the Gaussian L² contraction. This gives an estimate at each spatial
order for the exact inhomogeneous equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

open Energy (SquareBound)

variable {S t : ℝ} {f : Scalar} {ψ : Vel → ℝ}

private theorem square_time (ht : 0 ≤ t) {u : ℝ → ℝ} (hu : IntegrableOn u (Icc 0 t))
    (hu' : IntegrableOn (fun s => u s ^ 2) (Icc 0 t)) :
    (∫ s in Icc 0 t, u s) ^ 2 ≤ t * ∫ s in Icc 0 t, u s ^ 2 := by
  let a := ∫ s in Icc 0 t, u s
  have he (s : ℝ) : 2 * a * (t * u s) ≤ a ^ 2 + t ^ 2 * u s ^ 2 := by
    nlinarith only [sq_nonneg (a - t*u s)]
  have hi := integral_mono ((hu.integrable.const_mul t).const_mul (2 * a))
    ((integrableOn_const (C := a ^ 2) measure_Icc_lt_top.ne).integrable.add
      (hu'.integrable.const_mul (t ^ 2))) he
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_const_mul,
    integral_add (integrableOn_const measure_Icc_lt_top.ne) (hu'.integrable.const_mul _),
    integral_const_mul,setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le ht,sub_zero] at hi
  rcases ht.eq_or_lt with h|h
  · subst t
    simp
  · apply le_of_mul_le_mul_left _ h
    unfold a at hi
    linarith only [hi]

/-- A source with spatial square norm bounded by B gives a solution with
spatial square norm bounded by t² B. -/
theorem response_square (hf : Bounded S f) (ht : t ∈ Icc 0 S)
    {B : ℝ} (hb : ∀ s ∈ Icc 0 S, SquareBound volume (f s) B) :
    SquareBound volume (response f t) (t ^ 2 * B) := by
  let k (s : ℝ) (x : Vel) := heat (t - s) (f s) x
  have hsq (s : ℝ) (hs : s ∈ Icc 0 t) : SquareBound volume (k s) B :=
    heat_square (hb _ (Icc_subset_Icc le_rfl ht.2 hs)) _
  have hc : ContinuousOn (Function.uncurry k) (Icc 0 S ×ˢ univ) :=
    heat_continuous hf (r := fun z : ℝ × Vel => t - z.1)
      (s := Prod.fst) (x := Prod.snd) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun _ hz => hz.1)
  have hi : Integrable (fun z : ℝ × Vel => k z.1 z.2 ^ 2) (Pressure.slab t) := by
    refine Pressure.integrable_slab (F := fun s x => k s x ^ 2) (B := B)
      (Pressure.measurable_slab (hc.pow 2) ht) (fun s hs => ⟨(hsq s hs).int,?_⟩)
    simpa only [Real.norm_eq_abs,abs_sq] using (hsq s hs).le
  have hm := (response_control hf ht).contDiff.continuous.measurable
  refine SquareBound.of_le hm (hi.integral_prod_right.const_mul t) ?_ ?_
  · filter_upwards [hi.prod_left_ae] with x hx
    exact square_time ht.1 (kernel_integrable hf ht x) hx
  · rw [integral_const_mul,← integral_prod_symm _ hi,integral_prod _ hi,
      sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.1
    have hl := integral_mono_ae hi.integral_prod_left
      (integrableOn_const (C := B) measure_Icc_lt_top.ne) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (hsq s hs).le)
    rwa [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le ht.1,sub_zero] at hl

/-- All spatial L² and supremum estimates of the heat response. -/
theorem response_regular (hS : 0 < S) (hf : HydroRegular S f) :
    HydroRegular S (response f) := by
  have hb := bounded_of_regular hf
  have hr := response_bounded hS hb
  apply regular_of_spatial
  refine ⟨hr.smooth,fun l => ⟨hr.bound l,?_⟩⟩
  obtain ⟨B,hB,hb'⟩ := ((Expansion.spatial_fluid (ι := Unit) hf).bound l).square
  refine ⟨S^2 * B,by positivity,fun _ t ht => ?_⟩
  change SquareBound volume (xDeriv l (response f t)) _
  rw [response_word hb ht]
  exact (response_square (hf := hb.jet l) ht (hb' ())).widen
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) hB)

/-- Uniform spatial regularity of the free evolution of smooth compact data. -/
theorem free_regular (S : ℝ) (hp : Seed ψ) :
    HydroRegular S (fun t => heat t ψ) := by
  have hs := seed_slice hp
  have hb := bounded_of_regular (Expansion.static_regular S hp.smooth hp.compact)
  refine ⟨fun t _ => (heat_slice hs t).smooth,fun l => ?_,fun l => ?_⟩
  · simp only [heat_word hs]
    exact heat_continuous (g := fun _ => xDeriv l ψ) (hb.jet l)
      (r := Prod.fst) (s := Prod.fst) (x := Prod.snd) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun _ hz => hz.1)
  · obtain ⟨B,hB,hb',hq⟩ := Expansion.cutoff_bounds hp.smooth hp.compact l
    refine ⟨B,hB,fun t _ => ?_⟩
    rw [heat_word hs]
    exact ⟨heat_bound hb' _,(heat_square hq t).int,(heat_square hq t).le⟩

end BoltzmannBlowup.Fluid.Thermal.Advection
