module

public import BoltzmannBlowup.Fluid.LerayEntropy.WeakOps
public import BoltzmannBlowup.Fluid.Renormalized.Fatou

/-!
# Time weights for a single limit on all finite intervals

For Remark 4, `sec:conclude`, an exponential time weight allows
one global L² extraction. The weight and its reciprocal are bounded
on each finite slab. `Weak.undamp` therefore recovers the unweighted
limit for every endpoint.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.LerayEntropy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {C U : ℝ}
  {f : Space X → ℝ} {u : ℕ → Space X → ℝ}

/-- Spacetime measure without any time restriction. -/
abbrev full (μ : Measure X) : Measure (Space X) := volume.prod (volume.prod μ)

/-- Restrict the time variable to a finite slab. -/
def times (X : Type*) (U : ℝ) : Set (Space X) := Icc 0 U ×ˢ univ

/-- The finite time slabs are measurable. -/
theorem times_meas (X : Type*) [MeasurableSpace X] (U : ℝ) : MeasurableSet (times X U) :=
  measurableSet_Icc.prod MeasurableSet.univ

/-- The product measure on a finite time slab is the restriction of
the full product. -/
theorem window_eq [SFinite μ] (U : ℝ) :
    window μ U = (full μ).restrict (times X U) :=
  Measure.restrict_prod_eq_prod_univ _

/-- The decaying time factor, before cutting off negative times. -/
def weight (z : Space X) := Real.exp (-z.1/2)

/-- Decay on the nonnegative time axis and zero extension elsewhere. -/
def damp (f : Space X → ℝ) (z : Space X) := if 0 ≤ z.1 then weight z * f z else 0

/-- The inverse of the time weight. -/
def restore (z : Space X) := Real.exp (z.1/2)

/-- The weighted limit implies the desired weak convergence on every window. -/
theorem Weak.undamp [SFinite μ] (h : Weak (full μ) (fun n => damp (u n)) f) (U : ℝ) :
    Weak (window μ U) u (fun z => restore z * f z) := by
  have hs : Weak (window μ U) (fun n => damp (u n)) f := by
    rw [window_eq U]
    exact h.restrict (times_meas X U)
  have hm : Measurable (@restore X) := by unfold restore; fun_prop
  have hb : ∀ᵐ z ∂window μ U, |restore z| ≤ Real.exp (U/2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with z hz
    rw [restore, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hz.2 zero_le_two)
  refine (hs.mul hm hb).congr (fun i => ?_) Filter.EventuallyEq.rfl
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with z hz
  rw [damp,ite_eq_left hz.1,restore,weight,← mul_assoc,← Real.exp_add]
  rw [show z.1 / 2 + -z.1 / 2 = 0 by ring,Real.exp_zero,one_mul]

/-- An L² bound uniform in n persists under almost everywhere convergence. -/
theorem square_limit {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {v : ℕ → α → ℝ} {w : α → ℝ} (hi : ∀ n, MemLp (v n) 2 ν)
    (hb : ∀ n, (∫ z, v n z ^ 2 ∂ν) ≤ C)
    (ht : ∀ᵐ z ∂ν, Tendsto (fun n => v n z) atTop (𝓝 (w z))) :
    MemLp w 2 ν ∧ (∫ z, w z ^ 2 ∂ν) ≤ C := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hi i).aestronglyMeasurable) ht
  let g := hm.mk w
  have he : w =ᵐ[ν] g := hm.ae_eq_mk
  have hg : Measurable g := hm.stronglyMeasurable_mk.measurable
  have hp := Renormalized.fatou (F := fun n z => v n z ^ 2)
    (fun n => (hi n).integrable_sq) (fun n => ae_of_all _ fun _ => sq_nonneg _)
    hb (hg.pow_const 2) (ae_of_all _ fun _ => sq_nonneg _) (by
      filter_upwards [he,ht] with z hz hz'
      rw [← hz]
      exact (ENNReal.tendsto_ofReal (hz'.pow 2)).liminf_eq.ge)
  have he' : (fun z => w z ^ 2) =ᵐ[ν] fun z => g z ^ 2 :=
    he.mono fun _ hx => congrArg (· ^ 2) hx
  exact ⟨(memLp_two_iff_integrable_sq hm).mpr (hp.1.congr he'.symm),
    (integral_congr_ae he').trans_le (hp.2.1.le hb)⟩

/-- A uniform L² estimate on all time intervals controls the extension
to the full positive time axis. -/
theorem damp_bound [SFinite μ] (h : ∀ U ≥ 0,
    MemLp (fun z => weight z * f z) 2 (window μ U) ∧
    (∫ z, (weight z * f z) ^ 2 ∂window μ U) ≤ C) :
    MemLp (damp f) 2 (full μ) ∧ (∫ z, damp f z ^ 2 ∂full μ) ≤ C := by
  let v (n : ℕ) := (times X n).indicator (fun z => weight z * f z)
  have hi (n : ℕ) : MemLp (v n) 2 (full μ) := by
    refine (memLp_indicator_iff_restrict (times_meas X n).nullMeasurableSet).mpr ?_
    rw [← window_eq]
    exact (h n (by positivity)).1
  have hb (n : ℕ) : (∫ z, v n z ^ 2 ∂full μ) ≤ C := by
    have he (z : Space X) : v n z ^ 2 =
        (times X n).indicator (fun y => (weight y * f y)^2) z := by
      by_cases hz : z ∈ times X n <;> simp [v,hz]
    simp_rw [he]
    rw [integral_indicator (times_meas _ _),← window_eq]
    exact (h n (by positivity)).2
  refine square_limit hi hb (ae_of_all _ fun z => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z.1)] with i hi
  by_cases hz : 0 ≤ z.1 <;> simp [damp,v,times,hz,hi]

end BoltzmannBlowup.Fluid.LerayEntropy
