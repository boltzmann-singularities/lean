module

public import BoltzmannBlowup.Fluid.Pressure.Inverse

/-!
# L² contraction of the pressure multiplier

The two applications of Plancherel give a contraction for each
ordered pair of coordinates. In particular the canonical spatial
pressure in `eq:NS` varies continuously in every Sobolev order needed for `sec:regular`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open scoped FourierTransform Real
open BoltzmannBlowup.Fluid.Regular

variable {S t : ℝ} {f : Scalar}

private theorem contraction (i j : Idx) {g : Vel → ℝ} (hm : MemLp g 2 volume)
    (hi : Integrable (toComplex g)) (hw : Integrable (weighted i j g)) :
    MemLp (fun x => (𝓕⁻ (weighted i j g) x).re) 2 volume ∧
    size (fun x => (𝓕⁻ (weighted i j g) x).re) ≤ size g := by
  have hc : MemLp (toComplex g) 2 volume :=
    hm.mono hi.aestronglyMeasurable (ae_of_all _ fun x => (Complex.norm_real (g x)).le)
  obtain ⟨hf, hf'⟩ := fourier_l2 hi hc
  have hwm : MemLp (weighted i j g) 2 volume :=
    hf.mono hw.aestronglyMeasurable (ae_of_all _ (weighted_le _ _ _))
  obtain ⟨hp, he⟩ := inverse_l2 hw hwm
  refine ⟨hp.re, (real_eLpNorm_mono hp.re.aestronglyMeasurable hp
    (fun x => RCLike.norm_re_le_norm _)).trans ?_⟩
  rw [he]
  refine (real_eLpNorm_mono hw.aestronglyMeasurable hf (weighted_le _ _ _)).trans ?_
  rw [hf', eLpNorm_congr_norm_ae hi.aestronglyMeasurable hm.aestronglyMeasurable
    (ae_of_all _ fun x => Complex.norm_real (g x))]
  exact le_rfl

/-- Multiplication by the symbol and Fourier transformation are linear. -/
theorem weighted_sub (i j : Idx) {g h : Vel → ℝ} (hg : Integrable (toComplex g))
    (hh : Integrable (toComplex h)) :
    weighted i j (g - h) = weighted i j g - weighted i j h := by
  have he : hat (g - h) = hat g - hat h := by
    funext k
    simp only [hat, Real.fourier_eq, Pi.sub_apply]
    have hd (x : Vel) : toComplex (g - h) x = toComplex g x - toComplex h x :=
      Complex.ofReal_sub _ _
    simp_rw [hd, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff k).mpr hg)
      ((Real.fourierIntegral_convergent_iff k).mpr hh)
  rw [weighted, he, mul_sub, weighted, weighted]

/-- Difference rule for the inverse integral transform. -/
theorem inverse_sub {g h : Vel → ℂ} (hg : Integrable g) (hh : Integrable h) (x : Vel) :
    𝓕⁻ (g - h) x = 𝓕⁻ g x - 𝓕⁻ h x := by
  simp only [Real.fourierInv_eq, Pi.sub_apply, smul_sub]
  exact integral_sub (inverse_integrable hg x) (inverse_integrable hh x)

/-- Single-slice contraction of pressure in L². -/
theorem Source.solve_mem (hf : Source S f) (ht : t ∈ Icc 0 S) (i j : Idx) :
    MemLp (solve i j f t) 2 volume ∧ size (solve i j f t) ≤ size (f t) :=
  contraction i j (hf.mem [] t ht) (hf.integrable ht) (hf.integrable_weighted ht i j)

/-- The L² norm of a pressure increment is bounded by that of the
source increment. -/
theorem Source.solve_sub (hf : Source S f) (ht : t ∈ Icc 0 S) {r : ℝ}
    (hr : r ∈ Icc 0 S) (i j : Idx) :
    size (solve i j f r - solve i j f t) ≤ size (f r - f t) := by
  have hw := hf.integrable_weighted hr i j
  have hw' := hf.integrable_weighted ht i j
  have hi : Integrable (toComplex (f r - f t)) := by
    have h : toComplex (f r - f t) = toComplex (f r) - toComplex (f t) :=
      funext fun _ => Complex.ofReal_sub _ _
    rw [h]
    exact (hf.integrable hr).sub (hf.integrable ht)
  have he := weighted_sub i j (hf.integrable hr) (hf.integrable ht)
  have hm : MemLp (f r - f t) 2 volume := (hf.mem [] r hr).sub (hf.mem [] t ht)
  have h := (contraction i j hm hi (by rw [he]; exact hw.sub hw')).2
  simp only [he, inverse_sub hw hw', Complex.sub_re] at h
  exact h

/-- Pressure is a strongly continuous L² path. -/
theorem Source.solve_path (hf : Source S f) (i j : Idx) :
    Path S (solve i j f) where
  mem t ht := (hf.solve_mem ht i j).1
  limit t ht := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf.limit [] t ht)
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hf.solve_sub ht hr i j

/-- Pressure is a strongly continuous path in every spatial Sobolev order. -/
theorem Source.solve_slab (hf : Source S f) (i j : Idx) : SobolevSlab S (solve i j f) :=
  SobolevSlab.of_paths (fun _ ht => hf.solve_smooth ht i j) fun l =>
    ((hf.spatial l).solve_path i j).congr fun _ ht => (hf.solve_jet ht i j l).symm

end BoltzmannBlowup.Fluid.Pressure
