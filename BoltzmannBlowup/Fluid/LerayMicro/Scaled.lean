module

public import BoltzmannBlowup.Fluid.LerayMicro.Clipping

/-!
# Weighted bounds for truncated energy

In the Leray limit of Remark 4 (`sec:conclude`), divide the spectral
estimate by one plus the local density before integrating. This
prevents the quadratic collision term from requiring an extra moment
in space. It yields the uniform bounds for truncated energy against
arbitrary nonnegative velocity tests in Gaussian L².
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {K ε U R C : ℝ} {F : Gas} {W : Vel → ℝ}

/-- At one point of space and time, the denominator controls the
quadratic density cost in the spectral estimate. -/
theorem scaled_fibre (hk : Gap K) (hK : 0 < K) (hε : 0 < ε)
    {z : ST} (hn : ∀ᵐ v, 0 ≤ F z.1 z.2 v)
    (hh : SquareBound volume (fluct ε F z.1 z.2) (density (fluct ε F) z))
    (hr : Integrable (fun p => collisionMass ε F (z,p)) collisionVolume) :
    (∫ v, scaled ε (fluct ε F) (z,v)) ≤
      (K*2) * (production ε F z + 4 * density (fluct ε F) z) := by
  let H := fluct ε F
  let d := density H z
  let r := production ε F z
  have hd : 0 ≤ d := density_nonneg H z
  have hp : 0 ≤ r := production_nonneg ..
  have he : r + 4*d^2 ≤ (r + 4*d)*(1+d) := by
    linarith only [mul_nonneg hp hd,hd]
  have hb : density (residual H) z ≤ K * (ε^2 * (2 * (r + 4 * d^2))) :=
    (hk hh.meas hh.memLp).trans
      (mul_le_mul_of_nonneg_left (jump_estimate hε hn hh hr) hK.le)
  simp only [scaled,integral_div]
  change density (residual H) z / (ε^2*(1+d)) ≤ K*2*(r+4*d)
  rw [div_le_iff₀ (by positivity : 0 < ε^2*(1+d))]
  refine hb.trans ?_
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ K*ε^2 by positivity)]

/-- The scaled microscopic cost is globally integrable, with a bound
independent of the Knudsen number. -/
theorem Data.scaled_estimate (h : Data ε U C F) (hk : Gap K) (hK : 0 < K) :
    Integrable (scaled ε (fluct ε F)) (full U) ∧
    (∫ p, scaled ε (fluct ε F) p ∂full U) ≤ (K*2) * (C + 4*(U*C)) := by
  obtain ⟨hi,hi'⟩ := h.control.density_slab h.ordered
  obtain ⟨hj,hj'⟩ := h.production_int
  have hm : Measurable (scaled ε (fluct ε F)) :=
    (h.control.residual_meas.pow_const 2).div
      ((measurable_const.add (h.control.density_meas.comp measurable_fst)).const_mul _)
  have hn (p : ST × Vel) : 0 ≤ scaled ε (fluct ε F) p :=
    div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (density_nonneg ..)))
  have hL := (hj.add (hi.const_mul 4)).const_mul (K*2)
  have he := Moments.integrate_bounds hm.aestronglyMeasurable hn hL (by
    filter_upwards [Measure.ae_ae_of_ae_prod h.nonnegative,h.control.fibres h.ordered,
      h.collision.1.prod_right_ae, (h.control.residual_int h.ordered).prod_right_ae]
      with z hf hh hc hm'
    exact ⟨hm'.div_const (ε^2 * (1 + density (fluct ε F) z)),scaled_fibre hk hK h.positive hf hh hc⟩)
  refine ⟨he.1,he.2.trans ?_⟩
  rw [integral_const_mul,integral_add' hj (hi.const_mul 4),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hj'
    (mul_le_mul_of_nonneg_left hi' (by norm_num))) (by positivity)

/-- Nonnegative velocity factors which are square integrable against M. -/
structure Weight (W : Vel → ℝ) : Prop where
  /-- Measurability of the factor. -/
  meas : Measurable W
  /-- Nonnegativity. -/
  nonneg : ∀ v, 0 ≤ W v
  /-- Square integrability in Gaussian measure. -/
  gaussian : Integrable (fun v => W v ^ 2 * M v)

/-- Smooth polynomial factors supply admissible weights. -/
theorem Weight.of_growth (h : Function.HasTemperateGrowth W) (hn : ∀ v, 0 ≤ W v) :
    Weight W := ⟨h.1.continuous.measurable,hn,integrable_mul_M (h.pow 2)⟩

/-- The explicit uniform bound on a compact time-space box. -/
def clipCost (K U R C : ℝ) (W : Vel → ℝ) :=
  ((box U R).real univ + U*C) * (∫ v, weightedShape W v) + (K*2) * (C + 4*(U*C))

/-- The weighted clipped energy controlled by the envelope and the
scaled microscopic estimate. -/
theorem Data.clipped_estimate (h : Data ε U C F) (hk : Gap K) (hK : 0 < K)
    (hw : Weight W) (R : ℝ) :
    let f := fun p => W p.2 * clipped ε (fluct ε F) p
    Integrable f (cylinder U R) ∧ (∫ p, f p ∂cylinder U R) ≤ clipCost K U R C W := by
  intro f
  have hd := h.control.density_slab h.ordered
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hi : Integrable (fun z => 1 + density (fluct ε F) z) (box U R) :=
    (integrable_const (1:ℝ)).add (hd.1.mono_measure hl)
  have ht := hi.mul_prod (weightedShape_int hw.gaussian)
  have hs := h.scaled_estimate hk hK
  have hj := hs.1.mono_measure (cylinder_le U R)
  have hb : ∀ᵐ p ∂cylinder U R, f p ≤ (1 + density (fluct ε F) p.1) * weightedShape W p.2 +
      scaled ε (fluct ε F) p := by
    have hi' : ∀ᵐ p ∂cylinder U R,
        SquareBound volume (fluct ε F p.1.1 p.1.2) (density (fluct ε F) p.1) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_mono hl (h.control.fibres h.ordered))
    filter_upwards [hi'] with p hp
    exact clipped_bound h.positive hp.memLp (hw.nonneg _)
  have hm : Measurable f :=
    (hw.meas.comp measurable_snd).mul
      ((h.control.meas.pow_const 2).min ((continuous_M.measurable.comp measurable_snd).div_const _))
  have hf : Integrable f (cylinder U R) := by
    refine (ht.add hj).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hb] with p hp
    have hn : 0 ≤ f p := mul_nonneg (hw.nonneg _) (clipped_nonneg ..)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact hp
  refine ⟨hf,(integral_mono_ae hf (ht.add hj) hb).trans ?_⟩
  rw [integral_add' ht hj,integral_prod_mul (fun z => 1 + density (fluct ε F) z) (weightedShape W),
    clipCost]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) ?_
  · rw [integral_add (integrable_const (1:ℝ)) (hd.1.mono_measure hl),
      integral_const,smul_eq_mul,mul_one]
    exact add_le_add le_rfl ((integral_mono_measure hl (ae_of_all _ (density_nonneg _))
      hd.1).trans hd.2)
  · exact integral_nonneg fun v => mul_nonneg (by positivity) (M_pos v).le
  · refine (integral_mono_measure (cylinder_le U R) ?_ hs.1).trans hs.2
    exact ae_of_all _ fun _ => div_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (density_nonneg ..)))

end BoltzmannBlowup.Fluid.LerayMicro
