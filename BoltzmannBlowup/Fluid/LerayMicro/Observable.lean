module

public import BoltzmannBlowup.Fluid.LerayMicro.Linearised

/-!
# Uniform weighted bounds for projected observables

The macroscopic projection has Gaussian moments of every order in
velocity. Truncation of the relative density gives a corresponding
bound for the renormalised observables in Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {C U R a : ℝ} {q : ℝ → ℝ} {W : Vel → ℝ} {G : ℕ → Gas} {e : ℕ → ℝ}

/-- Agreement of the fluctuation fibres on the physical interval. -/
theorem original_profiles (ε U R : ℝ) (F : Gas) :
    ∀ᵐ p ∂cylinder U R, fluct ε (extend U F) p.1.1 p.1.2 = fluct ε F p.1.1 p.1.2 := by
  have ht : ∀ᵐ p ∂cylinder U R, p.1.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
  filter_upwards [ht] with p hp
  funext v
  rw [fluct,fluct,extend_eq _ hp]

/-- Almost every velocity fibre of the original gas has finite
fluctuation energy. -/
theorem original_fibres (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) (R : ℝ) :
    ∀ᵐ p ∂cylinder U R, MemLp (fluct (e n) (G n) p.1.1 p.1.2) 2 volume := by
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hi : ∀ᵐ p ∂cylinder U R, SquareBound volume (fluct (e n) (extend U (G n)) p.1.1 p.1.2)
      (density (fluct (e n) (extend U (G n))) p.1) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mono hl ((control_extend h n hU).fibres hU))
  filter_upwards [original_profiles (e n) U R (G n),hi] with p he hh
  exact he ▸ hh.memLp

/-- The unextended microscopic component is square integrable. -/
theorem original_micro (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) (R : ℝ) :
    Integrable (fun p => field (residual (fluct (e n) (G n))) p ^ 2) (cylinder U R) := by
  refine (((control_extend h n hU).residual_int hU).mono_measure (cylinder_le U R)).congr ?_
  filter_upwards [original_profiles (e n) U R (G n)] with p hp
  simp only [field,residual,hp]

/-- Fluctuation after linearisation is measurable on a physical cylinder. -/
theorem difference_meas (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) (R : ℝ)
    (hq : Measurable q) (a : ℝ) :
    AEStronglyMeasurable (field (difference q a (e n) (G n))) (cylinder U R) := by
  let H := fluct (e n) (extend U (G n))
  have hc := control_extend h n hU
  have hp : Measurable (fun p : ST × Vel => Spectral.P (H p.1.1 p.1.2) p.2) := by
    convert hc.meas.sub hc.residual_meas using 1
    funext p
    simp only [Pi.sub_apply,field,residual,sub_sub_cancel,H]
  have hm : AEStronglyMeasurable
      (fun p : ST × Vel => Spectral.P (fluct (e n) (G n) p.1.1 p.1.2) p.2) (cylinder U R) := by
    refine hp.aestronglyMeasurable.congr ?_
    filter_upwards [original_profiles (e n) U R (G n)] with p hh
    exact congrArg (fun f => Spectral.P f p.2) hh
  have hd := defect_meas (h.solution n U hU) (measurable_const (a := (1:ℝ))) hq R
  convert hd.sub (hm.const_mul a) using 1
  funext p
  simp only [field,defect,difference,one_mul,Pi.sub_apply]

/-- Weighted square of the linearisation error on each cylinder. -/
def cost (W : Vel → ℝ) (q : ℝ → ℝ) (a ε : ℝ) (F : Gas) (p : ST × Vel) :=
  W p.2 * field (difference q a ε F) p ^ 2

/-- Pointwise domination by the clipped square and a macroscopic profile. -/
theorem cost_le {ε D : ℝ} {F : Gas} {p : ST × Vel} (hε : 0 < ε)
    (hz : 0 ≤ field F p) (hh : MemLp (fluct ε F p.1.1 p.1.2) 2 volume)
    (hw : 0 ≤ W p.2)
    (hb : ∀ z ≥ 0, q z ^ 2 ≤ D * min 1 ((Real.sqrt z - 1)^2)) (a : ℝ) :
    cost W q a ε F p ≤
      2*D * (W p.2 * clipped ε (fluct ε F) p) +
      2*a^2 * (density (fluct ε F) p.1 * (W p.2 * shape p.2 * M p.2)) := by
  let H := fluct ε F
  let b := Spectral.P (H p.1.1 p.1.2) p.2
  have ha : b^2 ≤ density H p.1 * modes p.2 := Spectral.P_pointwise hh p.2
  rw [modes_eq] at ha
  let u := sqrtM p.2 * q (field F p / M p.2) / ε
  have hu : u^2 ≤ D * clipped ε H p := by
    rw [clipped_eq hε,amplitude_ratio hε]
    dsimp only [u]
    rw [div_pow,mul_pow,sqrtM_sq]
    have he := mul_le_mul_of_nonneg_left (hb _ (div_nonneg hz (M_pos p.2).le))
      (div_nonneg (M_pos p.2).le (sq_nonneg ε))
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  change W p.2 * (u - a*b)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu hw,
    mul_le_mul_of_nonneg_left ha (mul_nonneg hw (sq_nonneg a)),
    mul_nonneg hw (sq_nonneg (u+a*b))]

/-- Every nonnegative temperate velocity weight gives a uniform
bound for the squared difference. -/
theorem cost_uniform (h : LerayEntropy.Family e G C) (hU : 0 ≤ U) (R : ℝ)
    (hq : Linearised q a) (hw : Function.HasTemperateGrowth W) (hn : ∀ v, 0 ≤ W v) :
    ∃ B : ℝ, ∀ n,
      Integrable (cost W q a (e n) (G n)) (cylinder U R) ∧
      (∫ p, cost W q a (e n) (G n) p ∂cylinder U R) ≤ B := by
  obtain ⟨D,hD,hd⟩ := hq.estimates
  obtain ⟨K,_,hk⟩ := clipped_integral h (Weight.of_growth hw hn) hU R
  let w := fun v => W v * shape v * M v
  have hi : Integrable w := integrable_mul_M (hw.mul shape_growth)
  refine ⟨2*D*K + 2*a^2*(U*C*∫ v, w v),fun n => ?_⟩
  let H := fluct (e n) (G n)
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have he := density_bounds h n hU
  have ht := (he.1.mono_measure hl).mul_prod hi
  have hj := ht.const_mul (2*a^2)
  have hf := (hk n).1.const_mul (2*D)
  have hb : ∀ᵐ p ∂cylinder U R, cost W q a (e n) (G n) p ≤
      2*D * (W p.2 * clipped (e n) H p) + 2*a^2 * (density H p.1 * w p.2) := by
    filter_upwards [field_nonnegative (h.solution n U hU) R,original_fibres h n hU R] with p hp hh
    exact cost_le (h.positive n) hp hh (hn _) (fun z hz => (hd z hz).1) a
  have hm : Integrable (cost W q a (e n) (G n)) (cylinder U R) := by
    refine (hf.add hj).mono' ((hw.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
      ((difference_meas h n hU R hq.meas a).pow 2)) ?_
    filter_upwards [hb] with p hp
    rw [cost,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _) (sq_nonneg _))]
    exact hp
  refine ⟨hm,(integral_mono_ae hm (hf.add hj) hb).trans ?_⟩
  rw [integral_add' hf hj,integral_const_mul,integral_const_mul,integral_prod_mul (density H) w]
  exact add_le_add (mul_le_mul_of_nonneg_left (hk n).2 (by positivity))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        ((integral_mono_measure hl (ae_of_all _ (density_nonneg _)) he.1).trans he.2)
        (integral_nonneg fun v =>
          mul_nonneg (mul_nonneg (hn _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (M_pos v).le))
      (by positivity))

end BoltzmannBlowup.Fluid.LerayMicro
