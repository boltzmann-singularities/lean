module

public import BoltzmannBlowup.Mild.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The joint estimate along a characteristic

For `eq:line` (2.2) in §2.2, `envelope_line_integral_on` combines the
separate gain and loss bounds in the normalised form used in the
manuscript. By exhausting `[0,∞)` with finite intervals,
`envelope_line_integral_Ici` gives the full time integral in (2.2).
The calculation of `gaussian_line_bound_univ` projects onto the
relative direction and integrates over the full real line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup

/-- The whole-line Gaussian estimate in the proof of (2.2). -/
theorem gaussian_line_bound_univ (Y u : Vel) (hu : u ≠ 0) :
    Integrable (fun s : ℝ => Real.exp (-‖Y + (1-s) • u‖ ^ 2)) ∧
    (∫ s : ℝ, Real.exp (-‖Y + (1-s) • u‖ ^ 2)) ≤ Real.sqrt Real.pi / ‖u‖ := by
  let a := 1 + inner ℝ Y u / ‖u‖ ^ 2
  let f := fun s : ℝ => Real.exp (-‖Y + (1-s) • u‖ ^ 2)
  let g := fun s : ℝ => Real.exp (-‖u‖ ^ 2 * s ^ 2)
  have hg : Integrable (fun s => g (s - a)) :=
    (integrable_exp_neg_mul_sq (sq_pos_of_pos (norm_pos_iff.mpr hu))).comp_sub_right a
  have hb (s : ℝ) : f s ≤ g (s - a) := by
    unfold f g
    rw [Real.exp_le_exp,neg_mul]
    exact neg_le_neg (line_projection Y u hu s)
  have hi : Integrable f := by
    have hm : Measurable f := by unfold f; fun_prop
    refine hg.mono' hm.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact hb s
  refine ⟨hi, (integral_mono hi hg hb).trans_eq ?_⟩
  rw [integral_sub_right_eq_self g a]
  unfold g
  rw [integral_gaussian,Real.sqrt_div Real.pi_pos.le,Real.sqrt_sq (norm_nonneg _)]

/-- The normalised sum appearing in (2.2), with an explicit bound
independent of the incoming phase point, time and potential. -/
theorem envelope_line_integral_on (T : ℝ) (k : Kernel) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) (Icc (0 : ℝ) T) ∧
    (∫ s in Icc (0 : ℝ) T, loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) ≤ Real.sqrt Real.pi * (16 * Real.pi) + 4096 := by
  have hW (s : ℝ) : envelope k s (flight t s x v) v = envelope k t x v := by
    rw [envelope,focus_on_line,envelope]
  obtain ⟨_,hl,hl'⟩ := envelope_loss_on_line_on T k t x v
  obtain ⟨_,hg,hg'⟩ := envelope_gain_on_line_on T k t x v
  have hd := hg.integrable.div_const (envelope k t x v)
  simp only [hW]
  refine ⟨hl.integrable.add hd, ?_⟩
  rw [integral_add hl hd,integral_div]
  exact add_le_add hl' ((div_le_iff₀ (envelope_pos k t x v)).mpr hg')

/-- Specialisation of `envelope_line_integral_on` to `[0,2]`. -/
theorem envelope_line_integral (k : Kernel) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) (Icc (0 : ℝ) 2) ∧
    (∫ s in Icc (0 : ℝ) 2, loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) ≤ Real.sqrt Real.pi * (16 * Real.pi) + 4096 :=
  envelope_line_integral_on 2 k t x v

/-- A uniform bound on compact time intervals passes to the entire
forward half-line for nonnegative integrands. -/
theorem line_integral_Ici_of_Icc {F : ℝ → ℝ} {C : ℝ}
    (hn : ∀ s, 0 ≤ F s)
    (h : ∀ T : ℝ, 0 ≤ T → IntegrableOn F (Icc 0 T) ∧ (∫ s in Icc 0 T, F s) ≤ C) :
    IntegrableOn F (Ici 0) ∧ (∫ s in Ici 0, F s) ≤ C := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hc : AECover μ atTop (fun n : ℕ => Iic (n : ℝ)) :=
    aecover_Iic tendsto_natCast_atTop_atTop
  have hfin (n : ℕ) : IntegrableOn F (Iic (n : ℝ)) μ ∧
      (∫ s in Iic (n : ℝ), F s ∂μ) ≤ C := by
    unfold IntegrableOn μ
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici]
    exact h n (Nat.cast_nonneg _)
  have hb := Eventually.of_forall (f := atTop) fun n => (hfin n).2
  have hi := hc.integrable_of_integral_bounded_of_nonneg_ae C
    (fun n => (hfin n).1) (ae_of_all _ hn) hb
  exact ⟨hi, le_of_tendsto (hc.integral_tendsto_of_countably_generated hi) hb⟩

/-- The normalised line integral on the entire half-line in `eq:line` (2.2). -/
theorem envelope_line_integral_Ici (k : Kernel) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) (Ici (0 : ℝ)) ∧
    (∫ s in Ici (0 : ℝ), loss k (envelope k) s (flight t s x v) v +
      gain k (envelope k) (envelope k) s (flight t s x v) v /
        envelope k s (flight t s x v) v) ≤ Real.sqrt Real.pi * (16 * Real.pi) + 4096 := by
  refine line_integral_Ici_of_Icc ?_ fun T _ => envelope_line_integral_on T k t x v
  intro s
  have hw (w : Vel) := (envelope_pos k s (flight t s x v) w).le
  exact add_nonneg
    (integral_nonneg fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw w))
    (div_nonneg (gain_nonneg k v hw hw) (hw v))

private theorem line_shift (T s t : ℝ) (x v : Vel) :
    flight T s (flight t T x v) v = flight t s x v := by
  unfold flight
  module

variable {k : Kernel} {R : ℝ} {f : Gas}

private theorem GasBall.loss_line_Ici (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (Ici 0) ∧
    (∫ s in Ici 0, loss k f s (flight t s x v) v) ≤ SmallData.lineConstant * R := by
  refine line_integral_Ici_of_Icc (fun s => hf.loss_nonneg s _ _) fun T _ => ?_
  refine ⟨hf.loss_line_integrable_on T t x v, ?_⟩
  have hb := integrated_abs_loss_on T k hf.1 (hf.bound_on T) hf.radius_nonneg
    (le_refl 0) (le_refl T) (flight t T x v) v
  simpa only [line_shift, abs_of_nonneg (hf.loss_nonneg _ _ _)] using hb

/-- Integrability of the frequency along the entire forward characteristic. -/
theorem GasBall.loss_line_integrable_Ici (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (Ici 0) :=
  (hf.loss_line_Ici t x v).1

/-- Uniform bound for the frequency integrated over the forward characteristic. -/
theorem GasBall.loss_line_bound_Ici (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    (∫ s in Ici 0, loss k f s (flight t s x v) v) ≤ SmallData.lineConstant * R :=
  (hf.loss_line_Ici t x v).2

private theorem GasBall.gain_line_Ici (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f f s (flight t s x v) v) (Ici 0) ∧
    (∫ s in Ici 0, gain k f f s (flight t s x v) v) ≤
      SmallData.lineConstant * R * R * envelope k t x v := by
  refine line_integral_Ici_of_Icc (fun s => hf.gain_nonneg s _ _) fun T _ => ?_
  refine ⟨hf.gain_line_integrable_on T t x v, ?_⟩
  have hb := integrated_abs_gain_on T k hf.1 hf.1 (hf.bound_on T) (hf.bound_on T)
    hf.radius_nonneg hf.radius_nonneg (le_refl 0) (le_refl T) (flight t T x v) v
  simpa only [line_shift, abs_of_nonneg (hf.gain_nonneg _ _ _), envelope, focus_on_line] using hb

/-- Integrability of the gain along the entire forward characteristic. -/
theorem GasBall.gain_line_integrable_Ici (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f f s (flight t s x v) v) (Ici 0) :=
  (hf.gain_line_Ici t x v).1

/-- Uniform bound for the gain integrated over the forward characteristic. -/
theorem GasBall.gain_line_bound_Ici (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    (∫ s in Ici 0, gain k f f s (flight t s x v) v) ≤
      SmallData.lineConstant * R * R * envelope k t x v :=
  (hf.gain_line_Ici t x v).2

end BoltzmannBlowup
