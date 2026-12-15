module

public import BoltzmannBlowup.Fluid.LerayMicro.MomentFibre

/-!
# Approximation of the acoustic endpoint terms

Remark 4 (`sec:conclude`). On every ball the truncated momentum and
pressure are close to their linearised values in L¹, uniformly over
all physical times. In particular the estimate holds at both endpoints
of every time interval used in the weak balance.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Endpoint

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy Source

variable {e : ℕ → ℝ} {F : ℕ → Gas} {W : Vel → ℝ} {C U R t : ℝ}

/-- Measurability of the observed moment on every time slice. -/
theorem moment_meas (h : LerayEntropy.Family e F C) (hw : Measurable W)
    (n : ℕ) (ht : 0 ≤ t) :
    Measurable (fun x => moment (e n) (F n) W (t,x)) := by
  have hf := (h.solution n t ht).slice_measurable ⟨ht,le_rfl⟩
  have hm : Measurable (fun z : Phase => M z.2) := continuous_M.measurable.comp measurable_snd
  have he := hm.mul (beta_meas.comp (hf.div hm))
  have hw' : Measurable (fun z : Phase => W z.2 * cutoff (e n) z.2) :=
    (hw.mul (cutoff_smooth (e n)).continuous.measurable).comp measurable_snd
  exact ((he.mul hw').stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _

/-- At each time the velocity estimates apply for almost all positions. -/
theorem fibre_ae (h : LerayEntropy.Family e F C) (hw : W = energy ∨ ∃ j, W = coord j)
    (n : ℕ) (ht : 0 ≤ t) :
    ∀ᵐ x, Integrable (observed W (e n) (F n) t x) ∧
      |moment (e n) (F n) W (t,x) - linear W (fluct (e n) (F n)) t x| ≤
        (20 * coefficient (e n) + e n^2) * density (fluct (e n) (F n)) (t,x) +
          e n^2 * ∫ v, tail W v := by
  have hf := h.solution n t ht
  have hm := hf.slice_measurable ⟨ht,le_rfl⟩
  have hi := h.fluct_slice n ht
  filter_upwards [Measure.ae_ae_of_ae_prod (hf.nonnegative _ ⟨ht,le_rfl⟩),
    hi.int.prod_right_ae] with x hx hx'
  have hm' : Measurable (F n t x) :=
    hm.comp (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  have hh : Measurable (fluct (e n) (F n) t x) :=
    hi.meas.comp (f := fun v => (x,v)) (measurable_const.prodMk measurable_id)
  exact fibre (h.positive n) hm' hx ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr hx') hw

/-- A time-independent bound for the L¹ error on a fixed ball. -/
def amount (R C : ℝ) (W : Vel → ℝ) (ε : ℝ) :=
  (20 * coefficient ε + ε^2) * C + (BV R).real univ * (ε^2 * ∫ v, tail W v)

/-- The explicit error bound is continuous as ε tends to zero. -/
theorem amount_zero (h : LerayEntropy.Family e F C) (R : ℝ) (W : Vel → ℝ) :
    Tendsto (fun n => amount R C W (e n)) atTop (𝓝 0) := by
  have he : Continuous (amount R C W) := by unfold amount coefficient; fun_prop
  simpa only [Function.comp_def,amount,coefficient,Real.sqrt_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,zero_mul,zero_add] using he.continuousAt.tendsto.comp h.small

/-- Integration of the velocity approximation error on a fixed ball. -/
theorem integrated (h : LerayEntropy.Family e F C) (hw : W = energy ∨ ∃ j, W = coord j)
    (R : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    Integrable (fun x => moment (e n) (F n) W (t,x)) (BV R) ∧
    (∫ x, |moment (e n) (F n) W (t,x) - linear W (fluct (e n) (F n)) t x| ∂BV R)
      ≤ amount R C W (e n) := by
  let H := fluct (e n) (F n)
  let m := fun x => moment (e n) (F n) W (t,x)
  let d := fun x => density H (t,x)
  let L := 20 * coefficient (e n) + e n ^ 2
  have hg := (mode hw).growth
  have hl : BV R ≤ volume := Measure.restrict_le_self
  obtain ⟨_,_,hb⟩ := linear_energy h hg
  have hh := hb n t ht
  have hm := moment_meas h hg.1.continuous.measurable n ht
  have hs := h.fluct_slice n ht
  have hi : Integrable d := hs.int.integral_prod_left
  have hj := (hi.mono_measure hl).const_mul L
  have hk : Integrable (fun _ => e n ^ 2 * ∫ v, tail W v) (BV R) := integrable_const _
  have he : ∀ᵐ x ∂BV R, ‖m x - linear W H t x‖ ≤
      L * d x + e n ^ 2 * ∫ v, tail W v := by
    filter_upwards [ae_mono hl (fibre_ae h hw n ht)] with x hx
    rw [Real.norm_eq_abs]
    exact hx.2
  have hd : Integrable (m - linear W H t) (BV R) :=
    (hj.add hk).mono' (hm.sub hh.meas).aestronglyMeasurable he
  have hm' : Integrable m (BV R) := by
    have hh' : Integrable (linear W H t) (BV R) :=
      (hh.memLp.mono_measure hl).integrable (by norm_num)
    simpa only [sub_add_cancel] using hd.add hh'
  refine ⟨hm',?_⟩
  have hbound := integral_mono_ae hd.norm (hj.add hk) he
  simp only [Pi.sub_apply,Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  rw [integral_add' hj hk,integral_const_mul,integral_const,smul_eq_mul]
  have he' : (∫ x, d x) ≤ C := (integral_prod _ hs.int).symm.trans_le hs.le
  have hL : 0 ≤ L := by
    have := h.positive n
    unfold L coefficient
    positivity
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((integral_mono_measure hl (ae_of_all _ fun _ => density_nonneg ..) hi).trans he') hL) le_rfl

end BoltzmannBlowup.Fluid.LerayMicro.Endpoint

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayMicro.Endpoint

variable {e : ℕ → ℝ} {F : ℕ → Gas} {W : Vel → ℝ} {C R : ℝ}

/-- The observed pressure and momentum agree with their leading
moments up to a spatial L¹ error vanishing uniformly in time. -/
theorem Family.moment (h : Family e F C)
    (hw : W = Dynamic.energy ∨ ∃ j, W = Dynamic.coord j) (_hR : 0 ≤ R) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 ≤ δ n) ∧
    ∀ n t, 0 ≤ t → Integrable (fun x => Dynamic.moment (e n) (F n) W (t,x)) (BV R) ∧
      (∫ x, |Dynamic.moment (e n) (F n) W (t,x) -
        ∫ v, 2 * sqrtM v * fluct (e n) (F n) t x v * W v| ∂BV R) ≤ δ n := by
  refine ⟨fun n => amount R C W (e n),amount_zero h R W,fun n => ?_,fun n _ ht =>
    integrated h hw R n ht⟩
  exact (integral_nonneg fun _ => abs_nonneg _).trans (integrated h hw R n le_rfl).2

end BoltzmannBlowup.Fluid.LerayEntropy
