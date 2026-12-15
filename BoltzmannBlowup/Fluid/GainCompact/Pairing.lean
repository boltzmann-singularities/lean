module

public import BoltzmannBlowup.Fluid.GainCompact.Net

/-!
# Comparing smoothed gains through velocity tests

Remark 4 after `sec:conclude`. Polarising the difference of two
gains puts the difference of the inputs in one factor. After
collision exchange, the inner integral is precisely its pairing
with a probe. Uniform approximation of these probes by finitely
many tests gives a pointwise estimate on the smoothed gains.
The main declarations are `smooth_difference` and `smooth_comparison`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.GainCompact

variable {A B R η δ : ℝ} {k f g ψ : Vel → ℝ}

namespace Confined

/-- Differences remain confined to the same support. -/
theorem sub (hf : Confined B R f) (hg : Confined B R g) : Confined (B + B) R (f - g) :=
  ⟨hf.meas.sub hg.meas,fun v => (abs_sub _ _).trans (add_le_add (hf.bound v) (hg.bound v)),
    fun v hv => by simp [hf.outside _ hv, hg.outside _ hv]⟩

/-- Sums remain confined to the same support. -/
theorem add (hf : Confined B R f) (hg : Confined B R g) : Confined (B + B) R (f + g) :=
  ⟨hf.meas.add hg.meas,fun v => (abs_add_le _ _).trans (add_le_add (hf.bound v) (hg.bound v)),
    fun v hv => by simp [hf.outside _ hv, hg.outside _ hv]⟩

/-- A test needs to be bounded only on the support of the data. -/
theorem pair_bound (hf : Confined B R f) (hη : 0 ≤ η)
    (hψ : ∀ v, ‖v‖ ≤ R → |ψ v| ≤ η) :
    |∫ v, f v * ψ v| ≤ size R * B * η := by
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hf.int.abs.mul_const η) (ae_of_all _ fun v => ?_)).trans ?_
  · dsimp only
    rw [abs_mul]
    by_cases hv : ‖v‖ ≤ R
    · exact mul_le_mul_of_nonneg_left (hψ v hv) (abs_nonneg _)
    · simp [hf.outside v (lt_of_not_ge hv)]
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hf.mass_le hη

/-- Integrability against continuous compactly supported tests. -/
theorem test_int (hf : Confined B R f) (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun v => f v * ψ v) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  exact hf.int.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hC)

/-- Estimate an arbitrary probe by the nearest compact test. -/
theorem probe_pair (hf : Confined B R f) (hg : Confined B R g)
    (hk : Continuous k) (hb : ∀ y, |k y| ≤ A) (hη : 0 ≤ η) (p : Vel × Vel)
    (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    (he : ∀ v : Vel, ‖v‖ ≤ R → |probe k p v - ψ v| ≤ η)
    (ht : |(∫ v, f v * ψ v) - ∫ v, g v * ψ v| ≤ δ) :
    |∫ v, (f - g) v * probe k p v| ≤ size R * (B + B) * η + δ := by
  have hu := hf.sub hg
  have hi := hu.int.mul_bdd (probe_continuous_right hk hb p).aestronglyMeasurable
    (c := A) (ae_of_all _ (probe_bound hb p))
  have hj := hu.test_int hc hs
  have hp := hu.pair_bound (ψ := fun v => probe k p v - ψ v) hη he
  simp only [mul_sub] at hp
  rw [integral_sub hi hj] at hp
  rw [← integral_sub (hf.test_int hc hs) (hg.test_int hc hs)] at ht
  simp only [← sub_mul] at ht
  have htri (x y : ℝ) : |x| ≤ |x - y| + |y| := by
    simpa only [sub_zero] using abs_sub_le x y 0
  exact (htri _ _).trans (add_le_add hp ht)

end Confined

private theorem smooth_pair (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f) (hg : Integrable g) (hk : Continuous k) (hb : ∀ y, |k y| ≤ A) (u : Vel) :
    smooth k (Qplus f g) u = ∫ w, g w * (∫ v, f v * probe k (u,w) v) := by
  let h (v : Vel) := k (v - u)
  have hm : Measurable h := by unfold h; fun_prop
  have bh (y : Vel) : |h y| ≤ A := hb _
  have hi : Integrable (fun q : Vel × Vel => f q.1 * g q.2 * angle h q)
      (volume.prod volume) :=
    (hf.mul_prod hg).mul_bdd (measurable_angle hm).aestronglyMeasurable
      (c := A) (ae_of_all _ fun q => angle_bound bh q)
  refine (dual mf mg hf hg hm bh).trans ?_
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  change f v * g w * angle h (v,w) = g w * (f v * angle h (v,w))
  ring

/-- Polarised identity for the smoothed gain. -/
theorem smooth_difference (hf : Confined B R f) (hg : Confined B R g)
    (hk : Continuous k) (hb : ∀ y, |k y| ≤ A) (u : Vel) :
    smooth k (Qplus f f) u - smooth k (Qplus g g) u =
      ∫ w, (f + g) w * (∫ v, (f - g) v * probe k (u,w) v) := by
  have hu (p : Vel → ℝ) (hp : Integrable p) :
      Integrable (fun v => Qplus p p v * k (v - u)) :=
    (integrable_gain hp hp).mul_bdd (hk.measurable.comp
      (measurable_id.sub_const _)).aestronglyMeasurable (c := A) (ae_of_all _ fun v => hb _)
  refine Eq.trans ?_ (smooth_pair (hf.sub hg).meas (hf.add hg).meas
    (hf.sub hg).int (hf.add hg).int hk hb u)
  rw [smooth, smooth, smooth, ← integral_sub (hu _ hf.int) (hu _ hg.int)]
  apply integral_congr_ae
  filter_upwards [Moments.gain_int_ae hf.int hf.int, Moments.gain_int_ae hg.int hg.int,
    Moments.gain_int_ae hf.int hg.int, Moments.gain_int_ae hg.int hf.int] with v hff hgg hfg hgf
  rw [← sub_mul, Mild.Qplus_difference hff hgg hfg hgf]

/-- Finite velocity tests control the smoothed gains pointwise on
the ball containing both unsmoothed gains. -/
theorem smooth_comparison (hk : Continuous k) (hb : ∀ y, |k y| ≤ A)
    (hR : 0 < R) (hη : 0 < η) (B : ℝ) :
    ∃ S : Finset (Vel → ℝ), (∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) ∧
      ∀ f g : Vel → ℝ, Confined B R f → Confined B R g →
        (∀ ψ ∈ S, |(∫ v, f v * ψ v) - ∫ v, g v * ψ v| ≤ η) →
          ∀ u : Vel, ‖u‖ ≤ 2 * R → |smooth k (Qplus f f) u - smooth k (Qplus g g) u| ≤
            size R * (B + B) * (size R * (B + B) * η + η) := by
  obtain ⟨S,hS,hs⟩ := finite_probes hk hb hR hη
  refine ⟨S,hS,fun f g hf hg ht u hu => ?_⟩
  rw [smooth_difference hf hg hk hb]
  have hB := hf.nonneg
  have hl := size_nonneg R
  refine (hf.add hg).pair_bound (by positivity) (fun w hw => ?_)
  obtain ⟨ψ,hψ,he⟩ := hs u w hu hw
  exact hf.probe_pair hg hk hb hη.le (u,w) (hS ψ hψ).1 (hS ψ hψ).2 he (ht ψ hψ)

end BoltzmannBlowup.Fluid.GainCompact
