module

public import BoltzmannSoft.Comparison.Data

/-!
# The mixed loss estimate for mass-preserving competitors

Section 2.3 of Theorem 1 (`theo:main`) exchanges the two velocities in
the mixed loss of (1.1), `eq:be`. The uniform bound on the frequency of
the first gas pays for the integral. Only finite mass is required for
the second gas.

Main declarations `velocity_sink_bound` and `phase_sink_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Comparison

/-- A time slice of phase space density, in the order space, velocity. -/
def slice (f : Gas) (t : ℝ) (z : Vel × Vel) : ℝ := f t z.1 z.2

/-- The phase integral at a fixed time. -/
def total (f : Gas) (t : ℝ) : ℝ :=
  ∫ z : Vel × Vel, slice f t z ∂volume.prod volume

/-- The loss term with two possibly different inputs. -/
def sink (k : Kernel) (f h : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  f t x v * loss k h t x v

variable {k : Kernel} {f h : Gas} {t C : ℝ}

/-- Measurability on each time slice. -/
theorem slice_measurable (hf : BorelGas f) (t : ℝ) : Measurable (slice f t) :=
  Measurable.comp hf (show Measurable (fun z : Vel × Vel => (t,z)) by fun_prop)

/-- Measurability of phase integrals in the time parameter. -/
theorem total_measurable (hf : BorelGas f) : Measurable (total f) :=
  ((show Measurable (fun z : ℝ × Vel × Vel => slice f z.1 z.2) from hf).stronglyMeasurable.integral_prod_right'
    (ν := volume.prod volume)).measurable

/-- Nonnegativity of the loss term. -/
theorem sink_nonneg (k : Kernel) (hf : ∀ x v, 0 ≤ f t x v)
    (hh : ∀ x v, 0 ≤ h t x v) (x v : Vel) : 0 ≤ sink k f h t x v :=
  mul_nonneg (hf x v) (integral_nonneg fun w =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hh x w))

/-- The velocity-pair integral defining the mixed loss can be evaluated
in either order. The frequency bound on the first gas pays for the
whole integral, using only finite mass of the second gas. -/
theorem velocity_sink_bound {x : Vel} (hf : Measurable (f t x)) (hh : Measurable (h t x))
    (hn : ∀ v, 0 ≤ f t x v) (hp : ∀ v, 0 ≤ h t x v)
    (hi : ∀ w : Vel, Integrable (fun v : Vel => ‖w - v‖ ^ k.γ * f t x v))
    (hb : ∀ w, loss k f t x w ≤ C) (hj : Integrable (h t x)) :
    Integrable (sink k f h t x) ∧
      (∫ v, sink k f h t x v) = (∫ w, h t x w * loss k f t x w) ∧
      (∫ v, sink k f h t x v) ≤ C * ∫ w, h t x w := by
  let F := fun p : Vel × Vel => f t x p.1 * (‖p.1 - p.2‖ ^ k.γ * h t x p.2)
  have hm : Measurable F :=
    (hf.comp measurable_fst).mul
      ((show Measurable (fun p : Vel × Vel => ‖p.1 - p.2‖ ^ k.γ) by fun_prop).mul
        (hh.comp measurable_snd))
  have hu (v w : Vel) : F (v,w) = h t x w * (‖w - v‖ ^ k.γ * f t x v) := by
    unfold F
    rw [norm_sub_rev w v]
    ring
  have hl (w : Vel) : 0 ≤ loss k f t x w :=
    integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn _)
  have hz (w : Vel) :
      (∫ v : Vel, F (v,w)) = h t x w * loss k f t x w := by
    simp only [hu, integral_const_mul, loss]
  have hnF (v w : Vel) : ‖F (v,w)‖ = F (v,w) := by
    rw [Real.norm_of_nonneg (mul_nonneg (hn v)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hp w)) : 0 ≤ F (v,w))]
  have hle (w : Vel) : h t x w * loss k f t x w ≤ C * h t x w :=
    (mul_le_mul_of_nonneg_left (hb w) (hp w)).trans_eq (mul_comm _ _)
  have hprod : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun w => ((hi w).const_mul (h t x w)).congr
        (Eventually.of_forall fun v => (hu v w).symm)
    · refine (hj.const_mul C).mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards with w
      simp only [hnF, hz, Real.norm_of_nonneg (mul_nonneg (hp w) (hl w))]
      exact hle w
  have he (v : Vel) : (∫ w : Vel, F (v,w)) = sink k f h t x v := by
    simp only [F, integral_const_mul, sink, loss]
  have hleft : Integrable (sink k f h t x) :=
    hprod.integral_prod_left.congr (Eventually.of_forall he)
  have hright : Integrable (fun w : Vel => h t x w * loss k f t x w) :=
    hprod.integral_prod_right.congr (Eventually.of_forall hz)
  have heq : (∫ v, sink k f h t x v) = ∫ w, h t x w * loss k f t x w := by
    rw [← integral_congr_ae (Eventually.of_forall he), ← integral_prod F hprod,
      integral_prod_symm F hprod]
    exact integral_congr_ae (Eventually.of_forall hz)
  refine ⟨hleft, heq, heq.le.trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hright (hj.const_mul C) hle

/-- After spatial integration the mixed term is bounded by a velocity-
uniform frequency bound times the mass of the second gas. -/
theorem phase_sink_bound (hf : BorelGas f) (hh : BorelGas h)
    (hs : BorelGas (sink k f h))
    (hn : ∀ x v, 0 ≤ f t x v) (hp : ∀ x v, 0 ≤ h t x v)
    (hi : ∀ x w : Vel, Integrable (fun v : Vel => ‖w - v‖ ^ k.γ * f t x v))
    (hb : ∀ x w, loss k f t x w ≤ C)
    (hj : Integrable (slice h t) (volume.prod volume)) :
    Integrable (slice (sink k f h) t) (volume.prod volume) ∧
      total (sink k f h) t ≤ C * total h t := by
  have hm := slice_measurable hs t
  have hx (x : Vel) : Measurable (fun v : Vel => (x,v)) := by fun_prop
  have ha := hj.prod_right_ae.mono fun x hI =>
    velocity_sink_bound (f := f) (h := h) (t := t) (x := x)
      ((slice_measurable hf t).comp (hx x)) ((slice_measurable hh t).comp (hx x))
      (hn x) (hp x) (hi x) (hb x) hI
  have hmaj := hj.integral_prod_left.const_mul C
  have hI : Integrable (slice (sink k f h) t) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ha.mono fun _ hu => hu.1, hmaj.mono' hm.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
    filter_upwards [ha] with x hu
    have he (w : Vel) : ‖slice (sink k f h) t (x,w)‖ = slice (sink k f h) t (x,w) :=
      Real.norm_of_nonneg (sink_nonneg k hn hp x w)
    have hn' : 0 ≤ ∫ w : Vel, slice (sink k f h) t (x,w) :=
      integral_nonneg fun w => sink_nonneg k hn hp x w
    simp only [he, Real.norm_of_nonneg hn']
    exact hu.2.2
  refine ⟨hI, ?_⟩
  unfold total
  rw [integral_prod _ hI, integral_prod _ hj, ← integral_const_mul]
  exact integral_mono_ae hI.integral_prod_left hmaj (ha.mono fun _ hu => hu.2.2)

end BoltzmannSoft.Comparison
