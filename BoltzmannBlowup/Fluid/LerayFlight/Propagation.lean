module

public import BoltzmannBlowup.Fluid.LerayFlight.Expansion

/-!
# Propagation of integrated acoustic observations

The term linear in the shift tends to zero by the static acoustic
cancellation. Repeated bisection of a fixed shift then proves
invariance in the limit for every fixed translation of the profile,
as used in Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {e : ℕ → ℝ} {p : ℕ → Scalar} {u : ℕ → Field} {a b k T U : ℝ} {g : ℝ → ℝ}

private theorem subdivision {f : ℕ → ℝ → ℝ} {K : ℝ}
    (h : ∀ d ∈ Icc 0 T, ∀ s > (0:ℝ), d+s ∈ Icc 0 T →
      ∀ η > (0:ℝ), ∀ᶠ n in atTop, |f n (d+s) - f n d| ≤ K*s^2 + η)
    (m : ℕ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a < b)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, |f n b - f n a| ≤ K*(b-a)^2 / 2^m + η := by
  induction m generalizing a b η with
  | zero =>
    have hh : a + (b-a) ∈ Icc 0 T := by simpa only [add_sub_cancel] using hb
    simpa only [add_sub_cancel,pow_zero,div_one] using
      h a ha (b-a) (sub_pos.mpr hab) hh η hη
  | succ m ih =>
    let c := (a+b)/2
    have hac : a < c := by unfold c; linarith only [hab]
    have hcb : c < b := by unfold c; linarith only [hab]
    have hc : c ∈ Icc 0 T := ⟨ha.1.trans hac.le,hcb.le.trans hb.2⟩
    filter_upwards [ih ha hc hac (η/2) (half_pos hη),ih hc hb hcb (η/2) (half_pos hη)]
      with n hn hl
    refine (abs_sub_le _ (f n c) _).trans ((add_le_add hl hn).trans_eq ?_)
    unfold c
    rw [pow_succ]
    ring

/-- If the increment over any fixed interval is eventually bounded by
a multiple of its length squared plus an arbitrarily small number, the
difference at the endpoints tends to zero. -/
theorem shift_invariance {f : ℕ → ℝ → ℝ} {K : ℝ} (hT : 0 ≤ T)
    (h : ∀ d ∈ Icc 0 T, ∀ s > (0:ℝ), d+s ∈ Icc 0 T →
      ∀ η > (0:ℝ), ∀ᶠ n in atTop, |f n (d+s) - f n d| ≤ K*s^2 + η) :
    Tendsto (fun n => f n T - f n 0) atTop (𝓝 0) := by
  rcases hT.eq_or_lt with he | ht
  · simp only [← he,sub_self]
    exact tendsto_const_nhds
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hlim : Tendsto (fun m : ℕ => K*T^2 / 2^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨m,hm⟩ := (hlim.eventually_lt_const (half_pos hη)).exists
  filter_upwards [subdivision h m ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht (η/2) (half_pos hη)]
    with n hn
  rw [Real.dist_eq,sub_zero]
  rw [sub_zero] at hn
  linarith only [hm,hn]

/-- Invariance of the time-integrated observation under any fixed
outward shift, in the small Knudsen number limit. -/
theorem Acoustic.propagation (h : Acoustic e p u) (hU : 0 < U) (hg : Annular a b g)
    (hk : k^2 = 5/3) (y : Vel) (hT : 0 ≤ T) :
    Tendsto (fun n => observation U k y (p n) (u n) (outward T g) -
      observation U k y (p n) (u n) g) atTop (𝓝 0) := by
  obtain ⟨K,_,hh⟩ := h.expansion hg hT k y
  let f (n : ℕ) (d : ℝ) := observation U k y (p n) (u n) (outward d g)
  have h₀ : outward 0 g = g := by ext r; simp [outward]
  suffices Tendsto (fun n => f n T - f n 0) atTop (𝓝 0) by
    simpa only [f,h₀] using this
  refine shift_invariance (K := K*U) hT ?_
  intro d hd s hs hl η hη
  have hv := hg.outward hd
  have hw := hg.outward hl
  have ht := (h.radial_cancellation hU hv hk y).const_mul (2*s)
  rw [mul_zero] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht η hη] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  let x := observe k y (p n) (u n) (outward d g)
  let z := observe k y (p n) (u n) (outward (d+s) g)
  let q := observe k y (p n) (u n) (deriv (outward d g))
  let R (t : ℝ) := z t ^ 2 - x t ^ 2 + 2*s*(x t * q t)
  have hr : |∫ t in Icc 0 U, R t| ≤ K*U*s^2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K*s^2) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t hmem
      rw [Real.norm_eq_abs]
      exact hh d hd s hs hl n t hmem.1
    · rw [measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le hU.le,sub_zero]
      ring
  have hi : Integrable (fun t => z t ^ 2 - x t ^ 2) (volume.restrict (Icc 0 U)) :=
    (h.observe_sq hU.le hw k y n).integrable.sub (h.observe_sq hU.le hv k y n).integrable
  have hj : Integrable (fun t => x t * q t) (volume.restrict (Icc 0 U)) :=
    h.observe_product hU.le hv hv.diff k y n
  have he : (∫ t in Icc 0 U, R t) =
      f n (d+s) - f n d + 2*s*(∫ t in Icc 0 U, x t*q t) := by
    unfold R
    rw [integral_add hi (hj.const_mul _),integral_const_mul]
    unfold x z
    rw [integral_sub (h.observe_sq hU.le hw k y n).integrable
      (h.observe_sq hU.le hv k y n).integrable]
    rfl
  rw [he] at hr
  rw [← add_sub_cancel_right (f n (d+s) - f n d) (2*s*(∫ t in Icc 0 U, x t*q t))]
  exact (abs_sub _ _).trans (add_le_add hr hn.le)


end BoltzmannBlowup.Fluid.LerayFlight
