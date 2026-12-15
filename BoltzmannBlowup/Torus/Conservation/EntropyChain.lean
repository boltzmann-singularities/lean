module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The chain rule for `u log u` along an integrated equation

The chain rule along characteristics in the entropy paragraph of §2.5, for
the integrated form of `eq:boltz` (1.1). If `u(t) = u₀ + ∫₀ᵗ r` with `r`
integrable and `u` bounded below by a positive constant, then `u log u` is
absolutely continuous and `u(T) log u(T) - u₀ log u₀ = ∫₀ᵀ (1 + log u) r`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Interval

namespace BoltzmannBlowup.Torus

/-- The chain rule for `u log u` along `u(t) = u₀ + ∫₀ᵗ r`. -/
theorem entropy_chain {u0 T m : ℝ} {r : ℝ → ℝ} (hT : 0 ≤ T) (hr : IntegrableOn r (Icc 0 T))
    (hm : 0 < m) (hpos : ∀ t ∈ Icc 0 T, m ≤ u0 + ∫ s in Icc 0 t, r s) :
    (u0 + ∫ s in Icc 0 T, r s) * Real.log (u0 + ∫ s in Icc 0 T, r s) - u0 * Real.log u0 =
      ∫ s in Icc 0 T, (1 + Real.log (u0 + ∫ τ in Icc 0 s, r τ)) * r s := by
  let U : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r s
  have hrI : IntervalIntegrable r volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr
  have hUI (t : ℝ) (ht : t ∈ Icc 0 T) : ∫ s in Icc 0 t, r s = U t := by
    simp only [U]
    rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  have hU0 : U 0 = 0 := intervalIntegral.integral_same
  have hUac : AbsolutelyContinuousOnInterval U 0 T :=
    hrI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have huIcc : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  -- bounds on the range
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Icc 0 T, U t ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (huIcc ▸ hUac.continuousOn)).bddAbove
    exact ⟨M, fun t ht => hM ⟨t, ht, rfl⟩⟩
  let S : Set ℝ := Icc (m - u0) M
  have hmaps : MapsTo U (uIcc 0 T) S := by
    intro t ht
    rw [huIcc] at ht
    have := hpos t ht
    rw [hUI t ht] at this
    exact ⟨by linarith, hM t ht⟩
  let φ : ℝ → ℝ := fun x => (u0 + x) * Real.log (u0 + x)
  have hφ : ContDiffOn ℝ 1 φ S := by
    have hne : ∀ x ∈ S, u0 + x ≠ 0 := fun x hx => by
      have := hx.1; exact (by linarith : (0 : ℝ) < u0 + x).ne'
    refine (contDiffOn_const.add contDiffOn_id).mul ?_
    exact (Real.contDiffOn_log.comp (contDiffOn_const.add contDiffOn_id) (fun x hx => hne x hx))
  obtain ⟨K, hK⟩ := hφ.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  have hGac : AbsolutelyContinuousOnInterval (φ ∘ U) 0 T :=
    hK.comp_absolutelyContinuousOnInterval hmaps hUac
  have hftc := hGac.integral_deriv_eq_sub
  have hderiv : ∀ᵐ x, x ∈ Ι 0 T → deriv (φ ∘ U) x = (1 + Real.log (u0 + U x)) * r x := by
    filter_upwards [hrI.ae_hasDerivAt_integral] with x hx hxI
    have hxc : x ∈ uIcc 0 T := uIoc_subset_uIcc hxI
    have hd := hx hxc 0 left_mem_uIcc
    have hpos' : u0 + U x ≠ 0 := by
      have := (hmaps hxc).1; exact (by linarith : (0 : ℝ) < u0 + U x).ne'
    have hφd : HasDerivAt φ (Real.log (u0 + U x) + 1) (U x) := by
      have h1 := Real.hasDerivAt_mul_log hpos'
      have h2 := (hasDerivAt_id (U x)).const_add u0
      have h3 := h1.comp (U x) h2
      simp only [mul_one] at h3
      exact h3
    rw [(hφd.comp x hd).deriv]
    ring
  rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc] at hftc
  have hT' : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  rw [hUI T hT']
  simp only [Function.comp, φ, hU0, add_zero] at hftc
  rw [← hftc]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  simp only [hUI s ⟨hs.1, hs.2.trans le_rfl⟩]

end BoltzmannBlowup.Torus
