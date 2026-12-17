module

public import Boltzmann.Data.Line
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integral Gronwall estimate through the focus

The growth coefficient in `eq:mom` (5.1) need only be integrable. We prove
`gronwall` directly from the absolute continuity of two primitives. The moment
itself only needs to satisfy an upper integral estimate.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Set Filter

private theorem absolutelyContinuous_exp {g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 2) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (g t)) 0 2 := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  have hc : ContDiffOn ℝ 1 Real.exp (Icc (-C) C) := Real.contDiff_exp.contDiffOn
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  apply hK.comp_absolutelyContinuousOnInterval _ hg
  intro t ht
  exact abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (hC t ht))

/-- An integral form of Gronwall allowing a time-dependent, integrable growth
coefficient. All estimates are uniform on the closed time slab. -/
theorem gronwall {q g M : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hq : IntervalIntegrable q volume 0 2)
    (hg : IntervalIntegrable g volume 0 2) (hg0 : ∀ t, 0 ≤ g t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 2, M t ≤ B + ∫ z in (0 : ℝ)..t, q z)
    (hqm : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 2), q t ≤ g t * M t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    M t ≤ B * Real.exp (∫ z in (0 : ℝ)..2, g z) := by
  let F := fun x => B + ∫ z in (0 : ℝ)..x, q z
  let G := fun x => ∫ z in (0 : ℝ)..x, g z
  let J := fun x => F x * Real.exp (-G x)
  have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) 2 := by simp
  have ht' : t ∈ uIcc (0 : ℝ) 2 := by rw [uIcc_of_le (by norm_num)]; exact ht
  have hsub := uIcc_subset_uIcc h0 ht'
  have hconst : AbsolutelyContinuousOnInterval (fun _ => B) 0 2 :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have hF : AbsolutelyContinuousOnInterval F 0 2 :=
    hconst.add (hq.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hG : AbsolutelyContinuousOnInterval G 0 2 :=
    hg.absolutelyContinuousOnInterval_intervalIntegral h0
  have hJ : AbsolutelyContinuousOnInterval J 0 2 :=
    hF.mul (absolutelyContinuous_exp hG.neg)
  have hd : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) t), deriv J x ≤ 0 := by
    have hsm : Ioc (0 : ℝ) t ⊆ Ioc (0 : ℝ) 2 := Ioc_subset_Ioc_right ht.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsm hqm,
      ae_restrict_of_ae hq.ae_hasDerivAt_integral,
      ae_restrict_of_ae hg.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioc]
      with x hx hq' hg' hxt
    have hx' := Ioc_subset_Icc_self (hsm hxt)
    have hxu : x ∈ uIcc (0 : ℝ) 2 := by rw [uIcc_of_le (by norm_num)]; exact hx'
    have hf : HasDerivAt F (q x) x := (hq' hxu 0 h0).const_add B
    have hu : HasDerivAt G (g x) x := hg' hxu 0 h0
    have hder : HasDerivAt J
        (q x * Real.exp (-G x) + F x * (Real.exp (-G x) * -g x)) x :=
      hf.mul hu.neg.exp
    have hqF : q x ≤ g x * F x := hx.trans (mul_le_mul_of_nonneg_left (hM x hx') (hg0 x))
    rw [hder.deriv]
    linarith only [mul_le_mul_of_nonneg_right hqF (Real.exp_pos (-G x)).le]
  have hdec : J t ≤ J 0 := by
    rw [← sub_nonpos, ← (hJ.mono hsub).integral_deriv_eq_sub,
      intervalIntegral.integral_of_le ht.1]
    exact integral_nonpos_of_ae hd
  have hJ0 : J 0 = B := by simp [J, G, F]
  have hbound : F t ≤ B * Real.exp (G t) := by
    rw [hJ0] at hdec
    change F t * Real.exp (-G t) ≤ B at hdec
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hdec
  apply (hM t ht).trans (hbound.trans _)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall hg0) hg)) hB

end Boltzmann.Povzner
