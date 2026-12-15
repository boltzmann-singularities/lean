module

public import BoltzmannBlowup.Fluid.Renormalized.Moment

/-!
# From logarithmic errors to local mass errors

The passage back from logarithms in Remark 4 (`sec:conclude`) is
uniform under a common entropy bound. At moderate amplitudes the
inverse logarithm has a bounded Lipschitz constant. At all larger
amplitudes an arbitrarily small multiple of the entropy suffices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace BoltzmannBlowup.Fluid.Global

namespace LogLimit

open Renormalized

/-- Local integrability of each finite-entropy density. -/
theorem compact_mass {f : Vel → Vel → ℝ} {H : ℝ} (hf : FiniteEntropy f H)
    {K : Set Phase} (hK : IsCompact K) :
    IntegrableOn (Function.uncurry f) K (volume.prod volume) := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  have hi := hf.mass_int R
  rw [localVolume,Measure.restrict_prod_eq_prod_univ] at hi
  refine hi.mono_measure (Measure.restrict_mono ?_ le_rfl)
  intro z hz
  exact ⟨by simpa using (norm_fst_le z).trans (hR z hz),trivial⟩

/-- A one-sided bound obtained from the tangent line of the exponential. -/
theorem scalar {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    u - w ≤ (1+u) * |Real.log (1+u) - Real.log (1+w)| := by
  have hu' : 0 < 1+u := by positivity
  have hw' : 0 < 1+w := by positivity
  have he := Real.add_one_le_exp (Real.log (1+w) - Real.log (1+u))
  rw [Real.exp_sub,Real.exp_log hw',Real.exp_log hu',le_div_iff₀ hu'] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hu'.le)
  linarith only [he]

/-- The scalar transfer from logarithms, with an arbitrarily small
coefficient on relative entropy. -/
theorem truncate {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ (v : Vel) (u w : ℝ), 0 ≤ u → 0 ≤ w →
      |u-w| ≤ C * |Real.log (1+u) - Real.log (1+w)| +
        δ * (entropyTerm v u + entropyTerm v w) := by
  obtain ⟨A,hA,h⟩ := large_amplitude hδ
  have hC : 0 < 1+A := by positivity
  have h₁ (v : Vel) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
      u-w ≤ (1+A) * |Real.log (1+u) - Real.log (1+w)| +
        δ * (entropyTerm v u + entropyTerm v w) := by
    rcases le_total A u with hh | hh
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hC.le (abs_nonneg _)))
      exact ((sub_le_self _ hw).trans (h v u hh)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (entropy_nonneg v hw)) hδ.le)
    · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hδ.le
        (add_nonneg (entropy_nonneg v hu) (entropy_nonneg v hw))))
      exact (scalar hu hw).trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl hh) (abs_nonneg _))
  refine ⟨1+A,hC,fun v u w hu hw => abs_sub_le_iff.mpr ⟨h₁ v u w hu hw,?_⟩⟩
  rw [abs_sub_comm,add_comm (entropyTerm v u)]
  exact h₁ v w u hw hu

/-- Transfer a globally integrable error majorant for the logarithms on
a compact set into a local mass estimate. The coefficient is uniform in
the compact set and in both densities. -/
theorem transfer (H : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ {f g : Vel → Vel → ℝ} {K : Set Phase} {D : Phase → ℝ},
      FiniteEntropy f H → FiniteEntropy g H → IsCompact K →
      Integrable D (volume.prod volume) → (∀ z, 0 ≤ D z) →
      (∀ᵐ z ∂(volume.prod volume).restrict K,
        |Real.log (1+f z.1 z.2) - Real.log (1+g z.1 z.2)| ≤ D z) →
      (∫ z in K, |f z.1 z.2 - g z.1 z.2| ∂volume.prod volume) ≤
        C * (∫ z, D z ∂volume.prod volume) + η := by
  let δ := η / (|H|+|H|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,h⟩ := truncate hδ
  refine ⟨C,hC,fun {f g K D} hf hg hK hi hn hl => ?_⟩
  have hfg := (compact_mass hf hK).sub (compact_mass hg hK)
  have hd := (hi.const_mul C).add ((hf.integrable.add hg.integrable).const_mul δ)
  have hp : 0 ≤ᵐ[volume.prod volume] (fun z => C * D z + δ *
      (entropyTerm z.2 (f z.1 z.2) + entropyTerm z.2 (g z.1 z.2))) := by
    filter_upwards [hf.nonneg,hg.nonneg] with z h₁ h₂
    exact add_nonneg (mul_nonneg hC.le (hn z)) (mul_nonneg hδ.le
      (add_nonneg (entropy_nonneg _ h₁) (entropy_nonneg _ h₂)))
  refine (integral_mono_ae hfg.abs hd.integrableOn ?_).trans
    ((setIntegral_le_integral hd hp).trans ?_)
  · filter_upwards [ae_restrict_of_ae hf.nonneg,ae_restrict_of_ae hg.nonneg,hl] with z h₁ h₂ he
    exact (h z.2 _ _ h₁ h₂).trans (add_le_add
      (mul_le_mul_of_nonneg_left he hC.le) le_rfl)
  · rw [integral_add' (hi.const_mul C) ((hf.integrable.add hg.integrable).const_mul δ),
      integral_const_mul, integral_const_mul, integral_add' hf.integrable hg.integrable]
    refine add_le_add le_rfl ?_
    have hh : entropy f + entropy g ≤ |H|+|H|+1 :=
      (add_le_add (hf.le.trans (le_abs_self _)) (hg.le.trans (le_abs_self _))).trans
        (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_left hh hδ.le).trans_eq
      (div_mul_cancel₀ η (show |H|+|H|+1 ≠ 0 by positivity))

end LogLimit
end BoltzmannBlowup.Fluid.Global
