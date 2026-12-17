module

public import BoltzmannSoft.Comparison.RepresentativeCollision

/-!
# Moving the comparison to Borel representatives

For Theorem 1 (`theo:main`, §2.3), we construct a jointly Borel
nonnegative version of an arbitrary competing solution. Agreement on
almost all free lines implies agreement of the collision integrands
for almost all times and collision variables. This preserves the
integrability conditions and the integrated equation (1.1), `eq:be`.

Main declarations `MildCharacteristic.transfer` and `MassMildOn.representative`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace BoltzmannSoft

variable {k : Kernel} {d T : ℝ} {f g : Gas}

/-- Transfer the integrated equation and both velocity integrability statements
to a version with equal values and collision data on this characteristic. -/
theorem MildCharacteristic.transfer {z : Vel × Vel} (hf : MildCharacteristic k d T f z)
    (he : ∀ t ∈ Icc 0 T, f t (z.1 + t • z.2) z.2 = g t (z.1 + t • z.2) z.2)
    (hC : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (gainTerm k (f t (z.1 + t • z.2)) (f t (z.1 + t • z.2)) z.2 =ᵐ[collisionMeasure]
        gainTerm k (g t (z.1 + t • z.2)) (g t (z.1 + t • z.2)) z.2) ∧
      (f t (z.1 + t • z.2) =ᵐ[volume] g t (z.1 + t • z.2))) :
    MildCharacteristic k d T g z := by
  let X := fun t : ℝ => z.1 + t • z.2
  have hg : (fun t => gain k f f t (X t) z.2) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t => gain k g g t (X t) z.2) :=
    hC.mono fun _ h => integral_congr_ae h.1
  have hl : (fun t => f t (X t) z.2 * loss k f t (X t) z.2) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t => g t (X t) z.2 * loss k g t (X t) z.2) := by
    filter_upwards [hC,ae_restrict_mem measurableSet_Icc] with t h ht
    exact congrArg₂ (· * ·) (he t ht)
      (integral_congr_ae (h.2.mono fun w hw => congrArg (‖z.2 - w‖ ^ k.γ * ·) hw))
  refine ⟨?_,hf.gain_time.congr_fun_ae hg,hf.loss_time.congr_fun_ae hl,?_⟩
  · filter_upwards [hf.velocity,hC] with t hv h
    exact ⟨hv.1.congr h.1,
      hv.2.congr (h.2.mono fun w hw => congrArg (‖z.2 - w‖ ^ k.γ * ·) hw)⟩
  · intro t ht
    rw [← he t ht, hf.equation t ht]
    exact congrArg (datum k d z.1 z.2 + ·) (integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) (hg.sub hl)))

/-- Measurable nonnegative representatives with finite conserved mass
and the signed equation on almost every free line. -/
theorem MassMildOn.representative (hf : MassMildOn k d T f) (hT : 0 ≤ T) :
    ∃ g, ComparisonData k d T g ∧ AgreeOnLines T f g := by
  obtain ⟨g,hg,hn,he⟩ := hf.borel_version hT
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) := he.mass ht (hf.mass t ht)
  refine ⟨g,⟨hg,fun t _ => hn t,?_,?_,?_⟩,he⟩
  · intro s hs
    simpa only [one_mul] using (hc s hs).1
  · intro s hs
    simpa only [one_mul] using (hc s hs).2
  · filter_upwards [hf.lines,he,he.collision_terms k] with z hz h hC
    exact (hz.transfer h hC).comparisonLine

end BoltzmannSoft
