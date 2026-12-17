module

public import BoltzmannSoft.Conservation.Obstruction

/-!
# Large times with both collision terms interpreted as extended integrals

The large-times remark for (1.1), `eq:be`, only needs nonnegative
mildness with datum (1.2), `eq:datum`. We do not impose mass conservation
or velocity integrability. The two time integrals in the equation must
be finite, including the full quadratic loss. The argument uses a
measurable lower bound for the extended frequency on a ball of partner
velocities, so it also covers infinite frequencies.

Main declarations `extendedLineExposure`,
`ExtendedGlobalNonnegativeMild.transported_lower` and
`extended_large_time_obstruction`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannSoft

/-- A global nonnegative solution of the extended mild equation,
without restrictions on the frequency on the zero set. -/
structure ExtendedGlobalNonnegativeMild (k : Kernel) (d : ℝ) (f : Gas) : Prop where
  /-- Nonnegative on each time slice up to a phase null set. -/
  nonneg : ∀ t : ℝ, 0 ≤ t → ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ f t z.1 z.2
  /-- Mild equation on almost every line in each compact slab. -/
  lines : ∀ T : ℝ, 0 ≤ T → ∀ᵐ z ∂volume.prod volume, ExtendedMildCharacteristic k d T f z

/-- Total extended collision frequency along a free line. -/
def extendedLineExposure (k : Kernel) (f : Gas) (z : Vel × Vel) : ℝ≥0∞ :=
  ∫⁻ s in Ici (0 : ℝ), extendedFrequency k f s (z.1 + s • z.2) z.2

variable {k : Kernel} {C d T : ℝ} {f : Gas}

/-- Lower bound by the damped initial profile. On the good line, the
product with the real version of the frequency equals the real version
of the full loss. This uses only nonnegativity of the trace. -/
theorem ExtendedMildCharacteristic.attenuated_lower {z : Vel × Vel} {t : ℝ}
    (hf : ExtendedMildCharacteristic k d T f z) (ht : t ∈ Icc 0 T)
    (hn : ∀ s ∈ Icc 0 T, 0 ≤ f s (z.1 + s • z.2) z.2)
    (hC : 0 ≤ C) (hb : extendedLineExposure k f z ≤ ENNReal.ofReal C) :
    Real.exp (-C) * datum k d z.1 z.2 ≤ f t (z.1 + t • z.2) z.2 := by
  let X := fun s : ℝ => z.1 + s • z.2
  let A := fun s => f s (X s) z.2
  let q := fun s => (extendedGain k f s (X s) z.2).toReal
  let l := fun s => (extendedFrequency k f s (X s) z.2).toReal
  have hl (s : ℝ) (hs : s ∈ Icc 0 T) :
      (extendedLoss k f s (X s) z.2).toReal = A s * l s := by
    rw [extendedLoss, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn s hs)]
  have hi : IntegrableOn (fun s => A s * l s) (Icc 0 T) :=
    hf.loss_time.integrable.congr_fun hl measurableSet_Icc
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  refine scalar_attenuated_lower (F := A) (q := q) (l := l) ht.1
    (hf.continuousOn.mono sub) (hn t ht) (hf.gain_time.integrable.mono_set sub)
    (hi.mono_set sub) (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    ?_ hC ?_
  · intro s hs
    have hs' := sub hs
    have hsT : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs'.2
    have he := hf.equation s hs'
    rw [hf.gain_time.accumulation hs'.2, hf.loss_time.accumulation hs'.2,
      ← integral_sub (hf.gain_time.integrable.mono_set hsT)
        (hf.loss_time.integrable.mono_set hsT)] at he
    refine he.trans (congrArg (datum k d z.1 z.2 + ·)
      (setIntegral_congr_fun measurableSet_Icc ?_))
    intro r hr
    exact congrArg (q r - ·) (hl r (hsT hr))
  · refine le_trans ?_ hb
    unfold extendedLineExposure
    exact (lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans
      (lintegral_mono_set Icc_subset_Ici_self)

/-- A uniform bound on the extended frequency integral forces a
uniform positive multiple of free transport as a lower bound. -/
theorem ExtendedGlobalNonnegativeMild.transported_lower (hf : ExtendedGlobalNonnegativeMild k d f)
    (hC : 0 ≤ C)
    (hb : ∀ᵐ z ∂volume.prod volume, extendedLineExposure k f z ≤ ENNReal.ofReal C) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ t : ℝ, 0 ≤ t →
      Real.exp (-C) * datum k d z.1 z.2 ≤ f t (z.1 + t • z.2) z.2 := by
  have hslab (n : ℕ) : ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ t ∈ Icc 0 (n : ℝ),
      Real.exp (-C) * datum k d z.1 z.2 ≤ f t (z.1 + t • z.2) z.2 := by
    have hm := hf.lines n (Nat.cast_nonneg _)
    have hn := nonnegative_on_continuous_lines (Nat.cast_nonneg n) hf.nonneg
      (hm.mono fun _ h => h.continuousOn)
    filter_upwards [hb,hm,hn] with z hz he hp t ht
    exact he.attenuated_lower ht hp hC hz
  filter_upwards [ae_all_iff.mpr hslab] with z hz t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact hz n t ⟨ht,hn.le⟩

/-- Large-times obstruction for the extended mild formulation of
(1.1), allowing infinite frequency wherever the density vanishes. -/
theorem extended_large_time_obstruction
    (hk : k.γ ≤ -2) (hd : 0 < d) (hf : ExtendedGlobalNonnegativeMild k d f) :
    essSup (extendedLineExposure k f) (volume.prod volume) = ⊤ := by
  refine essSup_top_of_exposure ?_
  intro C hC hb
  filter_upwards [partner_lower_of_transported (hf.transported_lower hC hb)] with z hp hy hv
  obtain ⟨a,ha,ha'⟩ := extendedFrequency_large_time_lower k
  have hsub : Ioi (2 : ℝ) ⊆ Ici 0 := fun _ ht => zero_le_two.trans (le_of_lt ht)
  refine infinite_exposure_of_lower (a := a * d * Real.exp (-C)) hk (by positivity) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hp,ae_restrict_mem measurableSet_Ioi]
    with t h' ht
  exact ha' hd hy hv (le_of_lt ht) h'

end BoltzmannSoft
