module

public import BoltzmannSoft.Conservation.AttenuatedLower
public import BoltzmannSoft.Comparison.Representative
public import Mathlib.MeasureTheory.Function.EssSup

/-!
# Global mild solutions with bounded integrated frequency

The large-times remark concerns global solutions of (1.1), `eq:be`,
starting from (1.2), `eq:datum`. We deduce a lower bound simultaneously
for all times along almost every free line. By Fubini and translations
in phase space the bound holds at almost all partner velocities.
The hypothetical solution need not conserve mass.

Main declarations `GlobalNonnegativeMild.transported_lower`,
`lineExposure` and `GlobalNonnegativeMild.partners`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace BoltzmannSoft

/-- Mildness on all finite slabs and almost-everywhere nonnegativity
of each time slice. No conservation assumption is made. -/
structure GlobalNonnegativeMild (k : Kernel) (d : ℝ) (f : Gas) : Prop where
  /-- Nonnegative at each time modulo an exceptional phase set. -/
  nonneg : ∀ t : ℝ, 0 ≤ t → ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ f t z.1 z.2
  /-- The mild equation along almost all characteristics on each slab. -/
  lines : ∀ T : ℝ, 0 ≤ T → ∀ᵐ z ∂volume.prod volume, MildCharacteristic k d T f z

/-- Integrated collision frequency from time zero to infinity. -/
def lineExposure (k : Kernel) (f : Gas) (z : Vel × Vel) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (loss k f t (z.1 + t • z.2) z.2)

variable {k : Kernel} {d C : ℝ} {f : Gas}

/-- Every global mass-preserving competitor is covered by the hypothesis
in the large-times remark. -/
theorem GlobalNonnegativeMild.of_massMildOn
    (hf : ∀ T : ℝ, 0 ≤ T → MassMildOn k d T f) :
    GlobalNonnegativeMild k d f :=
  ⟨fun t ht => (hf t ht).nonneg t ⟨ht,le_rfl⟩, fun T hT => (hf T hT).lines⟩

private theorem ae_future_of_slabs {P : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 (n : ℝ)), P t) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), P t := by
  have hi : Ici (0 : ℝ) = ⋃ n : ℕ, Icc 0 (n : ℝ) := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact mem_iUnion.mpr ⟨n,ht,hn.le⟩
    · intro ht
      obtain ⟨_,h⟩ := mem_iUnion.mp ht
      exact h.1
  rw [hi]
  exact (ae_restrict_iUnion_iff _ _).mpr h

/-- Nonnegativity of each time slice yields simultaneous nonnegativity
on the good lines, using a countable family of time slices. -/
theorem nonnegative_on_continuous_lines {T : ℝ} (hT : 0 ≤ T)
    (hN : ∀ s : ℝ, 0 ≤ s → ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ f s z.1 z.2)
    (hL : ∀ᵐ z : Vel × Vel ∂volume.prod volume,
      ContinuousOn (fun s : ℝ => f s (z.1 + s • z.2) z.2) (Icc 0 T)) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ s ∈ Icc 0 T, 0 ≤ f s (z.1 + s • z.2) z.2 := by
  let c := fun t : ℝ => max 0 (min t T)
  have hc (t : ℝ) : c t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hq : ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ q : ℚ,
      0 ≤ f (c q) (z.1 + c q • z.2) z.2 :=
    ae_all_iff.mpr fun q => (measurePreserving_flight_shear (c q)).quasiMeasurePreserving.ae
      (hN (c q) (hc q).1)
  filter_upwards [hL,hq] with z hz hq' t ht
  have hc' : c t = t := by unfold c; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hcf := hz.comp_continuous (show Continuous c by unfold c; fun_prop) hc
  obtain ⟨u,_,_,hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
  have hn := ge_of_tendsto ((hcf.tendsto t).comp hu) (Eventually.of_forall fun n => hq' (u n))
  simpa only [Function.comp_apply,hc'] using hn

/-- A competitor can be replaced by its pointwise positive part on any
compact slab. Use continuity on the good lines and rational times. -/
theorem GlobalNonnegativeMild.agree_positive (hf : GlobalNonnegativeMild k d f)
    {T : ℝ} (hT : 0 ≤ T) :
    AgreeOnLines T f (fun t x v => max 0 (f t x v)) := by
  filter_upwards [nonnegative_on_continuous_lines hT hf.nonneg
    ((hf.lines T hT).mono fun _ h => h.continuousOn)] with z hz t ht
  exact (max_eq_right (hz t ht)).symm

/-- The uniform integral bound on the frequency implies a positive
multiple of the free transport as a lower bound at every future time. -/
theorem GlobalNonnegativeMild.transported_lower (hf : GlobalNonnegativeMild k d f)
    (hC : 0 ≤ C) (hb : ∀ᵐ z ∂volume.prod volume, lineExposure k f z ≤ ENNReal.ofReal C) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ t : ℝ, 0 ≤ t →
      Real.exp (-C) * datum k d z.1 z.2 ≤ f t (z.1 + t • z.2) z.2 := by
  have hslab (T : ℝ) (hT : 0 ≤ T) : ∀ᵐ z : Vel × Vel ∂volume.prod volume,
      ∀ t ∈ Icc 0 T, Real.exp (-C) * datum k d z.1 z.2 ≤ f t (z.1 + t • z.2) z.2 := by
    let g : Gas := fun t x v => max 0 (f t x v)
    have he : AgreeOnLines T f g := hf.agree_positive hT
    filter_upwards [hb, hf.lines T hT, he, he.collision_terms k] with z hz hm he' hL t ht
    rw [he' t ht]
    refine (hm.transfer he' hL).attenuated_lower ht (fun _ _ _ => le_max_left _ _) hC ?_
    have hfreq : (∫⁻ s in Icc 0 T, ENNReal.ofReal (loss k g s (z.1 + s • z.2) z.2)) =
        ∫⁻ s in Icc 0 T, ENNReal.ofReal (loss k f s (z.1 + s • z.2) z.2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hL] with s hs
      exact congrArg ENNReal.ofReal (integral_congr_ae
        (hs.2.symm.mono fun w hw => congrArg (‖z.2 - w‖ ^ k.γ * ·) hw))
    exact hfreq.le.trans ((lintegral_mono_set Icc_subset_Ici_self).trans hz)
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => hslab n (Nat.cast_nonneg _))] with z hz t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact hz n t ⟨ht,hn.le⟩

/-- Fubini after translation in the label of the free line. This
transfers the lower bound to almost all partner velocities without
requiring joint measurability of the density itself. -/
theorem partner_lower_of_transported (h : ∀ᵐ z : Vel × Vel ∂volume.prod volume,
    ∀ t : ℝ, 0 ≤ t → Real.exp (-C) * datum k d z.1 z.2 ≤ f t (z.1 + t • z.2) z.2) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ∀ᵐ w : Vel, Real.exp (-C) * datum k d (z.1 + t • z.2 - t • w) w ≤
        f t (z.1 + t • z.2) w := by
  obtain ⟨A,hA,hmA,h'⟩ := h.exists_measurable_mem
  let B := fun q : ℝ × Vel => ((-q.1) • q.2,q.2)
  have hB : Measurable B := by unfold B; fun_prop
  have ha : ∀ᵐ z : Vel × Vel ∂volume.prod volume,
      ∀ᵐ q ∂(volume.restrict (Ici (0 : ℝ))).prod volume, z + B q ∈ A := by
    refine (Measure.ae_ae_comm (hmA.preimage
      (measurable_fst.add (hB.comp measurable_snd)))).mpr ?_
    refine Eventually.of_forall fun q => ?_
    exact (measurePreserving_add_right (volume.prod volume) (B q)).quasiMeasurePreserving.ae hA
  filter_upwards [ha] with z hz
  filter_upwards [Measure.ae_ae_of_ae_prod hz,ae_restrict_mem measurableSet_Ici] with t ht ht'
  filter_upwards [(measurePreserving_sub_right volume z.2).quasiMeasurePreserving.ae ht]
    with w hw
  have he := h' _ hw t ht'
  simp only [B, Prod.fst_add, Prod.snd_add] at he
  rwa [show z.2 + (w - z.2) = w by module,
    show z.1 + (-t) • (w - z.2) = z.1 + t • z.2 - t • w by module,
    sub_add_cancel] at he

/-- Lower bound at the partner velocity on almost all future lines,
at almost every time. Integrability of the partner integral comes
from the definition of mildness. -/
theorem GlobalNonnegativeMild.partners (hf : GlobalNonnegativeMild k d f)
    (hC : 0 ≤ C) (hb : ∀ᵐ z ∂volume.prod volume, lineExposure k f z ≤ ENNReal.ofReal C) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      Integrable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * f t (z.1 + t • z.2) w) ∧
      ∀ᵐ w : Vel, Real.exp (-C) * datum k d (z.1 + t • z.2 - t • w) w ≤
        f t (z.1 + t • z.2) w := by
  have ha := partner_lower_of_transported (hf.transported_lower hC hb)
  filter_upwards [ha,ae_all_iff.mpr (fun n : ℕ => hf.lines n (Nat.cast_nonneg _))]
    with z hz hz'
  have hi : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      Integrable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * f t (z.1 + t • z.2) w) :=
    ae_future_of_slabs fun n => (hz' n).velocity.mono fun _ h => h.2
  exact hi.and hz

end BoltzmannSoft
