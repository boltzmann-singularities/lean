module

public import Boltzmann.Data.Spacetime
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the regularisation along characteristics

In §5, convergence of the collision operators is used only off the focusing slice.
A common integrable majorant along each line, with its integral controlled by W,
suffices to pass to the limit in the mild identity. The theorem
`distributional_of_tendsto` then gives the distributional equation, including
across t = 1.

For `eq:boltz` (1.1), `lineMajorant_of_uniform` supplies the common bound and
`characteristicIdentity_of_tendsto` recovers each characteristic.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Topology

/-- A common time majorant on each line, with an integrated envelope. -/
def LineMajorant (p C : ℝ) (Qn : ℕ → Gas) : Prop :=
  ∀ y v : Vel, ∃ B : ℝ → ℝ, IntegrableOn B (Ioo (0 : ℝ) 2) ∧
    (∫ t in Ioo (0 : ℝ) 2, B t) ≤ C * W p 0 y v ∧
    ∀ n, AEStronglyMeasurable (fun t => Qn n t (y + t • v) v)
      (volume.restrict (Ioo (0 : ℝ) 2)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → |Qn n t (y + t • v) v| ≤ B t)

/-- A singleton time has zero Lebesgue measure, also after restriction to the slab. -/
theorem ae_off_focus : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), t ≠ 1 := by
  apply ae_restrict_of_ae
  simp [ae_iff]

/-- Pointwise convergence away from t = 1 gives almost-everywhere convergence
on every characteristic, including characteristics through the focus. -/
theorem source_line_convergence {Qn : ℕ → Gas} {Q : Gas}
    (hQ : ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ x v, Tendsto (fun n => Qn n t x v) atTop
      (𝓝 (Q t x v))) (y v : Vel) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2),
      Tendsto (fun n => Qn n t (y + t • v) v) atTop (𝓝 (Q t (y + t • v) v)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_off_focus] with t ht ht'
  exact hQ t ht ht' _ _

/-- Absolute line integrability and the uniform bound pass to the limit. -/
theorem LineMajorant.limit {p C : ℝ} {Qn : ℕ → Gas} {Q : Gas}
    (hb : LineMajorant p C Qn)
    (hQ : ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ x v, Tendsto (fun n => Qn n t x v) atTop
      (𝓝 (Q t x v))) (y v : Vel) :
    IntegrableOn (fun t => Q t (y + t • v) v) (Ioo (0 : ℝ) 2) ∧
    (∫ t in Ioo (0 : ℝ) 2, |Q t (y + t • v) v|) ≤ C * W p 0 y v := by
  obtain ⟨B, hI, hC, hb'⟩ := hb y v
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hb' n).1)
    (source_line_convergence hQ y v)
  have hle : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), |Q t (y + t • v) v| ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_off_focus] with t ht ht'
    exact le_of_tendsto (hQ t ht ht' (y + t • v) v).abs
      (Eventually.of_forall fun n => (hb' n).2 t ht ht')
  have hi := hI.integrable.mono' hmeas (by simpa only [Real.norm_eq_abs] using hle)
  exact ⟨hi, (integral_mono_ae hi.abs hI hle).trans hC⟩

/-- The time integrals of the approximating sources converge on every subinterval. -/
theorem LineMajorant.tendsto_integral {p C : ℝ} {Qn : ℕ → Gas} {Q : Gas}
    (hb : LineMajorant p C Qn)
    (hQ : ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ x v, Tendsto (fun n => Qn n t x v) atTop
      (𝓝 (Q t x v))) (y v : Vel) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    Tendsto (fun n => ∫ a in (0 : ℝ)..t, Qn n a (y + a • v) v) atTop
      (𝓝 (∫ a in (0 : ℝ)..t, Q a (y + a • v) v)) := by
  obtain ⟨B, hI, _, hb'⟩ := hb y v
  have hs : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) 2 := Ioo_subset_Ioo_right ht.2
  simp_rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence B
    (fun n => (hb' n).1.mono_set hs) (hI.mono_set hs) ?_
    (ae_restrict_of_ae_restrict_of_subset hs (source_line_convergence hQ y v))
  intro n
  apply ae_restrict_of_ae_restrict_of_subset hs
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_off_focus] with a ha ha'
  exact (Real.norm_eq_abs _).trans_le ((hb' n).2 a ha ha')

/-- The full characteristic identity on the closed slab, after removing regularisation. -/
theorem characteristicIdentity_of_tendsto {p C : ℝ} {fn Qn : ℕ → Gas} {f Q : Gas}
    (hid : ∀ n, CharacteristicIdentity (fn n) (Qn n))
    (hf : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, Tendsto (fun n => fn n t x v) atTop (𝓝 (f t x v)))
    (hb : LineMajorant p C Qn)
    (hQ : ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ x v, Tendsto (fun n => Qn n t x v) atTop
      (𝓝 (Q t x v))) : CharacteristicIdentity f Q := by
  intro y v t ht
  have h := (hf 0 (by simp) y v).add (hb.tendsto_integral hQ y v ht)
  exact tendsto_nhds_unique (hf t ht _ _) (h.congr' (Eventually.of_forall
    fun n => (hid n y v t ht).symm))

/-- The middle estimate in `eq:uniform` and the line integral in
`lem:geometry` give a common majorant for the sequence of sources. -/
theorem lineMajorant_of_uniform {p A D : ℝ} (hA : 0 ≤ A) {Qn : ℕ → Gas} {E : Gas}
    (hm : ∀ n, ContinuousOn (fun z : ℝ × Vel × Vel => Qn n z.1 z.2.1 z.2.2) openSlab)
    (hE : ∀ y v, IntegrableOn (fun t => E t (y + t • v) v) (Ioo (0 : ℝ) 2) ∧
      (∫ t in Ioo (0 : ℝ) 2, E t (y + t • v) v) ≤ D)
    (hQ : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ x v, |Qn n t x v| ≤ A * E t x v * W p t x v) :
    LineMajorant p (A * D) Qn := by
  intro y v
  refine ⟨fun t => A * E t (y + t • v) v * W p 0 y v,
    (((hE y v).1.integrable.const_mul A).mul_const _), ?_, ?_⟩
  · rw [integral_mul_const, integral_const_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE y v).2 hA)
      (W_pos _ _ _ _).le
  · intro n
    have hcont : ContinuousOn (fun t => Qn n t (y + t • v) v) (Ioo (0 : ℝ) 2) :=
      (hm n).comp' (f := fun t : ℝ => (t, y + t • v, v)) (by fun_prop)
        (fun _ ht => ⟨ht, mem_univ _⟩)
    exact ⟨hcont.aestronglyMeasurable measurableSet_Ioo,
      fun t ht ht' => by simpa only [W_flight] using hQ n t ht ht' (y + t • v) v⟩

/-- The focus is also negligible for spacetime volume. -/
theorem ae_slab_off_focus :
    ∀ᵐ z ∂volume.restrict openSlab, z.1 ∈ Ioo (0 : ℝ) 2 ∧ z.1 ≠ 1 := by
  rw [openSlab, Measure.volume_eq_prod ℝ (Vel × Vel), ← Measure.restrict_prod_eq_prod_univ]
  exact Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem measurableSet_Ioo).and ae_off_focus)

/-- Distributional passage to the limit, with no convergence of sources
assumed on the focusing slice. -/
theorem distributional_of_tendsto {p A C : ℝ} (hp : 3 < p)
    {fn Qn : ℕ → Gas} {f Q : Gas}
    (hid : ∀ n, CharacteristicIdentity (fn n) (Qn n))
    (hm : ∀ n, ContinuousOn (fun z : ℝ × Vel × Vel => fn n z.1 z.2.1 z.2.2) openSlab)
    (hmQ : ∀ n, ContinuousOn (fun z : ℝ × Vel × Vel => Qn n z.1 z.2.1 z.2.2) openSlab)
    (hw : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 2, ∀ x v, |fn n t x v| ≤ A * W p t x v)
    (hf : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, Tendsto (fun n => fn n t x v) atTop (𝓝 (f t x v)))
    (hb : LineMajorant p C Qn)
    (hQ : ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ x v, Tendsto (fun n => Qn n t x v) atTop
      (𝓝 (Q t x v))) : Distributional f Q := by
  have hs : MeasurableSet openSlab := measurableSet_Ioo.prod MeasurableSet.univ
  refine distributional_of_W hp (A := A) (B := C) ?_ ?_ ?_
    (fun y v => (hb.limit hQ y v).1) (fun y v => (hb.limit hQ y v).2)
    (characteristicIdentity_of_tendsto hid hf hb hQ)
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hm n).aestronglyMeasurable hs) ?_
    filter_upwards [ae_slab_off_focus] with z hz
    exact hf z.1 (Ioo_subset_Icc_self hz.1) z.2.1 z.2.2
  · intro t ht x v
    exact le_of_tendsto (hf t (Ioo_subset_Icc_self ht) x v).abs
      (Eventually.of_forall fun n => hw n t ht x v)
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hmQ n).aestronglyMeasurable hs) ?_
    filter_upwards [ae_slab_off_focus] with z hz
    exact hQ z.1 hz.1 hz.2 z.2.1 z.2.2

end Boltzmann
