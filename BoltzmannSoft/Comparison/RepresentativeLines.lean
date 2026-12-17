module

public import BoltzmannSoft.Comparison.Data
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A single measurable version on almost all characteristics

In Theorem 1 (`theo:main`, §2.3), the competitor needs no a priori
joint measurability. A countable set of time slices determines its
continuous traces along the good lines of (1.1), `eq:be`. Selecting the
same exceptional set of lines for the whole slab preserves each time
slice up to a null set and hence preserves mass.

Main declarations `borel_version_of_continuous_lines`,
`MassMildOn.borel_version`, `AgreeOnLines.slice` and `AgreeOnLines.spacetime`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace BoltzmannSoft

variable {k : Kernel} {T d : ℝ} {f g : Gas}

/-- An integrated equation with an integrable source has a continuous
trace, including the endpoints. -/
theorem continuousOn_of_integrated_equation {F D : ℝ → ℝ} {a : ℝ}
    (hi : IntegrableOn D (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, F t = a + ∫ s in Icc 0 t, D s) :
    ContinuousOn F (Icc 0 T) := by
  have hp := (hi.integrable_indicator measurableSet_Icc).continuous_primitive 0
  refine (continuous_const (y := a) |>.add hp).continuousOn.congr ?_
  intro t ht
  simp only [Pi.add_apply]
  rw [he t ht, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  exact congrArg (a + ·) (setIntegral_congr_fun measurableSet_Icc fun s hs =>
    (indicator_of_mem (Icc_subset_Icc le_rfl ht.2 hs) D).symm)

/-- The integral equation determines a continuous trace on every good line. -/
theorem MildCharacteristic.continuousOn {z : Vel × Vel} (h : MildCharacteristic k d T f z) :
    ContinuousOn (fun t : ℝ => f t (z.1 + t • z.2) z.2) (Icc 0 T) :=
  continuousOn_of_integrated_equation (D := fun s => collisionRhs k f s (z.1 + s • z.2) z.2)
    (h.gain_time.integrable.sub h.loss_time) h.equation

private theorem simultaneous_version {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : ℝ → X → ℝ} (hm : ∀ t, AEMeasurable (F t) μ)
    (hn : ∀ t, ∀ᵐ z ∂μ, 0 ≤ F t z)
    (hc : ∀ᵐ z ∂μ, Continuous (fun t => F t z)) :
    ∃ G : ℝ → X → ℝ, Measurable (Function.uncurry G) ∧ (∀ t z, 0 ≤ G t z) ∧
      ∀ᵐ z ∂μ, ∀ t, F t z = G t z := by
  have hr : ∀ᵐ z ∂μ, ∀ q : ℚ,
      F q z = (hm q).mk (F q) z ∧ 0 ≤ F q z :=
    ae_all_iff.mpr fun q => (hm q).ae_eq_mk.and (hn q)
  obtain ⟨A,hA,hmA,h⟩ := (hc.and hr).exists_measurable_mem
  let G := fun t => A.indicator (F t)
  have hGc (z : X) : Continuous fun t => G t z := by
    by_cases hz : z ∈ A
    · simpa only [G, indicator_of_mem hz] using (h z hz).1
    · simp only [G, indicator_of_notMem hz, continuous_const]
  have hq (q : ℚ) : Measurable (G q) := by
    have he : G q = A.indicator ((hm q).mk (F q)) := by
      exact Set.indicator_congr fun z hz => ((h z hz).2 q).1
    rw [he]
    exact (hm q).measurable_mk.indicator hmA
  have hGm (t : ℝ) : Measurable (G t) := by
    obtain ⟨u,_,_,hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
    refine measurable_of_tendsto_metrizable (fun n => hq (u n)) ?_
    exact tendsto_pi_nhds.mpr fun z => ((hGc z).tendsto t).comp hu
  refine ⟨G, measurable_uncurry_of_continuous_of_measurable hGc hGm, ?_, ?_⟩
  · intro t z
    obtain ⟨u,_,_,hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
    refine ge_of_tendsto (((hGc z).tendsto t).comp hu) (Eventually.of_forall fun n => ?_)
    exact indicator_nonneg (fun x hx => ((h x hx).2 (u n)).2) z
  · filter_upwards [hA] with z hz t
    exact (indicator_of_mem hz (F t)).symm

/-- Equality simultaneously at every time on almost every free line. -/
def AgreeOnLines (T : ℝ) (f g : Gas) : Prop :=
  ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ t ∈ Icc 0 T,
    f t (z.1 + t • z.2) z.2 = g t (z.1 + t • z.2) z.2

/-- Construct a jointly Borel representative on the slab from measurable
nonnegative phase slices and continuous traces on almost all lines. -/
theorem borel_version_of_continuous_lines (hT : 0 ≤ T)
    (hM : ∀ t ∈ Icc 0 T, AEMeasurable (fun z : Vel × Vel => f t z.1 z.2)
      (volume.prod volume))
    (hN : ∀ t ∈ Icc 0 T, ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ f t z.1 z.2)
    (hL : ∀ᵐ z : Vel × Vel ∂volume.prod volume,
      ContinuousOn (fun t : ℝ => f t (z.1 + t • z.2) z.2) (Icc 0 T)) :
    ∃ g, BorelGas g ∧ (∀ t x v, 0 ≤ g t x v) ∧ AgreeOnLines T f g := by
  let c := fun t : ℝ => max 0 (min t T)
  have hc (t : ℝ) : c t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hc' (t : ℝ) (ht : t ∈ Icc 0 T) : c t = t :=
    by rw [show c t = max 0 (min t T) by rfl, min_eq_left ht.2, max_eq_right ht.1]
  let F := fun (t : ℝ) (z : Vel × Vel) => f (c t) (z.1 + c t • z.2) z.2
  have hm (t : ℝ) : AEMeasurable (F t) (volume.prod volume) := by
    exact (hM (c t) (hc t)).comp_quasiMeasurePreserving
      (measurePreserving_flight_shear (c t)).quasiMeasurePreserving
  have hn (t : ℝ) : ∀ᵐ z ∂volume.prod volume, 0 ≤ F t z :=
    (measurePreserving_flight_shear (c t)).quasiMeasurePreserving.ae
      (hN (c t) (hc t))
  have hcont : ∀ᵐ z ∂volume.prod volume, Continuous (fun t => F t z) := by
    filter_upwards [hL] with z hz
    exact hz.comp_continuous (show Continuous c by unfold c; fun_prop) hc
  obtain ⟨G,hG,hpos,he⟩ := simultaneous_version (volume.prod volume) hm hn hcont
  refine ⟨fun t x v => G t (x - t • v,v), ?_, fun _ _ _ => hpos _ _, ?_⟩
  · exact hG.comp (show Measurable
      (fun p : ℝ × Vel × Vel => (p.1,p.2.1 - p.1 • p.2.2,p.2.2)) by fun_prop)
  · filter_upwards [he] with z hz t ht
    simpa only [F, hc' t ht, add_sub_cancel_right] using hz t

/-- Recover joint Borel measurability and pointwise nonnegativity from
the mass law, slice nonnegativity and the integrated equation. -/
theorem MassMildOn.borel_version (hf : MassMildOn k d T f) (hT : 0 ≤ T) :
    ∃ g, BorelGas g ∧ (∀ t x v, 0 ≤ g t x v) ∧ AgreeOnLines T f g := by
  refine borel_version_of_continuous_lines hT ?_ hf.nonneg
    (hf.lines.mono fun _ h => h.continuousOn)
  intro t ht
  simpa only [one_mul] using (hf.mass t ht).1.aemeasurable

/-- Every phase slice agrees almost everywhere, by invariance under
the inverse free-transport shear. -/
theorem AgreeOnLines.slice (h : AgreeOnLines T f g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume] fun z => g t z.1 z.2 := by
  filter_upwards [(measurePreserving_flight_shear (-t)).quasiMeasurePreserving.ae h]
    with z hz
  simpa only [neg_smul, ← sub_eq_add_neg, sub_add_cancel] using hz t ht

/-- Agreement on lines gives space-time agreement even if the original
representative is not jointly Borel. Pull back a measurable full set
of line labels, then apply Fubini to its preimage. -/
theorem AgreeOnLines.spacetime (h : AgreeOnLines T f g) :
    (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2)
      =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod volume)]
      (fun p => g p.1 p.2.1 p.2.2) := by
  obtain ⟨A,hA,hmA,h'⟩ := h.exists_measurable_mem
  let X := fun p : ℝ × Vel × Vel => (p.2.1 + (-p.1) • p.2.2, p.2.2)
  have hX : Measurable X := by unfold X; fun_prop
  have he : ∀ᵐ p ∂(volume.restrict (Icc 0 T)).prod (volume.prod volume),
      p.1 ∈ Icc 0 T ∧ X p ∈ A := by
    refine (Measure.ae_prod_iff_ae_ae ((measurableSet_Icc.preimage measurable_fst).inter
      (hmA.preimage hX))).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [(measurePreserving_flight_shear (-t)).quasiMeasurePreserving.ae hA] with z hz
    exact ⟨ht,hz⟩
  filter_upwards [he] with p hp
  simpa only [X, neg_smul, ← sub_eq_add_neg, sub_add_cancel] using h' (X p) hp.2 p.1 hp.1

/-- Changes on a null set of lines preserve the mass at every time. -/
theorem AgreeOnLines.mass (h : AgreeOnLines T f g) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hc : ConservesMoment k d f t (fun _ => 1)) : ConservesMoment k d g t (fun _ => 1) := by
  have he : (fun z : Vel × Vel => 1 * f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => 1 * g t z.1 z.2) :=
    (h.slice ht).mono fun _ hz => congrArg (1 * ·) hz
  exact ⟨hc.1.congr he, (integral_congr_ae he.symm).trans hc.2⟩

end BoltzmannSoft
