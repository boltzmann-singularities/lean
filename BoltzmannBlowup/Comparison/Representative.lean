module

public import BoltzmannBlowup.Comparison.RepresentativeFrequency
public import BoltzmannBlowup.Comparison.RepresentativeGain
public import BoltzmannBlowup.Comparison.Unique

/-!
# Uniqueness without a representative assumption

Theorem 1 (`theo:main`, §2.4) compares with every nonnegative conservative
mild solution before focusing. Theorem `ConservativeMildAEOn.representative`
constructs a suitable comparison function on each compact slab. The
conclusions `unique_before_focus_ae_slice` and `unique_before_focus_ae`
then apply to the original competitor, including arbitrary modifications
on exceptional free lines.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace BoltzmannBlowup

variable {k : Kernel} {d T t : ℝ} {f g : Gas}

private theorem MildLineAE.transfer {z : Vel × Vel} (hf : MildLineAE k d T f z)
    (he : ∀ t ∈ Icc 0 T, f t (z.1 + t • z.2) z.2 = g t (z.1 + t • z.2) z.2)
    (hC : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (gainTerm k (f t (z.1 + t • z.2)) (f t (z.1 + t • z.2)) z.2 =ᵐ[collisionMeasure]
        gainTerm k (g t (z.1 + t • z.2)) (g t (z.1 + t • z.2)) z.2) ∧
      (f t (z.1 + t • z.2) =ᵐ[volume] g t (z.1 + t • z.2)))
    (hG : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Integrable (gainTerm k (g t (z.1 + t • z.2)) (g t (z.1 + t • z.2)) z.2) collisionMeasure)
    (hL : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Integrable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * g t (z.1 + t • z.2) w)) :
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
  · exact hG.and hL
  · intro t ht
    rw [← he t ht, hf.equation t ht]
    exact congrArg (datum k d z.1 z.2 + ·) (integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) (hg.sub hl)))

/-- Every competitor has a jointly Borel, pointwise nonnegative
representative satisfying the same mild equation on the slab. -/
theorem ConservativeMildAEOn.representative (hf : ConservativeMildAEOn k d T f) (hT : 0 ≤ T) :
    ∃ g, ConservativeMildOn k d T g ∧ AgreeOnLines T f g := by
  obtain ⟨g,hg,hn,he⟩ := hf.borel_version hT
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) := he.conserved ht (hf.conserved t ht)
  refine ⟨g,⟨hg,fun t _ => hn t,hc,?_⟩,he⟩
  filter_upwards [hf.lines,he,he.collision_terms k,Comparison.gain_on_lines hg hn hc,
    Comparison.frequency_on_lines hg hn hc] with z hz h hC hG hL
  exact hz.transfer h hC hG hL

/-- Both velocity integrals exist almost everywhere even for the original
competitor. Both the gain and the frequency may be used on their
domains of absolute convergence, up to null sets. -/
theorem ConservativeMildAEOn.characteristic (hf : ConservativeMildAEOn k d T f)
    (hT : 0 ≤ T) : ∀ᵐ z : Vel × Vel ∂volume.prod volume, MildCharacteristic k d T f z := by
  obtain ⟨g,hg,he⟩ := hf.representative hT
  filter_upwards [hf.lines,hg.lines,he.collision_terms k] with z hz hg' hc
  refine ⟨?_,hz.gain_time,hz.loss_time,hz.equation⟩
  filter_upwards [hg'.velocity,hc] with t hv h
  exact ⟨hv.1.congr h.1.symm,
    hv.2.congr (h.2.symm.mono fun w hw => congrArg (‖z.2 - w‖ ^ k.γ * ·) hw)⟩

/-- On any fixed pre-focus slice the constructed solution agrees with
every conservative mild competitor, with no assumptions on versions. -/
theorem unique_before_focus_ae_slice {R : ℝ} (hd : 0 < d)
    (hf : ConservativeMildOn k d 2 f) (hball : GasBall k R f)
    (hg : ConservativeMildAEBefore k d g) (ht : t ∈ Ico (0 : ℝ) 1) :
    (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2) := by
  obtain ⟨g',hg',he⟩ := (hg t ht).representative ht.1
  have h := comparison_unique_of_conservative hd (hf.mono (ht.2.le.trans (by norm_num)))
    hg' hball ht.2 t ⟨ht.1,le_rfl⟩
  exact h.trans (he.slice ⟨ht.1,le_rfl⟩).symm

private theorem comparison_ae_slab {R : ℝ} (hd : 0 < d)
    (hf : ConservativeMildOn k d 2 f) (hball : GasBall k R f)
    (hg : ConservativeMildAEOn k d T g) (hT : T ∈ Ico (0 : ℝ) 1) :
    (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2)
      =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod volume)]
      (fun p => g p.1 p.2.1 p.2.2) := by
  obtain ⟨g',hg',he⟩ := hg.representative hT.1
  have h := comparison_unique_of_conservative hd (hf.mono (hT.2.le.trans (by norm_num)))
    hg' hball hT.2
  refine EventuallyEq.trans ?_ he.spacetime.symm
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.borel hg'.borel)).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact h t ht

/-- Space-time uniqueness for every nonnegative conservative mild
competitor of Theorem 1, §2.4. A countable exhaustion avoids assuming
that the original equality set is Borel. -/
theorem unique_before_focus_ae {R : ℝ} (hd : 0 < d)
    (hf : ConservativeMildOn k d 2 f) (hball : GasBall k R f)
    (hg : ConservativeMildAEBefore k d g) :
    (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2)
      =ᵐ[(volume.restrict (Ico 0 1)).prod (volume.prod volume)]
      (fun p => g p.1 p.2.1 p.2.2) := by
  let Q := {q : ℚ // (q : ℝ) ∈ Ico (0 : ℝ) 1}
  have hcover : Ico (0 : ℝ) 1 ×ˢ (univ : Set (Vel × Vel)) =
      ⋃ q : Q, Icc (0 : ℝ) (q.val : ℝ) ×ˢ univ := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hp.1.2
      exact mem_iUnion.mpr ⟨⟨q,hp.1.1.trans hq.le,hq'⟩,⟨hp.1.1,hq.le⟩,hp.2⟩
    · intro hp
      obtain ⟨q,hq⟩ := mem_iUnion.mp hp
      exact ⟨⟨hq.1.1,hq.1.2.trans_lt q.property.2⟩,hq.2⟩
  rw [Measure.restrict_prod_eq_prod_univ, hcover]
  refine (ae_restrict_iUnion_iff _ _).mpr fun q => ?_
  rw [← Measure.restrict_prod_eq_prod_univ]
  exact comparison_ae_slab hd hf hball (hg _ q.property) q.property

end BoltzmannBlowup
