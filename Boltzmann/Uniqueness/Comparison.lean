module

public import Boltzmann.Uniqueness.Contact

/-!
# A comparison principle for §6

Comparison starts at the initial time and restarts at time one.
A putative first contact occurs in the interior of the competitor's
time interval. Continuity gives equality at the focus and the closing
endpoint without any derivative assumptions there.

Section 6 (`sec:consequences`). See `Uniqueness.eq_zero_of_no_contact` and
`Uniqueness.eq_of_no_contact`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open Geometry Set Topology Filter

/-- A signed contact with the barrier and the simultaneous earlier bound. -/
structure Contact (h : Gas) (q η K ε T M t : ℝ) (x v : Vel) (ι : ℝ) : Prop where
  /-- The barrier can have arbitrarily small amplitude. -/
  amplitude : M ∈ Ioc (0 : ℝ) 1
  /-- The comparison time is interior. -/
  interior : t ∈ Ioo (0 : ℝ) T
  /-- No equation is needed at the exceptional time. -/
  ordinary : t ≠ 1
  /-- The sign has unit magnitude. -/
  unit : |ι| = 1
  /-- The signed difference is exactly the barrier at the contact. -/
  eq : ι * h t x v = barrier q η M K ε t x v
  /-- The barrier bounds all earlier phase values. -/
  bound : ∀ u ∈ Icc (0 : ℝ) t, ∀ y w, |h u y w| ≤ barrier q η M K ε u y w

variable {h f g : Gas} {p ξ η K ε l r T t M q ι : ℝ} {x v : Vel}

/-- At contact the bound holds, in particular, at the final time of comparison. -/
theorem Contact.current (hc : Contact h q η K ε T M t x v ι) (y w : Vel) :
    |h t y w| ≤ barrier q η M K ε t y w :=
  hc.bound _ ⟨hc.interior.1.le, le_rfl⟩ _ _

/-- A nonzero difference exceeds some positive member of the family. -/
theorem exists_small_barrier (hε : 0 < ε) (hne : h t x v ≠ 0) (q η K : ℝ) :
    ∃ M ∈ Ioc (0 : ℝ) 1, barrier q η M K ε t x v ≤ |h t x v| := by
  have hb := barrier_pos zero_lt_one hε q η K t x v
  let M := min 1 (|h t x v| / barrier q η 1 K ε t x v)
  have hm : M ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (div_pos (abs_pos.mpr hne) hb),
    min_le_left _ _⟩
  refine ⟨M, hm, ?_⟩
  have hle : M ≤ |h t x v| / barrier q η 1 K ε t x v := min_le_right _ _
  exact (show barrier q η M K ε t x v = M * barrier q η 1 K ε t x v by
    unfold barrier; ring).trans_le ((le_div_iff₀ hb).mp hle)

/-- At the first failure after a time of agreement we have simultaneous
control from time zero, including the interval prior to the restart. -/
theorem contact_of_failure {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ u ∈ Icc (0 : ℝ) T, ∀ y w, |h u y w| ≤ D * W p u y w)
    (hc : OnSlab h 0 T) (hT : T ≤ 2) (hξ : 0 < ξ) (hη : η < 1)
    (hε : 0 < ε) (hK : 0 ≤ K) (hsmall : K * ε ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ T) (ho : ∀ u ∈ Ioo l r, u ≠ 1)
    (hi : ∀ u ∈ Icc (0 : ℝ) l, ∀ y w, h u y w = 0)
    (ht : t ∈ Ioo l r) (hne : h t x v ≠ 0) :
    ∃ M τ y w ι, Contact h (p - ξ) η K ε T M τ y w ι := by
  obtain ⟨M, hM, hbad⟩ := exists_small_barrier hε hne (p - ξ) η K
  obtain ⟨R, hR⟩ := barrier_tail hD hb hT hξ hη hM.1 hε hK hsmall
  have htT := ht.2.le.trans hr
  have hz (u : ℝ) (hu : u ∈ Icc (0 : ℝ) l) (y w : Vel) :
      |h u y w| < barrier (p - ξ) η M K ε u y w := by
    rw [hi u hu, abs_zero]
    exact barrier_pos hM.1 hε _ _ _ _ _ _
  obtain ⟨τ, hτ, y, w, ι, hι, heq, hbound⟩ :=
    first_contact (hc.mono hl htT) (barrier_continuous hη) (hz l ⟨hl, le_rfl⟩)
      ⟨R, fun u hu => hR u (Icc_subset_Icc hl htT hu)⟩
      ⟨t, ⟨ht.1.le, le_rfl⟩, x, v, hbad⟩
  refine ⟨M, τ, y, w, ι, hM, ⟨hl.trans_lt hτ.1, (hτ.2.trans_lt ht.2).trans_le hr⟩,
    ho _ ⟨hτ.1, hτ.2.trans_lt ht.2⟩, hι, heq, ?_⟩
  intro u hu y' w'
  rcases le_total u l with hul | hlu
  · exact (hz u ⟨hu.1, hul⟩ _ _).le
  · exact hbound _ ⟨hlu, hu.2⟩ _ _

/-- Excluding contacts at all ordinary interior times proves equality
on the closed slab, with a restart at time one if necessary. -/
theorem eq_zero_of_no_contact {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ u ∈ Icc (0 : ℝ) T, ∀ y w, |h u y w| ≤ D * W p u y w)
    (hc : OnSlab h 0 T) (hi : ∀ y w, h 0 y w = 0) (hT : T ∈ Icc (0 : ℝ) 2)
    (hξ : 0 < ξ) (hη : η < 1) (hε : 0 < ε) (hK : 0 ≤ K) (hsmall : K * ε ≤ 1)
    (hno : ∀ M τ y w ι, ¬ Contact h (p - ξ) η K ε T M τ y w ι) :
    ∀ u ∈ Icc (0 : ℝ) T, ∀ y w, h u y w = 0 := by
  let vanishes := fun r : ℝ => ∀ u ∈ Icc (0 : ℝ) r, ∀ y w, h u y w = 0
  have hstep (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ T) (ho : ∀ u ∈ Ioo l r, u ≠ 1)
      (hprior : vanishes l) : vanishes r := by
    have hopen (u : ℝ) (hu : u ∈ Ioo l r) (y w : Vel) : h u y w = 0 := by
      by_contra hne
      obtain ⟨M, τ, y', w', ι, h'⟩ := contact_of_failure hD hb hc hT.2 hξ hη hε hK hsmall
        hl hr ho hprior hu hne
      exact hno _ _ _ _ _ h'
    intro u hu y w
    rcases le_or_gt u l with hul | hlu
    · exact hprior _ ⟨hu.1, hul⟩ _ _
    have hnh : 𝓝[<] u ≤ 𝓝[Icc 0 T] u := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hlu]
      exact nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc hl (hu.2.trans hr)))
    have hlim := ((hc.time y w) u ⟨hu.1, hu.2.trans hr⟩).tendsto.mono_left hnh
    apply tendsto_nhds_unique hlim
    rw [← nhdsWithin_Ioo_eq_nhdsLT hlu]
    apply tendsto_const_nhds.congr'
    exact eventually_mem_nhdsWithin.mono fun u' hu' =>
      (hopen u' ⟨hu'.1, hu'.2.trans_le hu.2⟩ y w).symm
  have hzero : vanishes 0 := by
    intro u hu y w
    rw [le_antisymm hu.2 hu.1, hi]
  rcases le_total T 1 with h | h
  · exact hstep 0 T le_rfl le_rfl (fun u hu => (hu.2.trans_le h).ne) hzero
  · exact hstep 1 T zero_le_one le_rfl (fun u hu => hu.1.ne')
      (hstep 0 1 le_rfl h (fun u hu => hu.2.ne) hzero)

/-- Reduction of the §6 uniqueness goal to the exclusion of one signed contact.
The arbitrary constant in the competitor's decay bound is used only to
justify compactness of the contact set. -/
theorem eq_of_no_contact {γ : ℝ} {N : Bool} {μ : MeasureTheory.Measure ℝ}
    {datum : Vel → Vel → ℝ} {A : ℝ} (hf : Solves γ μ datum f)
    (hg : Competitor p γ μ N datum T g) (hA : 0 ≤ A)
    (hb : ∀ u ∈ Icc (0 : ℝ) 2, ∀ y w, |f u y w| ≤ A * W p u y w)
    (hT : T ∈ Icc (0 : ℝ) 2) (hξ : 0 < ξ) (hη : η < 1) (hε : 0 < ε)
    (hK : 0 ≤ K) (hsmall : K * ε ≤ 1)
    (hno : ∀ M τ y w ι, ¬ Contact (g - f) (p - ξ) η K ε T M τ y w ι) :
    ∀ u ∈ Icc (0 : ℝ) T, ∀ y w, g u y w = f u y w := by
  obtain ⟨D, hD, hd⟩ := hg.bounded
  have hgf : ∀ u ∈ Icc (0 : ℝ) T, ∀ y w, |(g - f) u y w| ≤ (D + A) * W p u y w := by
    intro u hu y w
    simp only [Pi.sub_apply, add_mul]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_of_nonneg (hg.nonneg u hu _ _)).trans_le (hd u hu _ _))
      (hb u ⟨hu.1, hu.2.trans hT.2⟩ _ _))
  have hc : OnSlab (g - f) 0 T := ContinuousOn.sub hg.continuous
    ((show OnSlab f 0 2 from hf.continuous).mono le_rfl hT.2)
  have hi (y w : Vel) : (g - f) 0 y w = 0 := by
    simp only [Pi.sub_apply, hg.initial, hf.initial, sub_self]
  exact fun u hu y w => sub_eq_zero.mp (eq_zero_of_no_contact
    (add_nonneg hD hA) hgf hc hi hT hξ hη hε hK hsmall hno u hu y w)

end Boltzmann.Uniqueness
