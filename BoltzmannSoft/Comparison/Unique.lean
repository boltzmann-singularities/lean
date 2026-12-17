module

public import BoltzmannSoft.Comparison.Comparison
public import BoltzmannSoft.Conservation.Velocity
public import BoltzmannSoft.Mild.Time

/-!
# Uniqueness among mass-preserving mild solutions

Theorem 1 (`theo:main`), §2.3. We apply comparison for (1.1), `eq:be`,
using a common integrable bound for the frequencies in the envelope
ball on each compact slab. The bound is needed only almost everywhere,
including on slabs containing the focus. A countable exhaustion also
gives one exceptional set of lines for the full unbounded interval.

Main declarations `IsMildFixedPoint.unique_on_lines`,
`IsMildFixedPoint.unique`, `IsMildFixedPoint.unique_spacetime` and
`IsMildFixedPoint.unique_future_spacetime`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft

variable {k : Kernel} {R d T : ℝ} {f g : Gas}

/-- Uniform frequency majorant in the envelope ball. The exceptional
time one can be discarded for every member of the ball. -/
theorem Comparison.exists_frequencyBound (k : Kernel) (T : ℝ) (hR : 0 ≤ R) :
    ∃ B, FrequencyBound k R T B := by
  obtain ⟨A,hA,ha⟩ := loss_uniform_majorant k T
  refine ⟨fun t => R * |A t|, fun _ _ => mul_nonneg hR (abs_nonneg _),
    hA.integrable.abs.const_mul _, ?_⟩
  intro f hf
  filter_upwards [ha, ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with s hs hs'
  refine ⟨hf.gain_integrable hs', hf.loss_integrable hs', ?_⟩
  intro x v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hs x v).trans (le_abs_self _)) hR)
  unfold loss
  rw [← integral_const_mul]
  refine integral_mono (hf.loss_integrable hs' x v)
    ((partner_envelope_integrable k hs' x v).const_mul R) (fun w => ?_)
  rw [mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (hf.le ..) (speed_nonneg ..)

/-- The distinguished solution agrees with any mass-preserving
competitor along almost all whole characteristics of the slab. -/
theorem IsMildFixedPoint.unique_on_lines (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : inTime k T)
    (hg : MassMildOn k d T g) : AgreeOnLines T f g := by
  obtain ⟨_,hB⟩ := Comparison.exists_frequencyBound k T hf.1.radius_nonneg
  exact (hf.conservativeMildOn_global hd hs hT).agree_on_lines hf.1 hB hg

/-- Uniqueness almost everywhere in phase space on each time slice,
including time one. Only mass conservation is required of the competitor. -/
theorem IsMildFixedPoint.unique (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : inTime k T)
    (hg : MassMildOn k d T g) :
    ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2) :=
  fun _ ht => (hf.unique_on_lines hd hs hT hg).slice ht

/-- Spacetime uniqueness throughout an admissible compact slab. -/
theorem IsMildFixedPoint.unique_spacetime (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : inTime k T)
    (hg : MassMildOn k d T g) :
    (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2)
      =ᵐ[(volume.restrict (Icc 0 T)).prod (volume.prod volume)]
      (fun p => g p.1 p.2.1 p.2.2) :=
  (hf.unique_on_lines hd hs hT hg).spacetime

/-- In the unbounded time range a single exceptional set of free lines
suffices for all positive times, by taking a countable exhaustion. -/
theorem IsMildFixedPoint.unique_future_on_lines (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hγ : -2 < k.γ)
    (hg : ∀ T : ℝ, 0 ≤ T → MassMildOn k d T g) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ t : ℝ, 0 ≤ t →
      f t (z.1 + t • z.2) z.2 = g t (z.1 + t • z.2) z.2 := by
  have he (n : ℕ) := hf.unique_on_lines hd hs (.inl hγ) (hg n (Nat.cast_nonneg _))
  filter_upwards [ae_all_iff.mpr he] with z hz t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact hz n t ⟨ht,hn.le⟩

/-- Equality almost everywhere in the product of phase volume and time
measure on the entire half-line when γ > −2. -/
theorem IsMildFixedPoint.unique_future_spacetime (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hγ : -2 < k.γ)
    (hg : ∀ T : ℝ, 0 ≤ T → MassMildOn k d T g) :
    (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2)
      =ᵐ[(volume.restrict (Ici (0 : ℝ))).prod (volume.prod volume)]
      (fun p => g p.1 p.2.1 p.2.2) := by
  have he : Ici (0 : ℝ) ×ˢ (univ : Set (Vel × Vel)) =
      ⋃ n : ℕ, Icc 0 (n : ℝ) ×ˢ univ := by
    ext p
    constructor
    · intro hp
      obtain ⟨n,hn⟩ := exists_nat_gt p.1
      exact mem_iUnion.mpr ⟨n,⟨hp.1,hn.le⟩,hp.2⟩
    · intro hp
      obtain ⟨_,h⟩ := mem_iUnion.mp hp
      exact ⟨h.1.1,h.2⟩
  rw [Measure.restrict_prod_eq_prod_univ,he]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro n
  rw [← Measure.restrict_prod_eq_prod_univ]
  exact hf.unique_spacetime hd hs (.inl hγ) (hg n (Nat.cast_nonneg _))

end BoltzmannSoft
