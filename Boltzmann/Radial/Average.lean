module

public import Boltzmann.Radial.Smooth
public import Boltzmann.Radial.Tests
public import Boltzmann.Radial.Trace

/-!
# The averaged singularity and the pointwise modulus

At the end of §2 the three clauses of Theorem 1 (`theo:main`) imply the same singular
rate for smooth local averages, a sharp modulus for the preceding derivative,
and the weak time Sobolev threshold. `Blowup.phaseMean_estimate`,
`Blowup.phaseMean_modulus`, `Blowup.memTimeSobolev_phaseMean_iff`, and
`Blowup.pointwise_modulus` give these implications. The constants and
the neighbourhood of the singular time work for every admissible test
simultaneously.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory
open scoped Topology

variable {a ε δ c C : ℝ} {n k : ℕ} {f : Gas} {ψ : Vel × Vel → ℝ}

private theorem iteratedDeriv_of_sequence {s : Set ℝ} (hs : IsOpen s) {D : ℕ → ℝ → ℝ}
    (hd : ∀ i < k, ∀ t ∈ s, HasDerivAt (D i) (D (i + 1) t) t) {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv k (D 0) t = D k t := by
  induction k generalizing t with
  | zero => rw [iteratedDeriv_zero]
  | succ i ih =>
    have he : iteratedDeriv i (D 0) =ᶠ[𝓝 t] D i := by
      filter_upwards [hs.mem_nhds ht] with y hy
      exact ih (fun j hj => hd j (Nat.lt_succ_of_lt hj)) hy
    rw [iteratedDeriv_succ]
    exact ((hd i (Nat.lt_succ_self i) _ ht).congr_of_eventuallyEq he).deriv

/-- Successive derivatives of the observable at interior times before the focus. -/
theorem PhaseTest.hasDerivAt_before (hψ : PhaseTest δ ψ) (hf : SmoothOffFocus f)
    (i : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (phaseMean ψ (slabD i f)) (phaseMean ψ (slabD (i + 1) f) t) t :=
  hψ.hasDerivAt_phaseMean isOpen_Ioo ht
    ((hf.contDiffOn_slabD i).continuousOn.mono (prod_mono_left Ioo_subset_Ico_self))
    ((hf.contDiffOn_slabD (i + 1)).continuousOn.mono (prod_mono_left Ioo_subset_Ico_self))
    (fun _ h => hf.hasDerivAt_slabD i h)

/-- The derivative of order `i` of the observable is the phase mean of the
corresponding time derivative before the focus. -/
theorem PhaseTest.iteratedDeriv_before (hψ : PhaseTest δ ψ) (hf : SmoothOffFocus f)
    (i : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv i (phaseMean ψ f) t = phaseMean ψ (slabD i f) t := by
  simpa only [slabD_zero] using iteratedDeriv_of_sequence (k := i)
    (D := fun j => phaseMean ψ (slabD j f)) isOpen_Ioo
    (fun j _ _ h => hψ.hasDerivAt_before hf j h) ht

/-- Identification of averaged derivatives up to order `k`, also at the focus. -/
theorem PhaseTest.iteratedDeriv_through (hψ : PhaseTest δ ψ) (hf : PhaseRegular k f)
    {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) :
    iteratedDeriv i (phaseMean ψ f) t = phaseMean ψ (slabD i f) t := by
  have hd (j : ℕ) (hj : j < i) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 2) :
      HasDerivAt (phaseMean ψ (slabD j f)) (phaseMean ψ (slabD (j + 1) f) y) y :=
    hψ.hasDerivAt_phaseMean isOpen_Ioo hy
      ((hf.continuousOn_slabD (hj.le.trans hi)).mono (prod_mono_left Ioo_subset_Icc_self))
      ((hf.continuousOn_slabD (Nat.succ_le_of_lt (hj.trans_le hi))).mono
        (prod_mono_left Ioo_subset_Icc_self))
      (fun _ h => hf.hasDerivAt_slabD (hj.trans_le hi) h)
  simpa only [slabD_zero] using iteratedDeriv_of_sequence (k := i)
    (D := fun j => phaseMean ψ (slabD j f)) isOpen_Ioo hd ht

private theorem before_one {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 1 - u ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩

private theorem Blowup.slab_before (h : Blowup a n k ε δ c C f) (hf : SmoothOffFocus f) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
      c * ε ^ 2 * rate a n u ≤ -slabD (k + 1) f (1 - u) x v ∧
      -slabD (k + 1) f (1 - u) x v ≤ C * ε ^ 2 * rate a n u := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h] with u hu h'
  intro x v hx
  rw [hf.slabD_eq _ (before_one hu)]
  exact h' x v hx

private theorem Blowup.mean_before (h : Blowup a n k ε δ c C f) (hf : SmoothOffFocus f) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ ψ : Vel × Vel → ℝ, PhaseTest δ ψ →
      c * ε ^ 2 * rate a n u ≤ -phaseMean ψ (slabD (k + 1) f) (1 - u) ∧
      -phaseMean ψ (slabD (k + 1) f) (1 - u) ≤ C * ε ^ 2 * rate a n u := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h.slab_before hf] with u hu h'
  intro ψ hψ
  exact hψ.bounds ((hf.contDiffOn_slabD (k + 1)).continuousOn.comp_continuous
    (Continuous.prodMk_right (1 - u)) fun _ => ⟨Ioo_subset_Ico_self (before_one hu), mem_univ _⟩)
    h'

/-- The signed blow-up estimate for `M^(k+1)` in §2, with the constants in `eq:blow`. -/
theorem Blowup.phaseMean_estimate (h : Blowup a n k ε δ c C f) (hf : SmoothOffFocus f) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ ψ : Vel × Vel → ℝ, PhaseTest δ ψ →
      c * ε ^ 2 * rate a n u ≤ -iteratedDeriv (k + 1) (phaseMean ψ f) (1 - u) ∧
      -iteratedDeriv (k + 1) (phaseMean ψ f) (1 - u) ≤ C * ε ^ 2 * rate a n u := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h.mean_before hf] with u hu h'
  intro ψ hψ
  rw [hψ.iteratedDeriv_before hf _ (before_one hu)]
  exact h' ψ hψ

/-- The weak Sobolev threshold for the mean, including failure at equality.
No derivative hypothesis on the observable is needed. -/
theorem Blowup.memTimeSobolev_phaseMean_iff (h : Blowup a n k ε δ c C f)
    (hf : SmoothOffFocus f) (hr : PhaseRegular k f) (ha : 0 ≤ a) (hε : 0 < ε)
    (hc : 0 < c) (hC : 0 ≤ C) (hψ : PhaseTest δ ψ) {q : ℝ} (hq : 1 ≤ q) :
    MemTimeSobolev (k + 1) q (phaseMean ψ f) ↔ q * a < 1 := by
  have hlow (i : ℕ) (hi : i ≤ k) : ContinuousOn (phaseMean ψ (slabD i f)) (Icc 0 1) :=
    (hψ.continuousOn_phaseMean (hr.continuousOn_slabD hi)).mono
      (Icc_subset_Icc le_rfl (by norm_num))
  have hhigh := hψ.continuousOn_phaseMean (hf.contDiffOn_slabD (k + 1)).continuousOn
  have he := memTimeSobolev_iff_of_rate (D := fun i => phaseMean ψ (slabD i f))
    ha hq (show 0 < c * ε ^ 2 by positivity) (show 0 ≤ C * ε ^ 2 by positivity)
    hlow hhigh (fun i _ _ ht => hψ.hasDerivAt_before hf i ht)
    ((h.mean_before hf).mono fun _ hu => hu ψ hψ)
  simpa only [slabD_zero] using he

/-- The two-sided modulus for the preceding derivative of the mean. The time
threshold is uniform in the averaging function. -/
theorem Blowup.phaseMean_modulus (h : Blowup a n k ε δ c C f)
    (hf : SmoothOffFocus f) (hr : PhaseRegular k f) (ha : 0 ≤ a) (ha1 : a < 1)
    (hc : 0 ≤ c) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ ψ : Vel × Vel → ℝ, PhaseTest δ ψ →
      c * ε ^ 2 * (u * rate a n u) ≤
        iteratedDeriv k (phaseMean ψ f) (1 - u) - iteratedDeriv k (phaseMean ψ f) 1 ∧
      iteratedDeriv k (phaseMean ψ f) (1 - u) - iteratedDeriv k (phaseMean ψ f) 1 ≤
        C * ε ^ 2 * D * (u * rate a n u) := by
  obtain ⟨D, hD, hmod⟩ := trace_modulus ha ha1 n
  obtain ⟨T, hT, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h.mean_before hf)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hmod, Ioc_mem_nhdsGT hT, Ioo_mem_nhdsGT zero_lt_one] with u h' hu hu'
  intro ψ hψ
  have hlow : ContinuousOn (phaseMean ψ (slabD k f)) (Ioc 0 1) :=
    (hψ.continuousOn_phaseMean (hr.continuousOn_slabD le_rfl)).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num)))
  have hhigh := (hψ.continuousOn_phaseMean (hf.contDiffOn_slabD (k + 1)).continuousOn).mono
    Ioo_subset_Ico_self
  rw [hψ.iteratedDeriv_before hf k (before_one hu'),
    hψ.iteratedDeriv_through hr le_rfl (by constructor <;> norm_num)]
  exact h' (mul_nonneg hc (sq_nonneg ε)) (mul_nonneg hC (sq_nonneg ε)) hlow hhigh
    (fun _ ht => hψ.hasDerivAt_before hf k ht)
    (fun _ hx => hsmall (Ioc_subset_Ioc_right hu.2 hx) ψ hψ)

/-- The pointwise counterpart of the preceding estimate, uniform on the original
phase ball, including the value of the actual time derivative at one. -/
theorem Blowup.pointwise_modulus (h : Blowup a n k ε δ c C f)
    (hf : SmoothOffFocus f) (hr : PhaseRegular k f) (ha : 0 ≤ a) (ha1 : a < 1)
    (hc : 0 ≤ c) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
      c * ε ^ 2 * (u * rate a n u) ≤ timeD k f (1 - u) x v - timeD k f 1 x v ∧
      timeD k f (1 - u) x v - timeD k f 1 x v ≤ C * ε ^ 2 * D * (u * rate a n u) := by
  obtain ⟨D, hD, hmod⟩ := trace_modulus ha ha1 n
  obtain ⟨T, hT, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h.slab_before hf)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hmod, Ioc_mem_nhdsGT hT, Ioo_mem_nhdsGT zero_lt_one] with u h' hu hu'
  intro x v hxv
  have hlow : ContinuousOn (fun y => slabD k f y x v) (Ioc 0 1) := by
    apply (hr.continuousOn_slabD le_rfl).comp' (f := fun y => (y, x, v)) (by fun_prop)
    exact fun _ hy => ⟨⟨hy.1.le, hy.2.trans (by norm_num)⟩, mem_univ _⟩
  have hhigh : ContinuousOn (fun y => slabD (k + 1) f y x v) (Ioo 0 1) := by
    apply (hf.contDiffOn_slabD (k + 1)).continuousOn.comp'
      (f := fun y => (y, x, v)) (by fun_prop)
    exact fun _ hy => ⟨Ioo_subset_Ico_self hy, mem_univ _⟩
  rw [← hf.slabD_eq k (before_one hu'), ← hr.slabD_eq le_rfl (by constructor <;> norm_num)]
  exact h' (mul_nonneg hc (sq_nonneg ε)) (mul_nonneg hC (sq_nonneg ε)) hlow hhigh
    (fun _ ht => hf.hasDerivAt_slabD k ht x v)
    (fun _ hx => hsmall (Ioc_subset_Ioc_right hu.2 hx) x v hxv)

end Boltzmann
