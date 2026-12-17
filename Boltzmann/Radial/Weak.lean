module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak time derivatives on the open unit interval

For the assertion about `W^{k+1,q}(0,1)` after `eq:radial` (2.4) in §2,
`MemTimeSobolev` uses successive weak derivatives against smooth tests
supported in the open interval. The theorem `memTimeSobolev_iff_memLp`
allows a classical derivative sequence in the interior. The proof uses
integration by parts and the fundamental lemma of the calculus of variations.
No regularity at the singular endpoint is required.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- The weak derivative relation on `(0,1)` against smooth compactly supported tests. -/
def WeakTimeDerivative (f g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 →
    (∫ t in Ioo (0 : ℝ) 1, deriv φ t * f t) = -(∫ t in Ioo (0 : ℝ) 1, φ t * g t)

/-- The finite-exponent Sobolev space of time functions on `(0,1)` in §2. The
auxiliary functions are representatives of the weak derivatives. -/
def MemTimeSobolev (r : ℕ) (q : ℝ) (f : ℝ → ℝ) : Prop :=
  1 ≤ q ∧ ∃ D : ℕ → ℝ → ℝ, D 0 = f ∧
    (∀ i ≤ r, MemLp (D i) (ENNReal.ofReal q) (volume.restrict (Ioo 0 1))) ∧
    (∀ i < r, WeakTimeDerivative (D i) (D (i + 1)))

private theorem continuous_test_product {f φ : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (hφ : Continuous φ) (hs : tsupport φ ⊆ Ioo 0 1) :
    Continuous (fun t => φ t * f t) :=
  continuous_of_tsupport fun _ ht =>
    hφ.continuousAt.mul (hf.continuousAt (isOpen_Ioo.mem_nhds (hs (tsupport_mul_subset_left ht))))

private theorem integrable_test_product {f φ : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ioo 0 1)) (hφ : Continuous φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo 0 1) :
    Integrable (fun t => φ t * f t) := by
  have sub : Function.support (fun t => φ t * f t) ⊆ tsupport φ :=
    (subset_tsupport _).trans tsupport_mul_subset_left
  apply (integrableOn_iff_integrable_of_support_subset sub).1
  exact IntegrableOn.continuousOn_mul hφ.continuousOn
    (hf.integrableOn_compact_subset hs hk) hk

/-- Integration by parts identifies a continuous classical derivative with a weak one.
Compact support of the test removes boundary terms at both endpoints. -/
theorem weakTimeDerivative_of_hasDerivAt {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo 0 1)) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g t) t) :
    WeakTimeDerivative f g := by
  intro φ hφ _ hs
  have hf : ContinuousOn f (Ioo 0 1) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hF := continuous_test_product hf hφ.continuous hs
  have h₁ := continuous_test_product hf (hφ.continuous_deriv (by simp))
    (tsupport_deriv_subset.trans hs)
  have h₂ := continuous_test_product hg hφ.continuous hs
  have h₀ : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hx => (hs hx).1.false
  have h₁' : φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun hx => (hs hx).2.false
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => φ t * f t) (f' := fun t => deriv φ t * f t + φ t * g t)
    zero_le_one hF.continuousOn (fun t ht =>
      ((hφ.differentiable (by simp) t).hasDerivAt).mul (hd t ht))
    ((h₁.add h₂).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_add (h₁.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (h₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self), h₀, h₁',
    zero_mul, zero_mul, sub_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Uniqueness of a locally integrable weak derivative for almost everywhere equal
time functions. -/
theorem WeakTimeDerivative.unique {f f' g g' : ℝ → ℝ}
    (h : WeakTimeDerivative f g) (h' : WeakTimeDerivative f' g')
    (hf : f =ᵐ[volume.restrict (Ioo 0 1)] f')
    (hg : LocallyIntegrableOn g (Ioo 0 1)) (hg' : LocallyIntegrableOn g' (Ioo 0 1)) :
    g =ᵐ[volume.restrict (Ioo 0 1)] g' := by
  rw [← sub_ae_eq_zero]
  apply (ae_restrict_iff' measurableSet_Ioo).2
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.sub hg')
  intro φ hφ hk hs
  have hi := integrable_test_product hg hφ.continuous hk hs
  have hi' := integrable_test_product hg' hφ.continuous hk hs
  have he : (∫ t in Ioo (0 : ℝ) 1, deriv φ t * f t) =
      (∫ t in Ioo (0 : ℝ) 1, deriv φ t * f' t) :=
    integral_congr_ae (hf.mono fun _ ht => congrArg (deriv φ _ * ·) ht)
  rw [h φ hφ hk hs, h' φ hφ hk hs, neg_inj] at he
  have heq (G : ℝ → ℝ) :
      (∫ t in Ioo (0 : ℝ) 1, φ t * G t) = (∫ t, φ t * G t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport (fun hmem => ht (hs hmem)), zero_mul]
  rw [heq, heq] at he
  simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
  rw [integral_sub hi hi', sub_eq_zero]
  exact he

/-- Classical derivatives in the interior may be used to decide membership in the
weak Sobolev space. All endpoint restrictions enter through `MemLp`. -/
theorem memTimeSobolev_iff_memLp {D : ℕ → ℝ → ℝ} {r : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (hc : ∀ i ≤ r, ContinuousOn (D i) (Ioo 0 1))
    (hd : ∀ i < r, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (D i) (D (i + 1) t) t) :
    MemTimeSobolev r q (D 0) ↔
      ∀ i ≤ r, MemLp (D i) (ENNReal.ofReal q) (volume.restrict (Ioo 0 1)) := by
  have hw (i : ℕ) (hi : i < r) : WeakTimeDerivative (D i) (D (i + 1)) :=
    weakTimeDerivative_of_hasDerivAt (hc _ hi) (hd i hi)
  constructor
  · rintro ⟨_, G, hg0, hg, hwg⟩
    have he (i : ℕ) (hi : i ≤ r) : G i =ᵐ[volume.restrict (Ioo 0 1)] D i := by
      induction i with
      | zero => exact Eventually.of_forall fun t => congrFun hg0 t
      | succ i ih =>
        have hgi : IntegrableOn (G (i + 1)) (Ioo 0 1) :=
          (hg _ hi).integrable (ENNReal.one_le_ofReal.2 hq)
        exact (hwg i hi).unique (hw i hi) (ih (Nat.le_of_succ_le hi))
          hgi.locallyIntegrableOn ((hc _ hi).locallyIntegrableOn measurableSet_Ioo)
    exact fun i hi => (hg i hi).ae_eq (he i hi)
  · intro h
    exact ⟨hq, D, rfl, h, hw⟩

end Boltzmann
