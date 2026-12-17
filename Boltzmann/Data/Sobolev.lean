module

public import Boltzmann.Data.SobolevSlice
public import Boltzmann.Derivatives

/-!
# Continuity in every phase Sobolev space

In §5, Theorem 1 (`theo:main` (ii)), the polynomial envelope bounds all phase
derivatives. We first change to transported variables, so a single integrable
majorant gives continuity in time of every Fourier mode, including at t = 1. Then
the high-derivative estimate of `weighted_phaseTransform_of_W` gives a second
dominated convergence argument on the frequency side. This proves
`continuousSobolev_of_W`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set Topology Real
open scoped ContDiff

/-- A sheared dominated convergence argument for any continuous family of integrands. -/
theorem continuousOn_integral_of_W {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p A : ℝ} (hp : 3 < p) {g : ℝ × Vel × Vel → E}
    (hc : ContinuousOn g (Icc 0 2 ×ˢ univ))
    (hw : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖g (t, x, v)‖ ≤ A * W p t x v) :
    ContinuousOn (fun t => ∫ z : Vel × Vel, g (t, z)) (Icc (0 : ℝ) 2) := by
  let F := fun (t : ℝ) (z : Vel × Vel) => g (t, z.1 + (t - 1) • z.2, z.2)
  have he (t : ℝ) : (∫ z : Vel × Vel, g (t, z)) = ∫ z, F t z :=
    (integral_flight_shear (t - 1) (fun z => g (t, z))).symm
  simp_rw [he]
  apply continuousOn_of_dominated (F := F) (bound := fun z => A * W p 1 z.1 z.2)
  · intro t ht
    have hf : Continuous (F t) := hc.comp_continuous
      (f := fun z : Vel × Vel => (t, z.1 + (t - 1) • z.2, z.2)) (by fun_prop)
      (fun _ => ⟨ht, mem_univ _⟩)
    exact hf.aestronglyMeasurable
  · intro t ht
    refine Eventually.of_forall fun z => (hw t ht _ _).trans_eq ?_
    rw [W_shear]
    simp [W, H, Y, mul_comm]
  · exact (integrable_W hp 1).const_mul _
  · refine Eventually.of_forall fun z => ?_
    exact hc.comp' (f := fun t : ℝ => (t, z.1 + (t - 1) • z.2, z.2)) (by fun_prop)
      (fun _ ht => ⟨ht, mem_univ _⟩)

/-- Each Fourier mode is continuous in time throughout the closed slab. -/
theorem continuousOn_phaseTransform_of_W {p A : ℝ} (hp : 3 < p) {f : Gas}
    (hc : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ))
    (hw : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, |f t x v| ≤ A * W p t x v) (w : Vel × Vel) :
    ContinuousOn (fun t => phaseTransform (fun z => f t z.1 z.2) w) (Icc (0 : ℝ) 2) := by
  let G := fun z : ℝ × Vel × Vel =>
    fourierChar (-phasePair z.2 w) • (f z.1 z.2.1 z.2.2 : ℂ)
  have hG : ContinuousOn G (Icc 0 2 ×ˢ univ) := by
    have hL : Continuous (fun z : ℝ × Vel × Vel => fourierChar (-phasePair z.2 w)) :=
      continuous_fourierChar.comp ((phasePair.flip w).continuous.comp continuous_snd).neg
    exact hL.continuousOn.smul (Complex.continuous_ofReal.comp_continuousOn hc)
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
      ‖G (t, x, v)‖ ≤ A * W p t x v := by
    simpa only [G, Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs] using hw t ht x v
  apply (continuousOn_integral_of_W hp hG hB).congr
  intro t ht
  have ht' : Continuous (fun z : Vel × Vel => f t z.1 z.2) :=
    hc.comp_continuous (f := fun z : Vel × Vel => (t, z)) (by fun_prop) (fun _ => ⟨ht, mem_univ _⟩)
  exact congrFun (phaseTransform_eq_fourierIntegral
    (integrable_le_of_W hp t ht'.measurable (hw t ht)).1) w

private theorem weighted_fourier_diff_le {a M : ℝ} {u v : ℂ} {w : Vel × Vel}
    (hu : normWeight a w * ‖u‖ ^ 2 ≤ M) (hv : normWeight a w * ‖v‖ ^ 2 ≤ M) :
    normWeight a w * ‖u - v‖ ^ 2 ≤ 4 * M := by
  have h : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2,
      sq_nonneg (‖u‖ - ‖v‖)]
  exact (mul_le_mul_of_nonneg_left h (normWeight_nonneg _ _)).trans (by linarith only [hu, hv])

/-- The Sobolev continuity assertion of `theo:main` (ii) follows from
phase smoothness, joint continuity and the zeroth-time part of `eq:approx`. -/
theorem continuousSobolev_of_W {p : ℝ} (hp : 5 < p) {f : Gas}
    (hsm : ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (hc : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ))
    (hw : ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j f t x v‖ ≤ A * W p t x v) (a : ℝ) (ha : 0 ≤ a) : ContinuousSobolev a f := by
  choose A hA hW using hw
  let n := ⌈2 * a + 4⌉₊
  let U := fun t => phaseTransform (fun z => f t z.1 z.2)
  have hn : 2 * a + 4 ≤ n := Nat.le_ceil _
  have hp' : 3 < p := by linarith
  have hw' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (j : ℕ) (z : Vel × Vel) :
      ‖iteratedFDeriv ℝ j (fun y : Vel × Vel => f t y.1 y.2) z‖ ≤ A j * W p t z.1 z.2 :=
    hW j t ht z.1 z.2
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :=
    (sobolev_slice_of_W hp' ha hn (hsm t ht) hA (hw' t ht)).1
  have hfreq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :=
    weighted_phaseTransform_of_W hp' ha hn (hsm t ht) (hw' t ht)
  have hu (w : Vel × Vel) : ContinuousOn (fun t => U t w) (Icc (0 : ℝ) 2) :=
    continuousOn_phaseTransform_of_W hp' hc (A := A 0)
      (fun t ht x v => by simpa only [norm_phaseD_zero] using hW 0 t ht x v) w
  refine ⟨hmem, fun t ht => ?_⟩
  let D := fun (u : ℝ) (w : Vel × Vel) => normWeight a w * ‖U u w - U t w‖ ^ 2
  have hcont : ContinuousOn (fun u => ∫ w, D u w) (Icc (0 : ℝ) 2) := by
    apply continuousOn_of_dominated (F := D)
      (bound := fun w => 4 * (frequencyBound p n A ^ 2 * frequencyTail w))
    · intro u hu'
      have hm₁ : Measurable (U u) := (continuous_phaseTransform (hmem u hu').1).measurable
      have hm₂ : Measurable (U t) := (continuous_phaseTransform (hmem t ht).1).measurable
      exact Measurable.aestronglyMeasurable (by unfold D normWeight; fun_prop)
    · intro u hu'
      refine Eventually.of_forall fun w => ?_
      unfold D U
      rw [Real.norm_of_nonneg (mul_nonneg (normWeight_nonneg _ _) (sq_nonneg _))]
      exact weighted_fourier_diff_le (hfreq u hu' w) (hfreq t ht w)
    · exact (integrable_frequencyTail.const_mul _).const_mul _
    · exact Eventually.of_forall fun w =>
        (((hu w).sub continuousOn_const).norm.pow 2).const_mul _
  have hed : (∫ w, D t w) = 0 := by simp [D]
  have hlim : Tendsto (fun u => ∫ w, D u w) (𝓝[Icc 0 2] t) (𝓝 (∫ w, D t w)) := hcont t ht
  rw [hed] at hlim
  exact hlim

/-- The Sobolev inequality in the final corollary. The constant uses only
the derivative bounds at orders zero and n, independent of the cutoff. -/
theorem phaseNorm_le_of_W {p a ε : ℝ} (hp : 5 < p) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) {n : ℕ} (hn : 2 * a + 4 ≤ n) {f : Gas}
    (hsm : ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j)
    (hw : ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖phaseD j f t x v‖ ≤ A j * ε * W p t x v)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    MemSobolev a (fun z => f t z.1 z.2) ∧
    phaseNorm a (fun z => f t z.1 z.2) ≤
      (frequencyBound p n A * Real.sqrt (∫ w, frequencyTail w)) * ε := by
  have h := sobolev_slice_of_W (show 3 < p by linarith) ha hn (hsm t ht)
    (fun j => mul_nonneg (hA j) hε) (fun j z => hw j t ht z.1 z.2)
  exact ⟨h.1, h.2.trans_eq (by unfold frequencyBound; ring)⟩

end Boltzmann
