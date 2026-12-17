module

public import Boltzmann.Limit.Iteration
public import Boltzmann.Limit.Words

/-!
# Approximation of the fixed-kernel solution by smooth iterates

A bounded solution of the integral equation is the limit of smooth Picard
iterates on every sufficiently short slab. The convergence in the weighted
norm is geometric. To transfer the higher word estimates, we freeze a
time slice and extend it by free transport. This lets us use the same
compactness proof as in §5 without assuming any time regularity of the
higher derivatives of the solution being approximated.

Section 4 (`sec:construction`). See `extendSlice_self` and `smooth_slices_of_approximation`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology
open scoped ContDiff

variable {p s T t C M : ℝ} {Q : ℕ → Gas → Gas → Gas} {g : Gas}

/-- The weighted error contracts with ratio at most one half. -/
theorem SmoothIteration.error (h : SmoothIteration p s T C M Q g)
    (hg : WeightedSlab p s T g) (hb : ∀ r ∈ Icc s T, SliceBound p r M g)
    (he : ∀ r ∈ Icc s T, g r = phaseStep s g (Q 0 g g) r)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc s T) :
    SliceBound p t (2 * M * (1 / 2) ^ n) (smoothIterates Q s g n - g) := by
  induction n generalizing t with
  | zero =>
    exact ((h.bounded 0 t ht).sub (hb t ht)).mono (by ring_nf; exact le_rfl)
  | succ n ih =>
    let D := 2 * M * (1 / 2) ^ n
    have hM := h.size
    have hC := h.positive
    have hD : 0 ≤ D := by unfold D; positivity
    let A := smoothIterates Q s g n
    have ha : WeightedSlab p s T A := (h.smooth n).words []
    have hq (r : ℝ) (hr : r ∈ Icc s T) :
        SliceBound p r (2 * C * M * D) (Q 0 A A - Q 0 g g) :=
      Picard.difference h.kernel h.base (h.interval.subset hr) hM.le hD
        (ha.slice hr).continuous (hg.slice hr).continuous
        (h.bounded n r hr) (hb r hr) (ih r hr)
    have h₁ := h.kernel.weighted h.interval ha ha 0
    have h₂ := h.kernel.weighted h.interval hg hg 0
    intro x v
    have hh : (smoothIterates Q s g (n + 1) - g) t x v =
        ∫ r in s..t, movingFrame (Q 0 A A - Q 0 g g) r (x - t • v, v) := by
      rw [← phaseStep_sub g ht h₁ h₂]
      simp only [Pi.sub_apply, he t ht, smoothIterates, A]
    rw [hh]
    apply (integral_movingFrame_bound ht (by positivity) hq x v).trans
    apply mul_le_mul_of_nonneg_right _ (W_pos _ _ _ _).le
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h.short hD).trans_eq (by unfold D; ring)

/-- Pointwise convergence of the smooth approximants on the closed subslab. -/
theorem SmoothIteration.converges (h : SmoothIteration p s T C M Q g)
    (hg : WeightedSlab p s T g) (hb : ∀ r ∈ Icc s T, SliceBound p r M g)
    (he : ∀ r ∈ Icc s T, g r = phaseStep s g (Q 0 g g) r)
    (t : ℝ) (ht : t ∈ Icc s T) (x v : Vel) :
    Tendsto (fun n => smoothIterates Q s g n t x v) atTop (𝓝 (g t x v)) := by
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hL := (hp.const_mul (2 * M)).mul_const (W p t x v)
  rw [mul_zero, zero_mul] at hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL
    (fun _ => norm_nonneg _) (fun n => h.error hg hb he n t ht x v)

/-- Free extension of one time slice to all real times, preserving the weight. -/
def extendSlice (t : ℝ) (f : Gas) : Gas := fun r x v => f t (x - r • v + t • v) v

/-- The extension agrees with the prescribed slice. -/
@[simp] theorem extendSlice_self (t : ℝ) (f : Gas) : extendSlice t f t = f t := by
  funext x v
  simp [extendSlice]

private theorem extendSlice_smooth {f : Gas}
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2)) (r : ℝ) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => extendSlice t f r z.1 z.2) :=
  hf.comp (f := fun z : Vel × Vel => (z.1 - r • z.2 + t • z.2, z.2)) (by fun_prop)

private theorem extendSlice_line {f : Gas}
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2)) (I : List TransportField)
    (y v : Vel) : (fun r => word I (extendSlice t f) r (y + r • v) v) =
      fun _ => word I f t (y + t • v) v := by
  have hfree (r : ℝ) (a b : Vel) :
      extendSlice t f r (a + r • b) b = extendSlice t f 0 a b := by simp [extendSlice]
  have h := word_free_transport (extendSlice_smooth hf) hfree I
  funext r
  rw [h r y v, ← h t y v, word_congr (extendSlice_self t f) I]

variable {A : ℕ → Gas}

private theorem extendSlice_uniform (ht : t ∈ Icc s T)
    (hs : ∀ n, SmoothSlab p s T (A n))
    (hb : ∀ I, SequenceBound p s T (fun n => word I (A n))) :
    UniformWords p 0 (fun _ => 1) (fun n => extendSlice t (A n)) := by
  have hsm (n : ℕ) := (hs n).smooth t ht
  constructor
  · exact fun n r _ => extendSlice_smooth (hsm n) r
  · intro I n y v
    rw [extendSlice_line (hsm n) I y v]
    exact continuousOn_const
  · intro I
    obtain ⟨B, hB, h⟩ := hb I
    refine ⟨B, hB, fun n r _ x v => ?_⟩
    have hline := congrFun (extendSlice_line (hsm n) I (x - r • v) v) r
    have hval := h n t ht (x - r • v + t • v) v
    simp only [sub_add_cancel] at hline
    rw [W_at_start] at hval
    simpa only [hline, one_mul] using hval
  · intro I
    refine ⟨0, le_rfl, fun n r _ _ y v => ?_⟩
    unfold alongDerivative
    rw [extendSlice_line (hsm n) I y v]
    simp

/-- Pointwise limits of smooth weighted profiles retain smooth slices and
the same uniform bounds for each word, without a priori uniform transport estimates. -/
theorem smooth_slices_of_approximation (hp : 0 ≤ p) (hT : Subslab s T)
    (hs : ∀ n, SmoothSlab p s T (A n))
    (hb : ∀ I, SequenceBound p s T (fun n => word I (A n)))
    (hc : ∀ t ∈ Icc s T, ∀ x v, Tendsto (fun n => A n t x v) atTop (𝓝 (g t x v))) :
    (∀ t ∈ Icc s T, ContDiff ℝ ∞ (fun z : Vel × Vel => g t z.1 z.2)) ∧
    ∀ I, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s T, SliceBound p t B (word I g) := by
  have aux (t : ℝ) (ht : t ∈ Icc s T) :
      ContDiff ℝ ∞ (fun z : Vel × Vel => g t z.1 z.2) ∧
      ∃ φ : ℕ → ℕ, ∀ I x v, Tendsto (fun n => word I (A (φ n)) t x v) atTop
        (𝓝 (word I g t x v)) := by
    have hu := extendSlice_uniform ht hs hb
    have hF := hu.phaseBounds hp zero_le_one
    have htr := hu.transportBounds hp zero_le_one le_rfl zero_lt_one
    obtain ⟨φ, f, hφ, hf, hconv⟩ := hF.subsequence htr.increments
    have he : f t = g t := by
      funext x v
      have hz := hconv.pointwise t (hT.subset ht) x v
      simp only [Function.comp_apply, extendSlice_self] at hz
      exact tendsto_nhds_unique hz ((hc t ht x v).comp hφ.tendsto_atTop)
    refine ⟨?_, φ, ?_⟩
    · have hsm := hf.phase 0 le_rfl t (hT.subset ht)
      simpa only [slabD_zero, he] using hsm
    · intro I x v
      have hw := hconv.word_at (hF.comp φ).smooth hf (hT.subset ht) I x v
      simpa only [Function.comp_apply, word_congr (extendSlice_self t _) I,
        word_congr he I] using hw
  refine ⟨fun t ht => (aux t ht).1, fun I => ?_⟩
  obtain ⟨B, hB, h⟩ := hb I
  refine ⟨B, hB, fun t ht x v => ?_⟩
  obtain ⟨φ, hφ⟩ := (aux t ht).2
  exact le_of_tendsto (hφ I x v).abs (.of_forall fun n => h (φ n) t ht x v)

end Boltzmann
