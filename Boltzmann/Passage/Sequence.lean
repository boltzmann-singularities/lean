module

public import Boltzmann.Passage.Line
public import Boltzmann.Construction.Fixed
public import Boltzmann.Limit.Propagation
public import Boltzmann.Limit.Words

/-!
# Sequences of regularised solutions

These are the hypotheses used in the first paragraph of §5, derived
from the uniform word estimates and the fixed-regularisation equation.
In particular, the common integrable bound along each characteristic
is a consequence of the transport estimate for the empty word.

Section 5 (`sec:limit`). See `Passage.regular_source` and `Passage.line_majorant`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Passage
open MeasureTheory Filter Topology Set

variable {p γ s η ε : ℝ} {N : Bool} {D f : Gas} {F : ℕ → Gas}
  {g : Vel → Vel → ℝ} {n : ℕ → ℕ}

/-- The sequence of collision sources in physical coordinates. -/
def sources (γ : ℝ) {s : ℝ} {N : Bool} (L : AngularLaw s N)
    (n : ℕ → ℕ) (F : ℕ → Gas) : ℕ → Gas :=
  fun i => regularQ γ (L.μn (n i)) (n i) 0 (F i) (F i)

/-- The uniform phase estimates hold for both the approximants and their limit. -/
theorem common_slices (hp : 0 ≤ p) (hε : 0 ≤ ε) (hu : UniformWords p η (fun _ => ε) F D)
    (hc : PhaseConverges F f) (hr : PhaseRegular 0 f) :
    ∃ A M : ℝ, 0 ≤ A ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 2, Slice p A M t (F i)) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, Slice p A M t f) := by
  obtain ⟨B,hB,hb⟩ := hu.words []
  have hx := hu.phaseBounds_general hp hε
  choose C hC using hx.bound
  have h (i : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      Slice p (B * ε) (Angular.phaseConstant C) t (F i) := by
    refine ⟨fun x v => ?_, (hx.smooth i t ht).of_le (by simp), fun j hj z => ?_⟩
    · simpa only [word_nil, mul_assoc] using hb i t ht x v
    · exact (hC j i t ht z.1 z.2).trans (Angular.le_phaseConstant C hj)
  refine ⟨B * ε, Angular.phaseConstant C, mul_nonneg hB hε, h, fun t ht => ?_⟩
  have hs := hr.phase 0 le_rfl t ht
  rw [slabD_zero] at hs
  refine ⟨fun x v => ?_, hs.of_le (by simp), fun j hj z => ?_⟩
  · exact le_of_tendsto (hc.pointwise t ht x v).abs
      (Eventually.of_forall fun i => (h i t ht).weight x v)
  exact (le_of_tendsto (hc.phase_at j ht z.1 z.2).norm
    (Eventually.of_forall fun i => hC j i t ht z.1 z.2)).trans (Angular.le_phaseConstant C hj)

/-- The regularised collision operators are continuous and generate the
characteristic identities. -/
theorem regular_source (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hn : ∀ i, 0 < n i)
    (hr : ∀ i, Regularized p (radialApprox γ (n i)) (L.μn (n i)) g 2 (F i)) (i : ℕ) :
    ContinuousOn (fun z : ℝ × Vel × Vel => sources γ L n F i z.1 z.2.1 z.2.2) openSlab ∧
    CharacteristicIdentity (F i) (sources γ L n F i) := by
  have hk := regularQ_smooth hp.p_gt hp.γ_gt hp.γ_le
    (show 0 < (n i : ℝ) by exact_mod_cast hn i) (L.ae_mem_n (n i))
  have hs := (hr i).weightedSlab
  refine ⟨((hk.weighted ⟨le_rfl, by norm_num, le_rfl⟩ hs hs 0).continuous.mono
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)), ?_⟩
  intro y v t ht
  have he := (hr i).phaseStep_eq (by norm_num) hk (fun _ _ _ _ => rfl) le_rfl ht.1 ht.2
  have he' := congrFun (congrFun he (y + t • v)) v
  simpa only [sources, phaseStep, movingFrame, add_sub_cancel_right, zero_smul, add_zero] using he'

private theorem weight_open_interval (hD : TransportWeight D) :
    ∃ B : ℝ, ∀ y v : Vel, IntegrableOn (fun t => D t (y + t • v) v) (Ioo (0 : ℝ) 2) ∧
      (∫ t in Ioo (0 : ℝ) 2, D t (y + t • v) v) ≤ B := by
  obtain ⟨B, _, hB⟩ := hD.line
  refine ⟨B, fun y v => ⟨IntegrableOn.mono_set (hB y v).integrable Ioo_subset_Icc_self, ?_⟩⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioc]
  exact (hB y v).le

/-- Along any characteristic the singular time has measure zero. The
majorant may blow up there but its integral is controlled uniformly. -/
theorem line_majorant (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hn : ∀ i, 0 < n i) (hD : TransportWeight D)
    (hr : ∀ i, Regularized p (radialApprox γ (n i)) (L.μn (n i)) g 2 (F i))
    (hu : UniformWords p η (fun _ => ε) F D) :
    ∃ B : ℝ, LineMajorant p B (sources γ L n F) := by
  obtain ⟨B,hB⟩ := weight_open_interval hD
  obtain ⟨C,hC,h⟩ := hu.transport []
  refine ⟨C * ε ^ 2 * B, lineMajorant_of_uniform (mul_nonneg hC (sq_nonneg _))
    (fun i => (regular_source hp L hn hr i).1) hB ?_⟩
  intro i t ht ht' x v
  let y := x - t • v
  have he : y + t • v = x := sub_add_cancel _ _
  have hb := (h i t ht ht' y v).2
  have hd := ((hr i).transport t (Ioo_subset_Icc_self ht) y v).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [word_nil, alongDerivative, hd.deriv, he] at hb
  exact hb

end Boltzmann.Passage
