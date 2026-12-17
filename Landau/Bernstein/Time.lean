module

public import Landau.Bernstein.Barrier
public import Landau.Bernstein.Energy
public import Landau.Construction.Delay
public import Landau.Linear.Mixed
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

/-!
# Time derivatives of the normalised words

In §3.2, (3.4) (`eq:comm`), the moving directions and the weight both
contribute to the time derivative. Factoring the quotient as (s/λ)ʲ times
a fixed-direction derivative gives the damping j/(sλ) directly.
`component_hasDerivWithinAt` and `energy_hasDerivWithinAt` include the
one-sided derivatives at both endpoints. `compactEnergy_approximation`
checks the support, initial condition and continuity for comparison.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Landau.Bernstein

variable {T ε s t : ℝ} {n : ℕ} {g H V : ℝ → Phase → ℝ}

/-- Time derivative of the ratio s/λ. -/
theorem ratio_hasDerivAt (ht : t < 1) (q : Phase) :
    HasDerivAt (fun t => (1 - t) / lam (1 - t) q.1 q.2)
      (-1 / lam (1 - t) q.1 q.2 ^ 2) t := by
  have hs := (hasDerivAt_id' t).const_sub 1
  have hpos := zero_lt_one.trans_le (one_le_lam (sub_nonneg.mpr ht.le) q.1 q.2)
  have h := hs.div ((hs.mul_const (zeta q.1 q.2)).const_add 1) hpos.ne'
  convert h using 1
  · rfl
  · unfold lam
    ring

/-- Differentiating the jth power gives exactly the damping in `eq:comm`. -/
theorem ratio_pow_hasDerivAt (ht : t < 1) (q : Phase) (j : ℕ) :
    HasDerivAt (fun t => ((1 - t) / lam (1 - t) q.1 q.2) ^ j)
      (-damping j (1 - t) q * ((1 - t) / lam (1 - t) q.1 q.2) ^ j) t := by
  have hs := sub_pos.mpr ht
  have hpos := zero_lt_one.trans_le (one_le_lam hs.le q.1 q.2)
  convert (ratio_hasDerivAt ht q).pow j using 1
  unfold damping
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp

/-- Factor the time-dependent scale out of a normalised word. -/
theorem component_eq_ratio (I : Word n) (s : ℝ) (H : Phase → ℝ) (q : Phase) :
    component I s H q =
      (s / lam s q.1 q.2) ^ wCount I * mixed I 1 H q / P q.1 q.2 := by
  rw [component, mixed_eq_pow I s, pWeight, weight, div_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The derivative along a spatial word held fixed in time. -/
theorem mixed_hasDerivWithinAt (hH : Linear.SpatiallySmooth 0 T H)
    (hV : Linear.SpatiallySmooth 0 T V)
    (he : ∀ t ∈ Icc (0 : ℝ) T, ∀ q,
      HasDerivWithinAt (fun r => H r q) (V t q) (Icc 0 T) t)
    (I : Word n) (s : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
    HasDerivWithinAt (fun r => mixed I s (H r) q) (mixed I s (V t) q) (Icc 0 T) t :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase) ℝ (dir s ∘ I)).hasFDerivAt
    |>.comp_hasDerivWithinAt t (hH.hasDerivWithinAt_iteratedFDeriv hV he n t ht q)

/-- Time derivative of the normalised word, with the moving directions included. -/
theorem component_hasDerivWithinAt (hT : T < 1) (hH : Linear.SpatiallySmooth 0 T H)
    (hV : Linear.SpatiallySmooth 0 T V)
    (he : ∀ t ∈ Icc (0 : ℝ) T, ∀ q,
      HasDerivWithinAt (fun r => H r q) (V t q) (Icc 0 T) t)
    (I : Word n) (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
    HasDerivWithinAt (fun r => component I (1 - r) (H r) q)
      (componentDt I (1 - t) (H t) (V t) q) (Icc 0 T) t := by
  have hm := mixed_hasDerivWithinAt hH hV he I 1 ht q
  have hp := (ratio_pow_hasDerivAt (ht.2.trans_lt hT) q (wCount I)).hasDerivWithinAt
    (s := Icc (0 : ℝ) T)
  have h := (hp.mul hm).div_const (P q.1 q.2)
  have heq : componentDt I (1 - t) (H t) (V t) q =
      component I (1 - t) (V t) q - damping (wCount I) (1 - t) q * component I (1 - t) (H t) q :=
    rfl
  simp_rw [heq, component_eq_ratio]
  convert h using 1
  ring

/-- The actual derivative of Sₖ is the expression `energyDt`. -/
theorem energy_hasDerivWithinAt (k : ℕ) (hT : T < 1) (hH : Linear.SpatiallySmooth 0 T H)
    (hV : Linear.SpatiallySmooth 0 T V)
    (he : ∀ t ∈ Icc (0 : ℝ) T, ∀ q,
      HasDerivWithinAt (fun r => H r q) (V t q) (Icc 0 T) t)
    (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
    HasDerivWithinAt (fun r => energy k (1 - r) (H r) q)
      (energyDt k (1 - t) (H t) (V t) q) (Icc 0 T) t := by
  unfold energy energyDt
  refine HasDerivWithinAt.fun_sum (A := fun i : Index k =>
    fun r => component i.2 (1 - r) (H r) q ^ 2) ?_
  intro i _
  simpa using! (component_hasDerivWithinAt hT hH hV he i.2 ht q).pow 2

/-- Vanishing of the perturbation near a point forces every summand to vanish there. -/
theorem energy_zero_of_eventuallyEq_zero (k : ℕ) (s : ℝ) {h : Phase → ℝ} {q : Phase}
    (hh : h =ᶠ[𝓝 q] 0) : energy k s h q = 0 := by
  have hn := notMem_tsupport_iff_eventuallyEq.mpr hh
  refine Finset.sum_eq_zero fun i _ => ?_
  have hzero : iteratedFDeriv ℝ i.1.val h q = 0 := by
    by_contra hb
    exact hn (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := h) i.1.val hb)
  simp [component, mixed, hzero]

/-- The fixed word is jointly continuous in time and space on the slab. -/
theorem mixed_continuousOn (hH : Linear.SpatiallySmooth 0 T H) (I : Word n) (s : ℝ) :
    ContinuousOn (fun z : ℝ × Phase => mixed I s (H z.1) z.2) (Icc 0 T ×ˢ univ) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase) ℝ (dir s ∘ I)).continuous
    |>.comp_continuousOn (hH.joint n)

/-- The energy is jointly continuous up to each endpoint of the cutoff time interval. -/
theorem energy_continuousOn (k : ℕ) (hT : T < 1) (hH : Linear.SpatiallySmooth 0 T H) :
    ContinuousOn (fun z : ℝ × Phase => energy k (1 - z.1) (H z.1) z.2) (Icc 0 T ×ˢ univ) := by
  have hP : Continuous (fun z : ℝ × Phase => P z.2.1 z.2.2) :=
    continuous_P.comp continuous_snd
  have hzeta : Continuous (fun z : ℝ × Phase => zeta z.2.1 z.2.2) :=
    zeta_contDiff.continuous.comp continuous_snd
  have hs : Continuous (fun z : ℝ × Phase => 1 - z.1) := continuous_const.sub continuous_fst
  have hratio : ContinuousOn (fun z : ℝ × Phase => (1 - z.1) / lam (1 - z.1) z.2.1 z.2.2)
      (Icc 0 T ×ˢ univ) := by
    refine hs.continuousOn.div (continuous_const.add (hs.mul hzeta)).continuousOn ?_
    intro z hz
    exact (zero_lt_one.trans_le (one_le_lam (sub_nonneg.mpr (hz.1.2.trans hT.le)) _ _)).ne'
  unfold energy
  refine continuousOn_finsetSum _ fun i _ => ?_
  simp_rw [component_eq_ratio]
  exact ((((hratio.pow (wCount i.2)).mul (mixed_continuousOn hH i.2 1)).div
    hP.continuousOn (fun _ _ => (P_pos _ _).ne')).pow 2)

/-- The perturbation on the delayed slab. -/
def perturbation (g : ℝ → Phase → ℝ) (t : ℝ) : Phase → ℝ := g t - initial

/-- The order k energy along an approximation. -/
def curve (k : ℕ) (g : ℝ → Phase → ℝ) (t : ℝ) (q : Phase) : ℝ :=
  energy k (1 - t) (perturbation g t) q

/-- Subtraction of the initial value preserves all the required joint regularity. -/
theorem perturbation_smooth (hg : Linear.SpatiallySmooth 0 T g) :
    Linear.SpatiallySmooth 0 T (perturbation g) := by
  have he : perturbation g = fun t q => g t q + (-initial) q := by
    funext t q
    simp [perturbation, sub_eq_add_neg]
  rw [he]
  exact hg.add (Linear.SpatiallySmooth.of_contDiff initial_smooth.neg)

/-- The cutoff produces the joint continuity and the common compact support needed
for first contact, including for derivatives of the perturbation. -/
theorem compactEnergy_approximation (k : ℕ) (hg : Approximation ε n T g) :
    CompactEnergy T (curve k g) := by
  refine ⟨energy_continuousOn k hg.time.2 (perturbation_smooth hg.smooth), ?_, ?_⟩
  · intro q
    apply energy_zero_of_eventuallyEq_zero
    simp [perturbation, hg.initial_eq]
  · refine ⟨Metric.closedBall (0 : Phase) (2 * n), isCompact_closedBall _ _, ?_⟩
    intro t ht q hq
    apply energy_zero_of_eventuallyEq_zero
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hq] with p hp
    exact sub_eq_zero.mpr (hg.outside t ht p hp.le)

/-- The time derivative along the actual delayed solution. -/
theorem curve_hasDerivWithinAt (k : ℕ) (hg : Approximation ε n T g)
    (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
    HasDerivWithinAt (fun r => curve k g r q)
      (energyDt k (1 - t) (perturbation g t) (delayedRhs ε n g t) q) (Icc 0 T) t := by
  refine energy_hasDerivWithinAt k hg.time.2 (perturbation_smooth hg.smooth)
    hg.rhs_smooth ?_ ht q
  intro u hu p
  exact (hg.equation u hu p).sub_const (initial p)

end Landau.Bernstein
