module

public import BoltzmannBlowup.Fluid.LerayFlight.Propagation

/-!
# Energy on disjoint translated shells

The full-space energy bound controls the sum of the observations over
an arbitrarily large finite set of disjoint shells. Their equivalence
in the small Knudsen limit therefore forces each observation to
vanish in the acoustic argument of Remark 4 (`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {e : ℕ → ℝ} {p : ℕ → Scalar} {u : ℕ → Field} {a b k U : ℝ} {g : ℝ → ℝ}

/-- Shifting by successive outer radii produces disjoint shells
because the original inner radius is strictly positive. -/
theorem disjoint_bands (ha : 0 < a) (hab : a ≤ b) (y : Vel) :
    Pairwise (Function.onFun Disjoint (fun j : ℕ => band y (a+j*b) (b+j*b))) := by
  have hb := ha.trans_le hab
  have hlt {i j : ℕ} (h : i < j) : b + i*b < a + j*b := by
    have hn : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith only [ha,mul_le_mul_of_nonneg_right hn hb.le]
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h | h
  · exact not_lt_of_ge (hy.1.trans hx.2) (hlt h)
  exact not_lt_of_ge (hx.1.trans hy.2) (hlt h)

/-- The bound is uniform in both the sequence index and the number of
outward translates of the test profile. -/
theorem Acoustic.sum_observations (h : Acoustic e p u) (hU : 0 < U)
    (hg : Annular a b g) (k : ℝ) (y : Vel) :
    ∃ K : ℝ, ∀ N n,
      (∑ j ∈ Finset.range N,
        observation U k y (p n) (u n) (outward (j*b) g)) ≤ K := by
  obtain ⟨C,hC,hc⟩ := h.energy
  obtain ⟨M,hm⟩ := hg.size
  let B := 4 * (waveCost a (b-a) k * M^2)
  have hB : 0 ≤ B := by
    have hl := waveCost_pos (sub_nonneg.mpr hg.order) a k
    unfold B
    positivity
  have hb := hg.pos.trans_le hg.order
  let S (j : ℕ) := band y (a+j*b) (b+j*b)
  have hs (j : ℕ) : Annular (a+j*b) (b+j*b) (outward (j*b) g) :=
    hg.slide (by positivity)
  refine ⟨U * (B * (4*C)),fun N n => ?_⟩
  have hi (j : ℕ) (_ : j ∈ Finset.range N) :
      Integrable (fun t => observe k y (p n) (u n) (outward (j*b) g) t ^ 2)
        (volume.restrict (Icc 0 U)) := h.observe_sq hU.le (hs j) k y n
  have hj : IntegrableOn (fun _ : ℝ => B * (4*C)) (Icc 0 U) := integrable_const _
  unfold observation
  rw [← integral_finsetSum _ hi]
  refine (setIntegral_mono_on (integrable_finsetSum _ hi) hj measurableSet_Icc ?_).trans_eq ?_
  · intro t ht
    obtain ⟨hp,hu⟩ := hc n t ht.1
    have hh := localEnergy_sum hp hu (S := S) (fun _ => band_measurable _ _ _)
      (disjoint_bands hg.pos hg.order y) N
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hB)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact observe_local hp hu (hs j) (hg.outward_size hm _) hg.pos
      (le_add_of_nonneg_right (by positivity)) (by linarith only) k y
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hU.le,sub_zero,smul_eq_mul]

/-- A nonnegative quantity with arbitrarily many asymptotically equal
copies of bounded total size tends to zero. -/
theorem vanishing_copies {X : ℕ → ℝ} {Y : ℕ → ℕ → ℝ} {K : ℝ}
    (hx : ∀ n, 0 ≤ X n)
    (he : ∀ j, Tendsto (fun n => Y j n - X n) atTop (𝓝 0))
    (hs : ∀ N n, (∑ j ∈ Finset.range N, Y j n) ≤ K) :
    Tendsto X atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt ((K+1)/η)
  have hl := (div_lt_iff₀ hη).mp hN
  have ht : Tendsto (fun n => ∑ j ∈ Finset.range N, (Y j n - X n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum
      (f := fun j n => Y j n - X n) (a := fun _ => 0) (Finset.range N) (fun j _ => he j)
  filter_upwards [ht.eventually_const_lt (neg_lt_zero.mpr zero_lt_one)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hx n)]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hn
  by_contra! hbad
  linarith only [hn,hs N n,hl,mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg N)]

/-- A wave observation against either signed sound speed vanishes in L²
on any fixed bounded time interval. -/
theorem Acoustic.wave_zero (h : Acoustic e p u) (hU : 0 < U) (hg : Annular a b g)
    (hk : k^2 = 5/3) (y : Vel) :
    Tendsto (fun n => observation U k y (p n) (u n) g) atTop (𝓝 0) := by
  obtain ⟨K,hk'⟩ := h.sum_observations hU hg k y
  have hb := hg.pos.trans_le hg.order
  exact vanishing_copies (Y := fun j n => observation U k y (p n) (u n) (outward (j*b) g))
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun j => h.propagation hU hg hk y (by positivity)) hk'


end BoltzmannBlowup.Fluid.LerayFlight
