module

public import Landau.Bernstein.Higher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The running energy inequality in §3.3

The history through time t bounds the commuted equation at every phase
point. A first-contact comparison with the primitive of this bound gives
the integral inequality for Uₖ. The integrating factor then controls all
higher orders with the same amplitude threshold as at order two.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
namespace Landau.Bernstein

section Running

variable {E : Type*} {T t r c : ℝ} {S : ℝ → E → ℝ}

/-- One plus the supremum of the energy over all earlier times and phase points. -/
def running (S : ℝ → E → ℝ) (t : ℝ) : ℝ :=
  1 + sSup ((fun p : ℝ × E => S p.1 p.2) '' (Icc 0 t ×ˢ univ))

namespace CompactEnergy

variable [TopologicalSpace E] (hS : CompactEnergy T S)
include hS

/-- Every past value of S is bounded by the supremum in the definition of U. -/
theorem le_running (ht : t ∈ Icc (0 : ℝ) T) (hr : r ∈ Icc (0 : ℝ) t) (x : E) :
    1 + S r x ≤ running S t := by
  obtain ⟨K, hK, hsup⟩ := hS.support
  have hc := hS.continuous.mono (show Icc 0 T ×ˢ K ⊆ Icc 0 T ×ˢ univ from
    fun _ hp => ⟨hp.1, mem_univ _⟩)
  refine add_le_add le_rfl (le_csSup ?_ ⟨(r, x), ⟨hr, mem_univ _⟩, rfl⟩)
  refine (((isCompact_Icc.prod hK).bddAbove_image hc).insert 0).mono ?_
  rintro _ ⟨⟨u, y⟩, ⟨hu, _⟩, rfl⟩
  have hu' := Icc_subset_Icc_right ht.2 hu
  by_cases hy : y ∈ K
  · exact Or.inr ⟨(u, y), ⟨hu', hy⟩, rfl⟩
  · exact Or.inl (hsup u hu' y hy)

variable [Nonempty E]

/-- The vanishing initial energy ensures U ≥ 1. -/
theorem one_le_running (ht : t ∈ Icc (0 : ℝ) T) : 1 ≤ running S t := by
  obtain ⟨x⟩ := ‹Nonempty E›
  simpa only [hS.initial, add_zero] using hS.le_running ht (left_mem_Icc.mpr ht.1) x

/-- The supremum is continuous, including at both time faces. Clamp the time
coordinate of a fixed compact slab to [0,t] and include one initial point
to represent the zero values outside the support. -/
theorem continuousOn_running : ContinuousOn (running S) (Icc 0 T) := by
  obtain ⟨x⟩ := ‹Nonempty E›
  obtain ⟨K, hK, hsup⟩ := hS.support
  let D := Icc (0 : ℝ) T ×ˢ insert x K
  let F (u : Icc (0 : ℝ) T) (p : ℝ × E) := S (min (u : ℝ) (max 0 p.1)) p.2
  have hD : IsCompact D := isCompact_Icc.prod (hK.insert x)
  have htime (u : Icc (0 : ℝ) T) (r : ℝ) : min (u : ℝ) (max 0 r) ∈ Icc 0 (u : ℝ) :=
    ⟨le_min u.property.1 (le_max_left _ _), min_le_left _ _⟩
  have hF : Continuous ↿F := by
    let f (z : Icc (0 : ℝ) T × (ℝ × E)) := (min (z.1 : ℝ) (max 0 z.2.1), z.2.2)
    exact hS.continuous.comp_continuous (show Continuous f by unfold f; fun_prop)
      (fun z => ⟨Icc_subset_Icc_right z.1.property.2 (htime z.1 _), mem_univ _⟩)
  have heq (u : Icc (0 : ℝ) T) :
      (fun p : ℝ × E => S p.1 p.2) '' (Icc 0 (u : ℝ) ×ˢ univ) = F u '' D := by
    apply Subset.antisymm
    · rintro _ ⟨⟨r, y⟩, ⟨hr, _⟩, rfl⟩
      change r ∈ Icc 0 (u : ℝ) at hr
      have hrT := Icc_subset_Icc_right u.property.2 hr
      by_cases hy : y ∈ K
      · refine ⟨(r, y), ⟨hrT, Or.inr hy⟩, ?_⟩
        simp only [F, max_eq_right hr.1, min_eq_right hr.2]
      · refine ⟨(0, x), ⟨left_mem_Icc.mpr (hrT.1.trans hrT.2), Or.inl rfl⟩, ?_⟩
        simp only [F, max_self, min_eq_right u.property.1, hS.initial, hsup r hrT y hy]
    · rintro _ ⟨⟨r, y⟩, _, rfl⟩
      exact ⟨(_, y), ⟨htime u r, mem_univ _⟩, rfl⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((continuous_const (y := (1 : ℝ))).add (hD.continuous_sSup hF)).congr ?_
  intro u
  change 1 + sSup (F u '' D) = running S u
  rw [running, heq]

/-- Differentiate the comparison integral up to both endpoints. -/
theorem running_integral_deriv (hT : T < 1) (c : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun u => c * ∫ r in (0 : ℝ)..u, Lambda (1 - r) * running S r)
      (c * Lambda (1 - t) * running S t) (Icc 0 T) t := by
  have hl : ContinuousOn (fun r => Lambda (1 - r)) (Icc 0 T) := by
    have hs (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : 0 < 1 - r :=
      sub_pos.mpr (hr.2.trans_lt hT)
    have hd : ContinuousOn (fun r => 1 - r) (Icc 0 T) :=
      continuousOn_const.sub continuousOn_id
    exact (continuousOn_const.div hd (fun r hr => (hs r hr).ne')).log
      (fun r hr => (div_pos (Real.exp_pos 1) (hs r hr)).ne')
  have hf := hl.mul hS.continuousOn_running
  have : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  rw [mul_assoc]
  apply HasDerivWithinAt.const_mul
  apply intervalIntegral.integral_hasDerivWithinAt_right _
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)
  exact (hf.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable

/-- At every spatial maximum suppose the time derivative is bounded by
c Λ U. Comparing S to a strict upper perturbation of the integral yields
the running-maximum inequality, without differentiating U. -/
theorem running_le_integral [T2Space E] (hT : T < 1) (hc : 0 ≤ c)
    (hp : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (∀ y, S t y ≤ S t x) →
      ∃ d, HasDerivWithinAt (fun u => S u x) d (Icc 0 T) t ∧
        d ≤ c * Lambda (1 - t) * running S t)
    (ht : t ∈ Icc (0 : ℝ) T) :
    running S t ≤ 1 + c * ∫ r in (0 : ℝ)..t, Lambda (1 - r) * running S r := by
  let F (u : ℝ) := c * ∫ r in (0 : ℝ)..u, Lambda (1 - r) * running S r
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt F (c * Lambda (1 - u) * running S u) (Icc 0 T) u :=
    hS.running_integral_deriv hT c hu
  have hcF : ContinuousOn F (Icc 0 T) := fun u hu => (hd u hu).continuousWithinAt
  have h0 : F 0 = 0 := by simp [F]
  have hm : MonotoneOn F (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcF
      (f' := fun u => c * Lambda (1 - u) * running S u)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset) ?_
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) T := interior_subset hu
    exact mul_nonneg (mul_nonneg hc (zero_le_one.trans
      (one_le_lambda_time ⟨hu'.1, hu'.2.trans_lt hT⟩))) (zero_le_one.trans (hS.one_le_running hu'))
  have hstrict (δ : ℝ) (hδ : 0 < δ) : ∀ u ∈ Icc (0 : ℝ) T, ∀ x, S u x < F u + δ * (1 + u) := by
    let B (u : ℝ) := F u + δ * (1 + u)
    let w (u : ℝ) (x : E) := S u x - B u
    have hB : ContinuousOn B (Icc 0 T) :=
      hcF.add (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
    have hw : ContinuousOn (fun p : ℝ × E => w p.1 p.2) (Icc 0 T ×ˢ univ) :=
      hS.continuous.sub (hB.comp continuousOn_fst (fun _ hz => hz.1))
    have hi (x : E) : w 0 x < 0 := by simp [w, B, hS.initial, h0, hδ]
    obtain ⟨K, hK, hsup⟩ := hS.support
    have ho (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) (x : E) (hx : x ∉ K) : w u x < 0 := by
      have hn : 0 ≤ F u := h0 ▸ hm (left_mem_Icc.mpr (hu.1.trans hu.2)) hu hu.1
      have hpos := hu.1
      rw [show w u x = S u x - B u from rfl, hsup u hu x hx, sub_neg]
      unfold B
      positivity
    by_contra! hf
    obtain ⟨u, hu, x, hx⟩ := hf
    obtain ⟨v, hv, y, hy, hpre⟩ := exists_first_contact hK hw hi ho
      ⟨u, hu, x, sub_nonneg.mpr hx⟩
    have hv' : v ∈ Icc (0 : ℝ) T := ⟨hv.1.le, hv.2⟩
    have hmax (z : E) : S v z ≤ S v y :=
      (sub_nonpos.mp (hpre v ⟨hv.1.le, le_rfl⟩ z)).trans_eq (sub_eq_zero.mp hy).symm
    obtain ⟨d, hdy, hle⟩ := hp v hv y hmax
    have hdB : HasDerivWithinAt B (c * Lambda (1 - v) * running S v + δ) (Icc 0 T) v := by
      refine (hd v hv').add ?_
      simpa only [mul_one] using
        (((hasDerivAt_id' v).const_add 1).const_mul δ).hasDerivWithinAt (s := Icc 0 T)
    have hn := derivative_nonneg_at_contact hv (u := fun r => w r y)
      (fun r hr => (hpre r hr y).trans_eq hy.symm) (hdy.sub hdB)
    linarith only [hle, hn, hδ]
  obtain ⟨x⟩ := ‹Nonempty E›
  refine add_le_add le_rfl (csSup_le ⟨_, ⟨(0, x), ⟨left_mem_Icc.mpr ht.1, mem_univ _⟩, rfl⟩⟩ ?_)
  rintro _ ⟨⟨u, y⟩, ⟨hu, _⟩, rfl⟩
  have hu' := Icc_subset_Icc_right ht.2 hu
  have hlim : Tendsto (fun δ => F u + δ * (1 + u)) (𝓝[>] (0 : ℝ)) (𝓝 (F u)) := by
    have hcont : Continuous (fun δ => F u + δ * (1 + u)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine le_trans (ge_of_tendsto hlim ?_) (hm hu' ht hu.2)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (hstrict δ hδ u hu' y).le

/-- Grönwall with the exact logarithmic primitive. The integral majorant
multiplied by exp(-c J) decreases, and J is at most two on every slab. -/
theorem running_le_exp (hT : T < 1) (hc : 0 ≤ c)
    (hi : ∀ u ∈ Icc (0 : ℝ) T,
      running S u ≤ 1 + c * ∫ r in (0 : ℝ)..u, Lambda (1 - r) * running S r)
    (ht : t ∈ Icc (0 : ℝ) T) : running S t ≤ Real.exp (2 * c) := by
  let F (u : ℝ) := 1 + c * ∫ r in (0 : ℝ)..u, Lambda (1 - r) * running S r
  let w (u : ℝ) := F u * Real.exp (-(c * logTime u))
  let d (u : ℝ) := c * Lambda (1 - u) * (running S u - F u) * Real.exp (-(c * logTime u))
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : HasDerivWithinAt w (d u) (Icc 0 T) u := by
    have hF : HasDerivWithinAt F (c * Lambda (1 - u) * running S u) (Icc 0 T) u :=
      (hS.running_integral_deriv hT c hu).const_add 1
    have he := ((hasDerivAt_logTime (hu.2.trans_lt hT)).const_mul c).neg.exp
    convert hF.mul he.hasDerivWithinAt using 1
    unfold d
    rw [Pi.neg_apply]
    ring
  have hm : AntitoneOn w (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := d) (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset) ?_
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) T := interior_subset hu
    have hl := one_le_lambda_time (t := u) ⟨hu'.1, hu'.2.trans_lt hT⟩
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hc (zero_le_one.trans hl)) (sub_nonpos.mpr (hi u hu'))) (Real.exp_pos _).le
  have h := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have hw : w 0 = 1 := by simp [w, F]
  rw [hw, show w t = F t * Real.exp (-(c * logTime t)) from rfl,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at h
  refine (hi t ht).trans (h.trans (Real.exp_le_exp.mpr ?_))
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (logTime_le_two ⟨ht.1, ht.2.trans_lt hT⟩) hc

end CompactEnergy
end Running

private theorem absorb_envelope {ε a L G : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hG : 0 ≤ G) (N D : ℝ) :
    N * (2 * a * (ε * D * envelope L a G)) - 2 * ε * G ≤
      (1 + 2 * (N * D) + (N * D) ^ 2) * ε * L * (a ^ 2 + a) := by
  have h := two_mul_le_add_sq (N * D * a * Real.sqrt L) (Real.sqrt G)
  rw [mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hG] at h
  have hr : 0 ≤ ε * (G + L * (a ^ 2 + a + (N * D) ^ 2 * a)) := by positivity
  unfold envelope
  linarith only [hr, mul_le_mul_of_nonneg_left h hε]

/-- Pointwise parabolic energy inequality before taking the spatial maximum.
Keeping the diffusion on the left gives the same constant as at contact. -/
theorem Slice.pointwise {k : ℕ} {s C a ε : ℝ} {f h χ : Phase → ℝ} {A : Phase → Mat}
    (H : Slice k s C a f h χ A) (hε : 0 ≤ ε) (q : Phase)
    (hq : energy k s (f - initial) q ≤ a ^ 2) :
    energyDt k s (f - initial) (forcing ε s f h χ A) q -
      ε * diffuse s (A q) (energy k s (f - initial)) q ≤
      peakCost k C * ε * Lambda s * (a ^ 2 + a) := by
  let b := ε * residualCost k C * localEnvelope k s a A f q
  have ha := H.height
  have hterm (i : Index k) :
      2 * component i.2 s (f - initial) q *
          residual i.2 ε s (A q) (f - initial) (forcing ε s f h χ A) q -
        2 * damping (wCount i.2) s q * component i.2 s (f - initial) q ^ 2 ≤ 2 * a * b := by
    have hd := damping_nonneg (wCount i.2) H.time.1.le q
    refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_component_le (index_le i) i.2 ha hq)
      (by norm_num)) (H.residual_le hε (index_le i) i.2 q hq) (abs_nonneg _) (by positivity)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [energy_identity k H.time.1.le (H.psd q) H.perturb_smooth]
  exact (sub_le_sub_right hsum _).trans (absorb_envelope hε ha H.log_pos.le
    (dissipation_nonneg (H.psd q) k s (f - initial) q) _ _)

/-- The operator ∂ₜ − ε A:Y² applied to Sₖ for the delayed approximation.
The first term is the derivative proved in `curve_hasDerivWithinAt`. -/
def parabolicEnergy (k : ℕ) (ε : ℝ) (n : ℕ) (g : ℝ → Phase → ℝ) (t : ℝ) (q : Phase) : ℝ :=
  energyDt k (1 - t) (perturbation g t) (delayedRhs ε n g t) q -
    ε * diffuse (1 - t) (cutMatrix (cutoff n) (1 - t) (g (delay n t)) q) (curve k g t) q

/-- On the order-two bootstrap region of §3.2 the local height can be
chosen separately at each point since the coefficient bounds do not grow
with it. This gives the pointwise estimate before the scalar comparison. -/
theorem pointwise_two :
    ∃ L : ℝ, 0 < L ∧ ∀ {ε : ℝ} {n : ℕ} {T t : ℝ} {g : ℝ → Phase → ℝ},
      Approximation ε n T g → t ∈ Icc (0 : ℝ) T →
      (∀ r ∈ Icc (0 : ℝ) t, ∀ p, curve 2 g r p ≤ 1 / 4) →
      ∀ q, parabolicEnergy 2 ε n g t q ≤
        L * ε * Lambda (1 - t) * (curve 2 g t q + Real.sqrt (curve 2 g t q)) := by
  obtain ⟨B, hB, hP⟩ := normBound_P 2
  obtain ⟨C, hC, hs⟩ := exists_slice_approximation (by decide : 1 ≤ 2) (le_add_of_nonneg_left hB)
  refine ⟨peakCost 2 C, peakCost_pos 2 (zero_le_one.trans hC), ?_⟩
  intro ε n T t g hg ht hboot q
  let a := Real.sqrt (curve 2 g t q)
  have ha : a ^ 2 = curve 2 g t q :=
    Real.sq_sqrt (by unfold curve energy; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hh : History 2 t (B + 1) a g := by
    intro r hr
    have hrT := Icc_subset_Icc_right ht.2 hr
    have hr0 := sub_nonneg.mpr (hrT.2.trans hg.time.2.le)
    have hq (p : Phase) : curve 2 g r p ≤ (1 / 2 : ℝ) ^ 2 :=
      (hboot r hr p).trans_eq (by norm_num)
    refine ⟨fun p => lower_of_energy hr0 (by norm_num) le_rfl (hq p), ?_⟩
    intro j hj
    rw [growth_low hj, mul_one]
    exact normBound_mono hr0 hj (add_le_add le_rfl (by norm_num))
      (norm_of_curve hg hrT hP (by norm_num) hq)
  have h := (hs hg ht (Real.sqrt_nonneg _) hh).pointwise hg.pos.le q ha.ge
  rw [ha] at h
  exact h

/-- The two inequalities of §3.3 and the resulting uniform Grönwall bound. -/
structure RunningEstimate (k : ℕ) (L ε : ℝ) (n : ℕ) (T : ℝ) (g : ℝ → Phase → ℝ) : Prop where
  /-- Pointwise upper bound on the parabolic operator throughout the slab. -/
  pointwise : ∀ t ∈ Icc (0 : ℝ) T, ∀ q, parabolicEnergy k ε n g t q ≤
    L * ε * Lambda (1 - t) * running (curve k g) t
  /-- The running energy, with the coefficient and amplitude outside the integral. -/
  integral : ∀ t ∈ Icc (0 : ℝ) T, running (curve k g) t ≤
    1 + L * ε * ∫ r in (0 : ℝ)..t, Lambda (1 - r) * running (curve k g) r
  /-- Uniform bound through time T. -/
  exponential : ∀ t ∈ Icc (0 : ℝ) T, running (curve k g) t ≤ Real.exp (2 * (L * ε))

namespace Base

variable {k : ℕ} {ε₀ R M : ℝ} (H : Base ε₀ R)
include H

/-- The induction step of §3.3 uses only uniform control of the preceding
orders. The constant is independent of ε, n, T and the approximation. -/
theorem next_running (hk : 2 < k + 1) (hM : 1 ≤ M) (hprev : UniformNorm ε₀ k M) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ},
      ε ≤ ε₀ → Approximation ε n T g → RunningEstimate (k + 1) L ε n T g := by
  obtain ⟨B, _, hP⟩ := normBound_P (k + 1)
  have hR := hM.trans (le_max_left M B)
  obtain ⟨C, hC, hslice⟩ := exists_slice_approximation (show 1 ≤ k + 1 by omega) hR
  let L := 2 * peakCost (k + 1) C
  have hD := peakCost_pos (k + 1) (zero_le_one.trans hC)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L, hL, ?_⟩
  intro ε n T g he hg
  have hS := compactEnergy_approximation (k + 1) hg
  let U := running (curve (k + 1) g)
  let a (t : ℝ) := Real.sqrt (U t)
  have hsquare (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : a t ^ 2 = U t :=
    Real.sq_sqrt (zero_le_one.trans (hS.one_le_running ht))
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t)
      (q : Phase) : curve (k + 1) g r q ≤ a t ^ 2 := by
    rw [hsquare t ht]
    exact (le_add_of_nonneg_left zero_le_one).trans (hS.le_running ht hr q)
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : History (k + 1) t (max M B) (a t) g := by
    rcases ht.1.eq_or_lt with h0 | hpos
    · subst t
      intro r hr
      have hr0 := le_antisymm hr.2 hr.1
      subst r
      refine ⟨H.lower he hg 0 ht, ?_⟩
      intro j hj
      rw [hg.initial_eq, sub_zero]
      have hle := (le_max_right M B).trans (le_mul_of_one_le_right
        (zero_le_one.trans hR) (one_le_growth (Real.sqrt_nonneg (U 0)) (k + 1) j))
      exact normBound_mono zero_le_one hj hle (hP 1 zero_le_one le_rfl)
    · exact H.history_higher hk hM hprev hP he hg ⟨hpos, ht.2⟩ (Real.sqrt_nonneg _)
        (hbound t ht)
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    hslice hg ht (Real.sqrt_nonneg (U t)) (hh t ht)
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
      parabolicEnergy (k + 1) ε n g t q ≤ L * ε * Lambda (1 - t) * U t := by
    have ha : 1 ≤ a t := Real.one_le_sqrt.mpr (hS.one_le_running ht)
    have hle : a t ^ 2 + a t ≤ 2 * U t := by
      rw [← hsquare t ht, two_mul, sq]
      exact add_le_add le_rfl (le_mul_of_one_le_right (zero_le_one.trans ha) ha)
    have hcoef := mul_nonneg (mul_nonneg hD.le hg.pos.le) (hs t ht).log_pos.le
    refine ((hs t ht).pointwise hg.pos.le q (hbound t ht t ⟨ht.1, le_rfl⟩ q)).trans ?_
    refine (mul_le_mul_of_nonneg_left hle hcoef).trans_eq ?_
    unfold L
    ring
  have hc := (mul_pos hL hg.pos).le
  have hpeak (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (q : Phase)
      (hmax : ∀ p, curve (k + 1) g t p ≤ curve (k + 1) g t q) :
      ∃ d, HasDerivWithinAt (fun u => curve (k + 1) g u q) d (Icc 0 T) t ∧
        d ≤ L * ε * Lambda (1 - t) * U t := by
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have htS := hs t ht'
    have hd := diffuse_nonpos_of_max (htS.psd q) (1 - t)
      ((energy_smooth (k + 1) htS.time.1.le htS.perturb_smooth).of_le (by simp)) hmax
    refine ⟨_, curve_hasDerivWithinAt (k + 1) hg ht' q, ?_⟩
    exact (le_sub_iff_add_le.mpr
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hg.pos.le hd))).trans
      (hpt t ht' q)
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := hS.running_le_integral hg.time.2 hc hpeak ht
  exact ⟨hpt, hi, fun _ ht => hS.running_le_exp hg.time.2 hc hi ht⟩

/-- The integral comparison gives the entire norm induction directly
from order two, without a new smallness restriction. -/
theorem all_norm_via_running (k : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ UniformNorm ε₀ k M := by
  induction k with
  | zero => exact ⟨R, H.one, H.norm_low (by decide)⟩
  | succ k ih =>
    rcases le_or_gt (k + 1) 2 with hk | hk
    · exact ⟨R, H.one, H.norm_low hk⟩
    obtain ⟨M, hM, hprev⟩ := ih
    obtain ⟨L, hL, hl⟩ := H.next_running hk hM hprev
    obtain ⟨B, hB, hP⟩ := normBound_P (k + 1)
    refine ⟨B + Real.exp L, (Real.one_le_exp_iff.mpr hL.le).trans (le_add_of_nonneg_left hB), ?_⟩
    intro ε n T g he hg t ht
    refine norm_of_curve hg ht hP (Real.exp_pos L).le ?_
    intro q
    have hs := (compactEnergy_approximation (k + 1) hg).le_running ht
      (right_mem_Icc.mpr ht.1) q
    refine ((le_add_of_nonneg_left zero_le_one).trans hs).trans
      (((hl he hg).exponential t ht).trans ?_)
    have hle := mul_le_of_le_one_right hL.le (he.trans H.threshold.2)
    rw [sq, ← Real.exp_add, two_mul]
    exact Real.exp_le_exp.mpr (add_le_add hle hle)

/-- Every higher order satisfies both running estimates at the original
order-two threshold. -/
theorem running_estimate (hk : 3 ≤ k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ},
      ε ≤ ε₀ → Approximation ε n T g → RunningEstimate k L ε n T g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨M, hM, hprev⟩ := H.all_norm_via_running j
  exact H.next_running hk hM hprev

end Base
end Landau.Bernstein
