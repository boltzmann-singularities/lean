module

public import BoltzmannBlowup.Fluid.TruncatedJets.Finite

/-!
# Uniform control for the exact upper truncations

§5.2, `eq:control`. The outer index is the truncation parameter, and the inner
index belongs to the regularity proof for that exact solution. A common
bound on the collision inputs and the given uniform estimates on the
initial data allow both indices to vary independently.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Fluid.Classical
namespace BoltzmannBlowup.Fluid.TruncatedJets


/-- Smooth approximation schemes for a family of exact solutions, with one
uniform data estimate and one common collision envelope. -/
structure Family (ε T S B : ℝ) (F : Gas) (P : ℕ → Gas) where
  /-- Uniform estimates for the data across all upper cuts. -/
  data : Data ε T F P
  /-- For each cut one scheme for its exact solution. -/
  q : ∀ j, Scheme ε T S (P j)
  /-- No further change of data at any step. -/
  initial : ∀ j, (q j).g = fun _ => P j
  /-- Positivity of the radius used to estimate the collision. -/
  pos : 0 < B
  /-- Inputs to every collision remain in the same ball. -/
  weak : ∀ j n, Mild.Weighted ε T S B ((q j).input n)

variable {ε T S B C : ℝ} {F : Gas} {P g : ℕ → Gas}

/-- The data hypotheses only depend on the initial slices. -/
theorem replace_data (h : Data ε T F g) (he : ∀ j, P j 0 = g j 0) : Data ε T F P := by
  refine ⟨fun j => by rw [he]; exact h.rapid j,fun η hη => ?_,fun m => ?_,
    fun m _ hM => ?_⟩
  · filter_upwards [h.approx η hη] with j hj
    rwa [he]
  · obtain ⟨A,hA,ha⟩ := h.ordinary m
    refine ⟨A,hA,fun j x v => ?_⟩
    rw [jet,he]
    exact ha j x v
  · obtain ⟨A,hA,ha⟩ := h.joint m hM
    refine ⟨A,hA,fun j a ha' x v => ?_⟩
    have e : Pulse.transform ε T (P j) x v = Pulse.transform ε T (g j) x v := by
      funext p
      rw [Pulse.transform,Pulse.transform,he]
    rw [e]
    exact ha j a ha' x v

/-- For a single fixed index, use the constant sequence of those data. -/
theorem fixed_data (h : Data ε T F P) (j : ℕ) : Data ε T (P j) (fun _ => P j) := by
  refine ⟨fun _ => h.rapid j,fun η hη => .of_forall fun _ x v => ?_,fun m => ?_,
    fun m _ hM => ?_⟩
  · rw [sub_self,abs_zero]
    exact mul_nonneg hη.le (Gain.envelope_pos ..).le
  · obtain ⟨A,hA,ha⟩ := h.ordinary m
    exact ⟨A,hA,fun _ => ha j⟩
  · obtain ⟨A,hA,ha⟩ := h.joint m hM
    exact ⟨A,hA,fun _ => ha j⟩

/-- Existence of an entire family of regularity schemes, including the common B. -/
theorem family (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (hB : 0 < B)
    (hp : ∀ j, Mild.Solution ε T S B (P j)) (hg : Data ε T F P) :
    Nonempty (Family ε T S B F P) := by
  choose q hi hw using fun j => exact_scheme hε hS hST hB (hp j) (fixed_data hg j)
  exact ⟨⟨hg,q,hi,hB,hw⟩⟩

namespace Family

variable (p : Family ε T S B F P)

/-- One step of the common strong-weight estimate across both indices. -/
private theorem strong_step (hT : 0 ≤ T) (h : Estimates ε T S C)
    (j n : ℕ) {D : ℝ} (hD : 0 ≤ D) (hg : ∀ x v, |P j 0 x v| ≤ D * Classical.weight ε T 0 x v)
    {K : ℝ} (hK : K = (ε ^ 2)⁻¹ * (4 * B * C))
    (hi : ∀ t ∈ Icc 0 S, ∀ x v,
      |(p.q j).P n t x v| ≤ D * Mild.clock T K t * Classical.weight ε T t x v)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x v : Vel) :
    |(p.q j).P (n+1) t x v| ≤ D * Mild.clock T K t * Classical.weight ε T t x v := by
  let q := p.q j
  let W := Classical.weight ε T t x v
  have hfree : |Classical.free ε (P j) t x v| ≤ D * W := by
    have hh := hg (freeX ε (-t) x v) v
    rw [weight_initial] at hh
    exact hh
  have hint : |Mild.transportIntegral ε (q.rhs n) t x v| ≤ D * W * (Mild.clock T K t - 1) := by
    rw [← integral_budget hT ht.1, ← Real.norm_eq_abs, Mild.transportIntegral]
    apply norm_integral_le_of_norm_le (budget_integrable ht.1 (D*W) T K)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    let y := freeX ε (s-t) x v
    have hc := Mild.clock_pos T K s
    have hf (u : Vel) : |q.input n s y u| ≤ D * Mild.clock T K s * Classical.weight ε T s y u := by
      rw [Scheme.input,scale,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (q.contraction n s)).trans (hi s hs' y u)
    change ‖(ε ^ 2)⁻¹ * Q (q.input n s y) (q.input n s y) v‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ε ^ 2)⁻¹)]
    have hb := p.weak j n
    refine (mul_le_mul_of_nonneg_left (h.signed hs' (hb.joint.measurable hs' y)
      (mul_nonneg hD hc.le) p.pos.le hf (hb.bound s hs' y) v) (by positivity)).trans_eq ?_
    unfold y W increment
    rw [Classical.weight_flight,hK]
    ring
  rw [Scheme.advance,p.initial,Pi.add_apply,Pi.add_apply,Pi.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add hfree hint).trans_eq (by unfold W; ring))

/-- All approximants already have the improved velocity tail before the focus. -/
theorem strong (hT : 0 ≤ T) (h : Estimates ε T S C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j n, ∀ t ∈ Icc 0 S, ∀ x v,
      |(p.q j).P n t x v| ≤ A * Classical.weight ε T t x v := by
  obtain ⟨D,hD,hg⟩ := p.data.ordinary 0
  have hg' (j : ℕ) (x v : Vel) : |P j 0 x v| ≤ D * Classical.weight ε T 0 x v := by
    simpa only [jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one,Function.uncurry] using hg j x v
  let K := (ε ^ 2)⁻¹ * (4 * B * C)
  have hB := p.pos
  have hC := h.pos
  have hK : 0 ≤ K := by unfold K; positivity
  have hi (j n : ℕ) : ∀ t ∈ Icc 0 S, ∀ x v,
      |(p.q j).P n t x v| ≤ D * Mild.clock T K t * Classical.weight ε T t x v := by
    induction n with
    | zero =>
      intro t _ x v
      rw [Scheme.zero,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,abs_zero]
      exact mul_nonneg (mul_nonneg hD (Mild.clock_pos ..).le) (Classical.weight_pos ..).le
    | succ n ih => exact fun _ ht => p.strong_step hT h j n hD (hg' j) rfl ih ht
  refine ⟨D * Mild.clock T K S,mul_nonneg hD (Mild.clock_pos ..).le,fun j n t ht x v => ?_⟩
  exact (hi j n t ht x v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Mild.clock_mono hK T ht.2) hD) (Classical.weight_pos ..).le)

end Family

end BoltzmannBlowup.Fluid.TruncatedJets
