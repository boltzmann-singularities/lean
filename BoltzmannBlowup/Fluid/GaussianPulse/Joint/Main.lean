module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Shell
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Local

/-!
# Commuting derivatives of the Gaussian pulse

Section 5, `eq:control` and `eq:data`. The exact pulse of (3.4) has
uniform initial derivative estimates along every smooth family of
velocity similarities and translations with bounded parameters at the
identity. The lower cutoff is chosen before the derivative order.
Local finiteness in velocity transfers the estimates to the full pulse.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse

private theorem bound_sum {m : ℕ} {f : ℕ → Phase → ℝ} {b : ℕ → ℝ}
    (h : ∀ k, Jets.Bound m (f k) (b k)) (J : ℕ) :
    Jets.Bound m (fun q => ∑ k ∈ Finset.range J, f k q) (∑ k ∈ Finset.range J, b k) := by
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Jets.Bound.zero EventuallyEq.rfl le_rfl
  | succ j ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h j)

/-- Commuting derivative bounds on all upper truncations of the Gaussian
pulse. The frames are precisely the similarities used in §5. -/
theorem segment_joint (S : Packets) {ε : ℝ} (hε : 0 < ε) (T : ℝ)
    {d : ℝ} (hd : -(1:ℝ)/256 ≤ d) (hd' : d ≤ 1/128) :
    ∀ᶠ N in atTop, ∀ m : ℕ, ∀ {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j (a : Classical.Motion), a.Tame m M → ∀ x v,
        ‖iteratedFDeriv ℝ m (Pulse.transform ε T (segment ε T S d N j) x v ∘ a.coordinates) 0‖ ≤
          C * narrow ε T decayP 0 x v := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (Data.eventually_width hε)
  filter_upwards [Data.eventually_valid S, eventually_ge_atTop N₀] with N hN hN₀ m M hM
  obtain ⟨C,hC,hb⟩ := Joint.shell_bound S hε T hd' m hM
  let b (k : ℕ) := C * sc (N+k) (Joint.exponent d)
  have hpos (k : ℕ) : 0 ≤ b k := mul_nonneg hC.le (sc_nonneg _ _)
  have hsum : Summable b := by
    have h := (summable_nat_add_iff N).mpr (summable_sc (Joint.exponent_neg hd))
    simpa only [b, Nat.add_comm N] using h.mul_left C
  refine ⟨∑' k, b k, tsum_nonneg hpos, fun j a ha x v => ?_⟩
  let f (k : ℕ) := Pulse.transform ε T (shell ε T S d (N+k)) x v ∘ a.coordinates
  have hk (k : ℕ) : Jets.Bound m (f k) (b k * narrow ε T decayP 0 x v) :=
    hb ha (N+k) (hN k) (h₀ _ (hN₀.trans (Nat.le_add_right N k))) x v
  have he : Pulse.transform ε T (segment ε T S d N j) x v ∘ a.coordinates =
      fun q => ∑ k ∈ Finset.range j, f k q := by
    funext q
    exact Data.segment_apply ..
  rw [he]
  refine ((bound_sum hk j).le m le_rfl).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ (fun k _ => hpos k))
    (Gain.narrow_pos ..).le

/-- The same estimate holds for the infinite sum because sufficiently
long truncations agree on a neighbourhood of each phase point. -/
theorem series_joint (S : Packets) {ε : ℝ} (hε : 0 < ε) (T : ℝ)
    {d : ℝ} (hd : -(1:ℝ)/256 ≤ d) (hd' : d ≤ 1/128) :
    ∀ᶠ N in atTop, ∀ m : ℕ, ∀ {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Classical.Motion, a.Tame m M → ∀ x v,
        ‖iteratedFDeriv ℝ m (Pulse.transform ε T (series ε T S d N) x v ∘ a.coordinates) 0‖ ≤
          C * narrow ε T decayP 0 x v := by
  filter_upwards [segment_joint S hε T hd hd'] with N hN m M hM
  obtain ⟨C,hC,h⟩ := hN m hM
  refine ⟨C,hC,fun a ha x v => ?_⟩
  let g (p : Param) := (x + p.1 x - (T/ε) • p.2, v + p.1 v + p.2)
  have hg : Continuous g := by unfold g; fun_prop
  have hu : Tendsto (g ∘ a.coordinates) (𝓝 0) (𝓝 (x,v)) := by
    have hzero : (g ∘ a.coordinates) 0 = (x,v) := by simp [g, a.coordinates_zero]
    rw [← hzero]
    exact (hg.comp a.smooth_coordinates.continuous).tendsto _
  obtain ⟨j,hj⟩ := (Data.eventually_segment_phase hε T S d N 0 (x,v)).exists
  have he : Pulse.transform ε T (segment ε T S d N j) x v ∘ a.coordinates =ᶠ[𝓝 0]
      Pulse.transform ε T (series ε T S d N) x v ∘ a.coordinates := hj.comp_tendsto hu
  rw [← (he.iteratedFDeriv ℝ m).eq_of_nhds]
  exact h j a ha x v

end BoltzmannBlowup.Fluid.GaussianPulse
