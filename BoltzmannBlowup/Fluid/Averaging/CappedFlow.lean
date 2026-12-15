module

public import BoltzmannBlowup.Fluid.Averaging.Transport
public import BoltzmannBlowup.Fluid.Global.Continuous
public import BoltzmannBlowup.Fluid.Renormalized.Moment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport of the bounded rational truncation

For Remark 4 (`sec:conclude`), differentiate the truncation of a
density-capped solution in the scaled flight parameter. Its derivative
is controlled by the same absolute logarithmic source used to compare
two solutions. The constant is independent of the density cap.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Averaging

open Renormalized

variable {ε a B s t : ℝ} {f : Vel → Vel → ℝ} {F : Gas}

private theorem trunc_deriv (hB : 0 < B) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (trunc B) (B ^ 2 / (B + y) ^ 2) y := by
  have h := hasDerivAt_id' y
  convert (h.const_mul B).div (h.const_add B) (by positivity) using 1
  · rfl
  · ring

private theorem trunc_deriv_bound (hB : 0 < B) {y : ℝ} (hy : 0 ≤ y) :
    B ^ 2 / (B + y) ^ 2 ≤ (B + 1) / (1 + y) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← sub_nonneg, show (B + 1) * (B + y) ^ 2 - B ^ 2 * (1 + y) =
    B ^ 3 + B ^ 2 * y + B * y ^ 2 + 2 * B * y + y ^ 2 by ring]
  positivity

private def rate (ε a B : ℝ) (F : Gas) : Gas := fun t x v =>
  B ^ 2 / (B + F t x v) ^ 2 * (Capped.source ε a F t x v * ε)

/-- The positive source majorant for the truncated normalization. -/
def majorant (ε a B : ℝ) (F : Gas) : Gas := fun t x v =>
  (B + 1) / ε * Global.logCost a (F t x) v

private theorem rate_bound (h : Capped.Solution ε a f F) (hB : 0 < B)
    (ht : 0 ≤ t) (x v : Vel) : |rate ε a B F t x v| ≤ majorant ε a B F t x v := by
  have hε := h.knudsen
  have hf := h.positive t ht x v
  rw [rate, abs_mul, abs_of_nonneg (by positivity : 0 ≤ B ^ 2 / (B + F t x v) ^ 2)]
  refine (mul_le_mul_of_nonneg_right (trunc_deriv_bound hB hf.le) (abs_nonneg _)).trans
    (le_of_eq ?_)
  let z := Capped.factor a (rho F t x) * Q (F t x) (F t x) v
  have he : Capped.source ε a F t x v * ε = z / ε := by
    unfold Capped.source z
    field_simp
  rw [he, abs_div, abs_of_pos hε]
  change _ = (B + 1) / ε * (|z| / (1 + F t x v))
  ring

/-- The majorant is continuous even when the density cap varies along the approximations. -/
theorem majorant_joint (h : Capped.Solution ε a f F) (B : ℝ) :
    Mild.Joint (Ici 0) (majorant ε a B F) :=
  continuousOn_const.mul (Global.logCost_joint h)

/-- The truncations are continuous on the entire physical slab. -/
theorem trunc_joint (h : Capped.Solution ε a f F) (hB : 0 < B) :
    Mild.Joint (Ici 0) (fun t x v => trunc B (F t x v)) :=
  (continuousOn_const.mul h.joint).div (continuousOn_const.add h.joint)
    (fun _ hp => (add_pos hB (h.positive _ hp.1 _ _)).ne')

private theorem rate_joint (h : Capped.Solution ε a f F) (hB : 0 < B) :
    Mild.Joint (Ici 0) (rate ε a B F) :=
  (continuousOn_const.div ((continuousOn_const.add h.joint).pow 2)
    (fun _ hp => (pow_pos (add_pos hB (h.positive _ hp.1 _ _)) 2).ne')).mul
      (h.source_joint.mul continuousOn_const)

private theorem along (h : Capped.Solution ε a f F) (ht : 0 ≤ t) (x v : Vel)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u => F (t + ε * u) (x + u • v) v)
      (Capped.source ε a F (t + ε * r) (x + r • v) v * ε) r := by
  have hε := h.knudsen
  let y := x - (t / ε) • v
  let τ := fun u => t + ε * u
  have he (u : ℝ) : freeX ε (τ u) y v = x + u • v := by
    rw [freeX, show τ u / ε = t / ε + u by unfold τ; field_simp, add_smul]
    unfold y
    abel
  have ht' : 0 < τ r := by unfold τ; positivity
  have hd : HasDerivAt τ ε r := by
    simpa only [mul_one] using ((hasDerivAt_id' r).const_mul ε).const_add t
  have hh := ((h.flow _ ht'.le y v).hasDerivAt (Ici_mem_nhds ht')).comp r hd
  simp only [Function.comp_def, he] at hh
  exact hh

private theorem flight_continuous {G : Gas} (hG : Mild.Joint (Ici 0) G)
    (hε : 0 < ε) {p : ST × Vel} (hp : 0 ≤ p.1.1) (s : ℝ) :
    ContinuousOn (fun r => field G (move ε r p)) (Icc 0 s) :=
  hG.comp (f := fun r : ℝ => (p.1.1 + ε * r, p.1.2 + r • p.2, p.2)) (by fun_prop)
    (fun _ hr => ⟨add_nonneg hp (mul_nonneg hε.le hr.1), trivial⟩)

/-- The absolute change of the bounded truncation is controlled by the integrated log source. -/
theorem trunc_flight (h : Capped.Solution ε a f F) (hB : 0 < B)
    (hs : 0 ≤ s) (p : ST × Vel) (hp : 0 ≤ p.1.1) :
    |change ε s (fun t x v => trunc B (F t x v)) p| ≤
      ∫ r, field (majorant ε a B F) (move ε r p) ∂times s := by
  have hε := h.knudsen
  let g := fun r => field (fun t x v => trunc B (F t x v)) (move ε r p)
  let d := fun r => field (rate ε a B F) (move ε r p)
  have hc : ContinuousOn g (Icc 0 s) := flight_continuous (trunc_joint h hB) hε hp s
  have hd : IntegrableOn d (Icc 0 s) :=
    (flight_continuous (rate_joint h hB) hε hp s).integrableOn_Icc
  have he : (∫ r, d r ∂times s) = g s - g 0 := by
    rw [times, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc ?_
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr hd)
    intro r hr
    have ht := add_nonneg hp (mul_nonneg hε.le hr.1.le)
    exact (trunc_deriv hB (h.positive _ ht _ _).le).comp r (along h hp _ _ hr.1)
  have hz : g 0 = trunc B (F p.1.1 p.1.2 p.2) := by
    simp [g, field, move, travel]
  rw [hz] at he
  change |g s - _| ≤ _
  rw [← he]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae hd.abs ((flight_continuous (majorant_joint h B) hε hp s).integrableOn_Icc)
      ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact rate_bound h hB (add_nonneg hp (mul_nonneg hε.le hr.1)) _ _

end BoltzmannBlowup.Fluid.Averaging
