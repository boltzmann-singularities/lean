module

public import BoltzmannSoft.Plane.Mild.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of collisions away from the exceptional time

For continuity after `eq:approx` (2.5) in §2.2 we fix the relative velocity.
The singular speed and the merely measurable angular factor then
stay fixed in the limit. A shifted Gaussian majorises the remaining
dependence on the incoming variables.
The limits `GasBall.loss_tendsto` and `GasBall.gain_tendsto` allow
the position, velocity and time to vary simultaneously.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft.Plane

/-- Joint continuity on the closed interval of the extension. -/
def ContinuousTo (L : ℝ) (f : Gas) : Prop :=
  ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) {z | z.1 ∈ Icc (0 : ℝ) L}

/-- Joint continuity on the compact time interval used for the singularity. -/
abbrev SlabContinuous (f : Gas) : Prop := ContinuousTo 2 f

/-- Joint continuity on the entire future half-space. -/
def FutureContinuous (f : Gas) : Prop :=
  ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Ici 0 ×ˢ univ)

/-- Each point of the half-line has a relative neighbourhood in a finite slab. -/
theorem futureContinuous_of_forall {f : Gas} (h : ∀ L, ContinuousTo L f) :
    FutureContinuous f := by
  intro z hz
  apply (h (z.1 + 1) z ⟨hz.1, by linarith⟩).mono_of_mem_nhdsWithin
  have hu : ∀ᶠ w : ℝ × Vel × Vel in 𝓝 z, w.1 < z.1 + 1 :=
    (continuous_fst.tendsto z).eventually (gt_mem_nhds (by linarith))
  filter_upwards [eventually_mem_nhdsWithin, hu.filter_mono nhdsWithin_le_nhds] with w hw hwu
  exact ⟨hw.1,hwu.le⟩

/-- Local domination of the shifted Gaussian by a centred Gaussian. -/
theorem partner_gaussian_le {x : Vel} {M t δ : ℝ} (hx : ‖x‖ ≤ M)
    (hδ : 0 ≤ δ) (ht : δ ≤ |1 - t|) (w : Vel) :
    Real.exp (-‖focusY t x w‖ ^ 2) ≤
      Real.exp (M ^ 2) * Real.exp (-‖(δ / 2) • w‖ ^ 2) := by
  have h : ‖(1 - t) • w‖ ≤ ‖focusY t x w‖ + ‖x‖ := by
    simpa only [focusY, add_sub_cancel_left] using norm_sub_le (focusY t x w) x
  rw [norm_smul, Real.norm_eq_abs] at h
  have h' : ‖(δ / 2) • w‖ ≤ (‖focusY t x w‖ + M) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ δ / 2)]
    linarith only [mul_le_mul_of_nonneg_right ht (norm_nonneg w), h, hx]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h' 2,
    sq_nonneg (‖focusY t x w‖ - M), sq_nonneg M, sq_nonneg ‖focusY t x w‖]

variable {k : Kernel} {R : ℝ} {f : Gas}
variable {L : ℝ} {ι : Type*} {l : Filter ι} {T : ι → ℝ} {X V : ι → Vel} {t : ℝ} {x v : Vel}

/-- Joint continuity tested on a converging family of points inside the slab. -/
theorem ContinuousTo.tendsto (hc : ContinuousTo L f) (ht : t ∈ Icc (0 : ℝ) L)
    (hT : Tendsto T l (𝓝 t)) (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L)
    (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => f (T i) (X i) (V i)) l (𝓝 (f t x v)) := by
  exact (hc (t,x,v) ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hT.prodMk_nhds (hX.prodMk_nhds hV), hI⟩)

private theorem reverse_weight (k : Kernel) (u : Vel) (σ : Dir) :
    collisionWeight k (-u) σ = collisionWeight k u σ := by
  simp only [collisionWeight, angularWeight, norm_neg, smul_neg, inner_neg_left, k.b_even]

private theorem partner_majorant (k : Kernel) (ht : t ≠ 1)
    (hT : Tendsto T l (𝓝 t)) (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    ∃ B : Vel → ℝ, Integrable (fun u => speed k u * B u) ∧
      Integrable (fun z : CollisionSpace => collisionWeight k z.1 z.2 * B z.1)
        collisionMeasure ∧
      ∀ᶠ i in l, ∀ u, envelope k (T i) (X i) (V i - u) ≤ B u := by
  let δ := |1 - t| / 2
  have ha := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have hp : 0 < δ := by unfold δ; positivity
  let Y := fun i => -focusY (T i) (X i) (V i)
  have hY : Tendsto Y l (𝓝 (-focusY t x v)) := (hX.add ((hT.const_sub 1).smul hV)).neg
  let M := ‖-focusY t x v‖ + 1
  let E := fun u : Vel => Real.exp (-‖(δ / 2) • u‖ ^ 2)
  have he : Integrable E := by
    have h := focus_gaussian_integrable (t := 1 - δ / 2) (by linarith only [hp]) 0
    simpa only [E, focusY, zero_add, sub_sub_cancel] using h
  let B := fun u => Real.exp (M ^ 2) * E u
  have hm : Measurable B := by unfold B E; fun_prop
  have hb : Integrable (fun u => speed k (0 - u) * B u) := by
    have hh := speed_mul_integrable k 0 he (fun u => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    exact (hh.const_mul (Real.exp (M ^ 2))).congr (Eventually.of_forall fun _ => mul_left_comm ..)
  refine ⟨B, ?_, ?_, ?_⟩
  · simpa only [speed, zero_sub, norm_neg] using hb
  · simpa only [zero_sub, reverse_weight] using (collisionWeight_lift k 0 hm hb).1
  have hs : Tendsto (fun i => |1 - T i|) l (𝓝 |1 - t|) := (hT.const_sub 1).abs
  filter_upwards [hs.eventually (lt_mem_nhds (show δ < |1 - t| by unfold δ; linarith)),
    hY.norm.eventually (gt_mem_nhds (show ‖-focusY t x v‖ < M by unfold M; linarith))]
    with i hi hy
  intro u
  have heq : focusY (T i) (X i) (V i - u) = -focusY (T i) (Y i) u := by
    unfold Y focusY
    module
  rw [envelope, heq, norm_neg]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (profile_le_one _ _)).trans
    (partner_gaussian_le hy.le hp.le hi.le u)

variable [l.IsCountablyGenerated]

/-- Continuity of the frequency on the two open sides of the focus. -/
theorem GasBall.loss_tendsto (hf : GasBall k R f) (hc : ContinuousTo L f)
    (ht : t ∈ Icc (0 : ℝ) L) (hne : t ≠ 1) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L) (hX : Tendsto X l (𝓝 x))
    (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => loss k f (T i) (X i) (V i)) l (𝓝 (loss k f t x v)) := by
  obtain ⟨B,hB,_,hbound⟩ := partner_majorant k hne hT hX hV
  simp only [loss_relative]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hB.const_mul R) ?_
  · refine Eventually.of_forall fun i => Measurable.aestronglyMeasurable ?_
    exact (speed_measurable k).mul (hf.1.comp (show Measurable (fun u : Vel =>
      (T i, X i, V i - u)) by fun_prop))
  · filter_upwards [hbound] with i hi
    refine Eventually.of_forall fun u => ?_
    rw [norm_mul, Real.norm_of_nonneg (speed_nonneg k u), Real.norm_eq_abs, mul_left_comm R]
    exact mul_le_mul_of_nonneg_left ((hf.abs_le ..).trans
      (mul_le_mul_of_nonneg_left (hi u) hf.radius_nonneg)) (speed_nonneg k _)
  · refine Eventually.of_forall fun u => ?_
    exact tendsto_const_nhds.mul (hc.tendsto ht hT hI hX (hV.sub_const u))

/-- Joint continuity of the gain away from the focusing time. -/
theorem GasBall.gain_tendsto (hf : GasBall k R f) (hc : ContinuousTo L f)
    (ht : t ∈ Icc (0 : ℝ) L) (hne : t ≠ 1) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L) (hX : Tendsto X l (𝓝 x))
    (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => gain k f f (T i) (X i) (V i)) l (𝓝 (gain k f f t x v)) := by
  obtain ⟨B,_,hB,hbound⟩ := partner_majorant k hne hT hX hV
  simp only [gain_relative]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hB.const_mul (R * R * 2)) ?_
  · refine Eventually.of_forall fun i => Measurable.aestronglyMeasurable ?_
    have hp : Measurable (fun z : CollisionSpace =>
        (T i, X i, postV (V i) (V i - z.1) z.2.val)) := by unfold postV; fun_prop
    have hq : Measurable (fun z : CollisionSpace =>
        (T i, X i, postW (V i) (V i - z.1) z.2.val)) := by unfold postW; fun_prop
    exact (measurable_collisionWeight k).mul ((hf.1.comp hp).mul (hf.1.comp hq))
  · filter_upwards [hbound] with i hi
    refine Eventually.of_forall fun z => ?_
    have hσ : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
    rw [norm_mul, Real.norm_of_nonneg (collisionWeight_nonneg k _ _), Real.norm_eq_abs,
      abs_mul, mul_left_comm (R * R * 2), mul_assoc (R * R)]
    refine mul_le_mul_of_nonneg_left ?_ (collisionWeight_nonneg ..)
    refine (mul_le_mul (hf.abs_le ..) (hf.abs_le ..) (abs_nonneg _)
      ((abs_nonneg _).trans (hf.abs_le ..))).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left ((outgoing_envelope_le k _ _ _ _ _ hσ).trans
      (mul_le_mul_of_nonneg_left (hi _) (by norm_num))) (mul_self_nonneg R)
  · refine Eventually.of_forall fun z => ?_
    have hp : Continuous (fun u : Vel => postV u (u-z.1) z.2.val) := by unfold postV; fun_prop
    have hq : Continuous (fun u : Vel => postW u (u-z.1) z.2.val) := by unfold postW; fun_prop
    exact tendsto_const_nhds.mul ((hc.tendsto ht hT hI hX ((hp.tendsto v).comp hV)).mul
      (hc.tendsto ht hT hI hX ((hq.tendsto v).comp hV)))

end BoltzmannSoft.Plane
