module

public import BoltzmannBlowup.Mild.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of collisions away from the exceptional time

For the continuity argument after `eq:bounds` (2.6) in §2.3 we use a
partner Gaussian uniform on compact sets of the incoming variables.
The limits `GasBall.loss_tendsto` and `GasBall.gain_tendsto` allow
the position, velocity and time to vary simultaneously.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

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

private theorem outgoing_partner_le (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    bracket w ≤ bracket (postV v w σ) * bracket (postW v w σ) := by
  have hpos : 0 ≤ bracket (postV v w σ) * bracket (postW v w σ) := by
    unfold bracket
    positivity
  have h : bracket w ^ 2 ≤ (bracket (postV v w σ) * bracket (postW v w σ)) ^ 2 := by
    rw [mul_pow, bracket_sq, bracket_sq, bracket_sq]
    nlinarith only [collision_energy v w σ hσ, sq_nonneg ‖v‖,
      mul_nonneg (sq_nonneg ‖postV v w σ‖) (sq_nonneg ‖postW v w σ‖)]
  exact (Real.le_sqrt_of_sq_le h).trans (Real.sqrt_sq hpos).le

private theorem speed_outgoing_profile (k : Kernel) (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    ‖v - w‖ ^ k.γ * (profile k (postV v w σ) * profile k (postW v w σ)) ≤ 1 + ‖v‖ := by
  let p := postV v w σ
  let q := postW v w σ
  have hb : 1 ≤ bracket w := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hb' := zero_lt_one.trans_le hb
  have hw : ‖w‖ ≤ bracket w := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have h : ‖v - w‖ ≤ (1 + ‖v‖) * bracket w := by
    linarith only [norm_sub_le v w, hw, le_mul_of_one_le_right (norm_nonneg v) hb]
  have h1 : 1 ≤ (1 + ‖v‖) * bracket w :=
    hb.trans (le_mul_of_one_le_left hb'.le (le_add_of_nonneg_right (norm_nonneg _)))
  have hs : ‖v - w‖ ^ k.γ ≤ (1 + ‖v‖) * bracket w := by
    refine (Real.rpow_le_rpow (norm_nonneg _) h k.nonneg).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 k.le_one
  have hprod : profile k p * profile k q ≤ 1 / bracket w := by
    refine (mul_le_mul (profile_le_cubic k p) (profile_le_cubic k q)
      (profile_pos k q).le ((profile_pos k p).le.trans (profile_le_cubic k p))).trans ?_
    rw [one_div_mul_one_div, ← mul_pow]
    refine one_div_le_one_div_of_le hb' ?_
    have hl : bracket w ≤ bracket p * bracket q := outgoing_partner_le v w σ hσ
    refine hl.trans ?_
    rw [show 3 = 1 + 2 from rfl, pow_add, pow_one]
    exact le_mul_of_one_le_right (hb'.le.trans hl) (one_le_pow₀ (hb.trans hl))
  refine (mul_le_mul hs hprod (mul_nonneg (profile_pos k p).le (profile_pos k q).le)
    (zero_le_one.trans h1)).trans_eq ?_
  rw [mul_assoc, mul_one_div, div_self hb'.ne', mul_one]

variable {k : Kernel} {R : ℝ} {f : Gas}

/-- A loss majorant retaining both the spatial Gaussian and the borderline tail. -/
theorem GasBall.lossTerm_gaussian (hf : GasBall k R f) (t : ℝ) (x v w : Vel) :
    ‖‖v - w‖ ^ k.γ * f t x w‖ ≤
      R * (1 + ‖v‖) * (profile .constant w * Real.exp (-‖focusY t x w‖ ^ 2)) := by
  have hs := Real.rpow_nonneg (norm_nonneg (v - w)) k.γ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs (hf.nonneg t x w))]
  refine (mul_le_mul_of_nonneg_left (hf.le t x w) hs).trans ?_
  rw [envelope, mul_left_comm, ← mul_assoc (‖v - w‖ ^ k.γ), mul_assoc R (1 + ‖v‖),
    ← mul_assoc (1 + ‖v‖)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (speed_profile_shift k v w) (Real.exp_pos _).le)
    hf.radius_nonneg

/-- A pointwise gain majorant after removing the output Gaussian. -/
theorem GasBall.gainTerm_gaussian (hf : GasBall k R f) (t : ℝ) (x v : Vel)
    (z : CollisionSpace) :
    ‖gainTerm k (f t x) (f t x) v z‖ ≤
      R * R * ((1 + ‖v‖) * Real.exp (-‖focusY t x z.1‖ ^ 2)) := by
  have hσ : ‖z.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.2.property
  refine (gainTerm_bound k (f := f) (g := f) (hf.abs_le t x) (hf.abs_le t x) v z).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg R))
  unfold gainTerm envelope
  rw [mul_mul_mul_comm (profile k _), gaussian_invariant _ _ _ _ _ hσ, ← mul_assoc]
  exact mul_le_mul (speed_outgoing_profile k v z.1 z.2.val hσ)
    (mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)

variable {L : ℝ} {ι : Type*} {l : Filter ι} {T : ι → ℝ} {X V : ι → Vel} {t : ℝ} {x v : Vel}

/-- Joint continuity tested on a converging family of points inside the slab. -/
theorem ContinuousTo.tendsto (hc : ContinuousTo L f) (ht : t ∈ Icc (0 : ℝ) L)
    (hT : Tendsto T l (𝓝 t)) (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L)
    (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => f (T i) (X i) (V i)) l (𝓝 (f t x v)) := by
  exact (hc (t,x,v) ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hT.prodMk_nhds (hX.prodMk_nhds hV), hI⟩)

private theorem partner_majorant {A : ℝ} (hA : 0 ≤ A) (ht : t ≠ 1)
    (hT : Tendsto T l (𝓝 t)) (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    ∃ B : Vel → ℝ, Integrable B ∧ ∀ᶠ i in l, ∀ w : Vel,
      A * (1 + ‖V i‖) * Real.exp (-‖focusY (T i) (X i) w‖ ^ 2) ≤ B w := by
  let δ := |1 - t| / 2
  have ha := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have hp : 0 < δ := by unfold δ; positivity
  let M := ‖x‖ + 1
  let N := ‖v‖ + 1
  let E := fun w : Vel => Real.exp (-‖(δ / 2) • w‖ ^ 2)
  have he : Integrable E := by
    have h := focus_gaussian_integrable (t := 1 - δ / 2) (by linarith only [hp]) 0
    simpa only [E, focusY, zero_add, sub_sub_cancel] using h
  refine ⟨_, (he.const_mul (Real.exp (M ^ 2))).const_mul (A * (1 + N)), ?_⟩
  have hs : Tendsto (fun i => |1 - T i|) l (𝓝 |1 - t|) := (hT.const_sub 1).abs
  filter_upwards [hs.eventually (lt_mem_nhds (show δ < |1 - t| by unfold δ; linarith)),
    hX.norm.eventually (gt_mem_nhds (show ‖x‖ < M by unfold M; linarith)),
    hV.norm.eventually (gt_mem_nhds (show ‖v‖ < N by unfold N; linarith))] with i hi hx hv
  intro w
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv.le) hA)
    (partner_gaussian_le hx.le hp.le hi.le w) (Real.exp_pos _).le
    (by unfold N; positivity)

variable [l.IsCountablyGenerated]

/-- Continuity of the frequency on the two open sides of the focus. -/
theorem GasBall.loss_tendsto (hf : GasBall k R f) (hc : ContinuousTo L f)
    (ht : t ∈ Icc (0 : ℝ) L) (hne : t ≠ 1) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L) (hX : Tendsto X l (𝓝 x))
    (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => loss k f (T i) (X i) (V i)) l (𝓝 (loss k f t x v)) := by
  obtain ⟨B,hB,hbound⟩ := partner_majorant hf.radius_nonneg hne hT hX hV
  unfold loss
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
  · filter_upwards [hT.eventually (isOpen_ne.mem_nhds hne)] with i hi
    exact (hf.loss_integrable hi _ _).aestronglyMeasurable
  · filter_upwards [hbound] with i hi
    refine Eventually.of_forall fun w => (hf.lossTerm_gaussian _ _ _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le
      (profile_le_one _ _)) (mul_nonneg hf.radius_nonneg (by positivity))).trans (hi w)
  · refine Eventually.of_forall fun w => ?_
    exact ((hV.sub_const w).norm.rpow_const (Or.inr k.nonneg)).mul
      (hc.tendsto ht hT hI hX tendsto_const_nhds)

/-- Joint continuity of the gain away from the focusing time. -/
theorem GasBall.gain_tendsto (hf : GasBall k R f) (hc : ContinuousTo L f)
    (ht : t ∈ Icc (0 : ℝ) L) (hne : t ≠ 1) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L) (hX : Tendsto X l (𝓝 x))
    (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => gain k f f (T i) (X i) (V i)) l (𝓝 (gain k f f t x v)) := by
  obtain ⟨B,hB,hbound⟩ := partner_majorant (mul_self_nonneg R) hne hT hX hV
  have hi : Integrable (fun z : CollisionSpace => B z.1) collisionMeasure := hB.comp_fst scattering
  unfold gain
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact Eventually.of_forall fun i => (hf.gain_integrable _ _ _).aestronglyMeasurable
  · filter_upwards [hbound] with i hb
    refine Eventually.of_forall fun z => (hf.gainTerm_gaussian _ _ _ z).trans ?_
    rw [← mul_assoc]
    exact hb z.1
  · refine Eventually.of_forall fun z => ?_
    have hp : Continuous (fun u : Vel => postV u z.1 z.2.val) := by unfold postV; fun_prop
    have hq : Continuous (fun u : Vel => postW u z.1 z.2.val) := by unfold postW; fun_prop
    exact ((hV.sub_const z.1).norm.rpow_const (Or.inr k.nonneg)).mul
      ((hc.tendsto ht hT hI hX ((hp.tendsto v).comp hV)).mul
        (hc.tendsto ht hT hI hX ((hq.tendsto v).comp hV)))

end BoltzmannBlowup
