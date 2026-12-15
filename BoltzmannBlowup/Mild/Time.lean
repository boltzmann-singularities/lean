module

public import BoltzmannBlowup.Mild.Collision
public import BoltzmannBlowup.Profile.FastLoss
public import BoltzmannBlowup.Mild.Map

/-!
# Time domination and continuity through the focus

The argument after `eq:bounds` (2.6) in §2.3 needs an integrable bound
uniform in the terminal variables on compact sets. Instead of estimating
a logarithm in time we use the constant-kernel profile and a Gaussian
at half scale. The time integral of this majorant is finite by (2.2).
`GasBall.attenuation_tendsto` and `GasBall.integratedGain_tendsto`
apply on the entire slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

/-- Partner weight used only for domination near the exceptional time. -/
private def timeWeight (z : Vel × ℝ) : ℝ :=
  profile .constant z.1 * Real.exp (-‖(1 - z.2) • ((1 / 2 : ℝ) • z.1)‖ ^ 2)

private theorem timeWeight_integrable (L : ℝ) :
    Integrable timeWeight ((volume : Measure Vel).prod (volume.restrict (Icc 0 L))) := by
  have hm : Measurable timeWeight := by unfold timeWeight profile bracket; fun_prop
  have hn (z : Vel × ℝ) : 0 ≤ timeWeight z :=
    mul_nonneg (profile_pos _ _).le (Real.exp_pos _).le
  have hc (w : Vel) : Continuous (fun s : ℝ => timeWeight (w,s)) := by
    simp only [timeWeight]
    fun_prop
  have hi := (lossKernel_integrable .constant 0).const_mul (2 * Real.sqrt Real.pi)
  refine (line_integral_transfer_on L hm hn hc hi ?_).1
  filter_upwards [volume.ae_ne (0 : Vel)] with w hw
  have hs := gaussian_line_bound_on L 0 ((1 / 2 : ℝ) • w)
    (smul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0) hw)
  simp only [zero_add] at hs
  simp only [timeWeight, integral_const_mul, Kernel.constant, zero_sub, norm_neg]
  refine (mul_le_mul_of_nonneg_left hs (profile_pos _ _).le).trans_eq ?_
  rw [Real.rpow_neg_one, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

variable {L : ℝ}

private theorem flight_norm_le {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) L)
    (hu : u ∈ Icc (0 : ℝ) L) (x v : Vel) :
    ‖flight t u x v‖ ≤ ‖x‖ + L * ‖v‖ := by
  have h : |t - u| ≤ L := abs_le.mpr
    ⟨by linarith only [ht.1, hu.2], by linarith only [ht.2, hu.1]⟩
  refine (norm_sub_le x ((t - u) • v)).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable {k : Kernel} {R : ℝ} {f : Gas}

/-- A single integrable majorant for all line frequencies with bounded
terminal positions and velocities. The exceptional time can be deleted. -/
theorem GasBall.loss_time_majorant (hf : GasBall k R f) {M N : ℝ} (hN : 0 ≤ N) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Icc (0 : ℝ) L) ∧
      ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) L), ∀ t ∈ Icc (0 : ℝ) L, ∀ x v : Vel,
        ‖x‖ ≤ M → ‖v‖ ≤ N → ‖loss k f u (flight t u x v) v‖ ≤ B u := by
  let K := M + L * N
  let C := R * (1 + N) * Real.exp (K ^ 2)
  have hi := timeWeight_integrable L
  refine ⟨_, hi.integral_prod_right.const_mul C, ?_⟩
  filter_upwards [hi.prod_left_ae, ae_restrict_mem measurableSet_Icc] with u hu hui
  intro t ht x v hx hv
  have hy : ‖flight t u x v‖ ≤ K := (flight_norm_le ht hui x v).trans
    (add_le_add hx (mul_le_mul_of_nonneg_left hv (ht.1.trans ht.2)))
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hu.const_mul C) (Eventually.of_forall fun w => ?_)
  refine (hf.lossTerm_gaussian u (flight t u x v) v w).trans ?_
  have he := partner_gaussian_le hy (abs_nonneg (1 - u)) le_rfl w
  have hn : ‖(|1 - u| / 2) • w‖ = ‖(1 - u) • ((1 / 2 : ℝ) • w)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ |1 - u| / 2), norm_smul,
      Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  rw [hn] at he
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hf.radius_nonneg)
    (mul_le_mul_of_nonneg_left he (profile_pos .constant w).le)
    (mul_nonneg (profile_pos _ _).le (Real.exp_pos _).le)
    (mul_nonneg hf.radius_nonneg (by positivity))).trans_eq ?_
  unfold C timeWeight
  ring

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {T : ι → ℝ} {X V : ι → Vel} {t : ℝ} {x v : Vel}

private theorem integral_tendsto {a : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Icc (0 : ℝ) L) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L)
    {F : ι → ℝ → ℝ} {g B : ℝ → ℝ}
    (hm : ∀ i, Measurable (F i))
    (hi : IntegrableOn B (Icc 0 L))
    (hb : ∀ᶠ i in l, ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) L), ‖F i u‖ ≤ B u)
    (hc : ∀ u ∈ Icc (0 : ℝ) L, u ≠ 1 → Tendsto (fun i => F i u) l (𝓝 (g u))) :
    Tendsto (fun i => ∫ u in Icc a (T i), F i u) l (𝓝 (∫ u in Icc a t, g u)) := by
  let H := fun i => (Icc a (T i)).indicator (F i)
  let h := (Icc a t).indicator g
  have e {b : ℝ} (h' : b ≤ L) (p : ℝ → ℝ) :
      (∫ u in Icc (0 : ℝ) L, (Icc a b).indicator p u) = ∫ u in Icc a b, p u := by
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict_of_subset
      (Icc_subset_Icc ha h')]
  have hlim : Tendsto (fun i => ∫ u in Icc (0 : ℝ) L, H i u) l
      (𝓝 (∫ u in Icc (0 : ℝ) L, h u)) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun i =>
        (hm i).aestronglyMeasurable.indicator measurableSet_Icc) ?_ hi ?_
    · filter_upwards [hb] with i hbi
      filter_upwards [hbi] with u hu
      unfold H
      by_cases hmem : u ∈ Icc a (T i)
      · rw [indicator_of_mem hmem]
        exact hu
      · rw [indicator_of_notMem hmem, norm_zero]
        exact (norm_nonneg _).trans hu
    · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne t),
        ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with u hu hut hu1
      by_cases hau : a ≤ u
      · rcases lt_or_gt_of_ne hut with hlt | hgt
        · unfold h
          rw [indicator_of_mem (show u ∈ Icc a t from ⟨hau,hlt.le⟩)]
          refine (hc u hu hu1).congr' ?_
          filter_upwards [hT.eventually (lt_mem_nhds hlt)] with i hi'
          exact (indicator_of_mem (show u ∈ Icc a (T i) from ⟨hau,hi'.le⟩) _).symm
        · unfold h
          rw [indicator_of_notMem (show u ∉ Icc a t from fun h' => hgt.not_ge h'.2)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hT.eventually (gt_mem_nhds hgt)] with i hi'
          exact (indicator_of_notMem (show u ∉ Icc a (T i) from fun h' => hi'.not_ge h'.2) _).symm
      · have hnot (b : ℝ) : u ∉ Icc a b := fun h' => hau h'.1
        simp only [h, H, indicator_of_notMem (hnot _)]
        exact tendsto_const_nhds
  unfold h at hlim
  rw [e ht.2] at hlim
  exact hlim.congr' (hI.mono fun i hi' => e hi'.2 (F i))

omit [l.IsCountablyGenerated] in
private theorem flight_tendsto (hT : Tendsto T l (𝓝 t)) (hX : Tendsto X l (𝓝 x))
    (hV : Tendsto V l (𝓝 v)) (u : ℝ) :
    Tendsto (fun i => flight (T i) u (X i) (V i)) l (𝓝 (flight t u x v)) :=
  hX.sub ((hT.sub_const u).smul hV)

/-- The attenuation is continuous in all terminal variables, even for a
terminal time on the focusing slice. -/
theorem GasBall.attenuation_tendsto (hf : GasBall k R f) (hc : ContinuousTo L f)
    {a : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (0 : ℝ) L)
    (hT : Tendsto T l (𝓝 t)) (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L)
    (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => attenuation k f a (T i) (X i) (V i)) l
      (𝓝 (attenuation k f a t x v)) := by
  obtain ⟨B,hi,hb⟩ := hf.loss_time_majorant (L := L) (M := ‖x‖ + 1) (N := ‖v‖ + 1) (by positivity)
  let F := fun i u => loss k f u (flight (T i) u (X i) (V i)) (V i)
  let g := fun u => loss k f u (flight t u x v) v
  have hm (i : ι) : Measurable (F i) := by
    have h := (BoltzmannBlowup.loss_measurable k hf.1).comp
      (show Measurable (fun u : ℝ => (u,flight (T i) u (X i) (V i),V i)) by
        unfold flight
        fun_prop)
    exact h
  refine (integral_tendsto (F := F) (g := g) ha ht hT hI hm hi ?_ ?_).neg.rexp
  · filter_upwards [hI, hX.norm.eventually (gt_mem_nhds (show ‖x‖ < ‖x‖ + 1 by linarith)),
      hV.norm.eventually (gt_mem_nhds (show ‖v‖ < ‖v‖ + 1 by linarith))] with i hi' hx hv
    exact hb.mono fun _ hu => hu _ hi' _ _ hx.le hv.le
  · intro u hu hne
    exact hf.loss_tendsto hc hu hne tendsto_const_nhds (Eventually.of_forall fun _ => hu)
      (flight_tendsto hT hX hV u) hV

/-- Continuity in terminal data of the entire integral term in (2.5).
The instantaneous gain estimate supplies the time majorant. -/
theorem GasBall.integratedGain_tendsto (hf : GasBall k R f) (hc : ContinuousTo L f)
    (ht : t ∈ Icc (0 : ℝ) L) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L)
    (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => integratedGain k f (T i) (X i) (V i)) l
      (𝓝 (integratedGain k f t x v)) := by
  let C := fun v : Vel => R * R * (12 * bracket v * ∫ w : Vel, 1 / bracket w ^ 4)
  have hC : Continuous C := by
    unfold C bracket
    fun_prop
  have hi : IntegrableOn (fun _ : ℝ => C v + 1) (Icc 0 L) :=
    integrableOn_const measure_Icc_lt_top.ne
  unfold integratedGain
  refine integral_tendsto le_rfl ht hT hI ?_ hi ?_ ?_
  · intro i
    have ha := (attenuation_measurable k hf.1).comp
      (show Measurable (fun u : ℝ => (u,T i,X i,V i)) by fun_prop)
    have hg := (BoltzmannBlowup.gain_measurable k hf.1 hf.1).comp
      (show Measurable (fun u : ℝ => (u,flight (T i) u (X i) (V i),V i)) by
        unfold flight
        fun_prop)
    exact ha.mul hg
  · filter_upwards [hI, ((hC.tendsto v).comp hV).eventually
      (gt_mem_nhds (show C v < C v + 1 by linarith))] with i hi' hv
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hn := hf.gain_nonneg u (flight (T i) u (X i) (V i)) (V i)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (attenuation_pos _ _ _ _ _ _).le hn)]
    exact (mul_le_of_le_one_left hn (hf.attenuation_le_global hu.1 _ _)).trans
      ((hf.gain_bound _ _ _).trans hv.le)
  · intro u hu hne
    exact (hf.attenuation_tendsto hc hu.1 ht hT hI hX hV).mul
      (hf.gain_tendsto hc hu hne tendsto_const_nhds (Eventually.of_forall fun _ => hu)
        (flight_tendsto hT hX hV u) hV)

end BoltzmannBlowup
