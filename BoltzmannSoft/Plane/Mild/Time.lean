module

public import BoltzmannSoft.Plane.Mild.Collision
public import BoltzmannSoft.Plane.Angular.Rearrangement
public import BoltzmannSoft.Plane.Mild.Map

/-!
# Time domination and continuity through the focus

The rearrangement estimate in §2.3 reduces the whole family of
frequencies to the single characteristic at the origin. Its time
integrability follows from `eq:line` (2.1). The resulting majorant
also controls the gain for every iterate, even for intervals
containing the focusing time.

Main declarations `loss_uniform_majorant`, `GasBall.integratedGain_tendsto`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft.Plane

/-- A single integrable envelope for all collision frequencies, uniform
in both phase variables. The exceptional time one is a null set. -/
theorem loss_uniform_majorant (k : Kernel) (T : ℝ) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Icc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x v, loss k (envelope k) t x v ≤ B t := by
  refine ⟨fun t => loss k (envelope k) t 0 0, ?_, ?_⟩
  · simpa only [flight, smul_zero, sub_zero] using
      (envelope_ball k).loss_line_integrable_on T 0 0 0
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with t ht
    exact loss_envelope_rearrangement k ht

variable {L : ℝ} {k : Kernel} {R : ℝ} {f : Gas}

/-- A uniform time majorant for the frequency on the weighted ball. -/
theorem GasBall.loss_time_majorant (hf : GasBall k R f) (L : ℝ) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Icc 0 L) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 L), ∀ x v, ‖loss k f t x v‖ ≤ B t := by
  obtain ⟨B,hB,hb⟩ := loss_uniform_majorant k L
  refine ⟨_, hB.integrable.const_mul R, ?_⟩
  filter_upwards [hb, ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with t ht hn
  intro x v
  rw [Real.norm_of_nonneg (hf.loss_nonneg ..)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht x v) hf.radius_nonneg)
  unfold loss
  rw [← integral_const_mul]
  refine integral_mono (hf.loss_integrable hn x v)
    ((partner_envelope_integrable k hn x v).const_mul R) (fun w => ?_)
  rw [mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (hf.le ..) (speed_nonneg ..)

/-- A uniform time majorant for the gain on the weighted ball. -/
theorem GasBall.gain_time_majorant (hf : GasBall k R f) (L : ℝ) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Icc 0 L) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 L), ∀ x v, gain k f f t x v ≤ B t := by
  obtain ⟨B,hB,hb⟩ := loss_uniform_majorant k L
  refine ⟨_, hB.integrable.const_mul (R * R * 2), ?_⟩
  filter_upwards [hb, ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with t ht hn
  intro x v
  exact (hf.gain_majorant hn x v).2.trans
    (mul_le_mul_of_nonneg_left (ht x v) (mul_nonneg (mul_self_nonneg R) (by norm_num)))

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
  obtain ⟨B,hi,hb⟩ := hf.loss_time_majorant L
  let F := fun i u => loss k f u (flight (T i) u (X i) (V i)) (V i)
  let g := fun u => loss k f u (flight t u x v) v
  have hm (i : ι) : Measurable (F i) := by
    have h := (BoltzmannSoft.Plane.loss_measurable k hf.1).comp
      (show Measurable (fun u : ℝ => (u,flight (T i) u (X i) (V i),V i)) by
        unfold flight
        fun_prop)
    exact h
  refine (integral_tendsto (F := F) (g := g) ha ht hT hI hm hi ?_ ?_).neg.rexp
  · exact Eventually.of_forall fun _ => hb.mono fun _ hu => hu _ _
  · intro u hu hne
    exact hf.loss_tendsto hc hu hne tendsto_const_nhds (Eventually.of_forall fun _ => hu)
      (flight_tendsto hT hX hV u) hV

/-- Continuity in terminal data of the entire integral term in (2.4).
The instantaneous gain estimate supplies the time majorant. -/
theorem GasBall.integratedGain_tendsto (hf : GasBall k R f) (hc : ContinuousTo L f)
    (ht : t ∈ Icc (0 : ℝ) L) (hT : Tendsto T l (𝓝 t))
    (hI : ∀ᶠ i in l, T i ∈ Icc (0 : ℝ) L)
    (hX : Tendsto X l (𝓝 x)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => integratedGain k f (T i) (X i) (V i)) l
      (𝓝 (integratedGain k f t x v)) := by
  obtain ⟨B,hi,hb⟩ := hf.gain_time_majorant L
  unfold integratedGain
  refine integral_tendsto le_rfl ht hT hI ?_ hi ?_ ?_
  · intro i
    have ha := (attenuation_measurable k hf.1).comp
      (show Measurable (fun u : ℝ => (u,T i,X i,V i)) by fun_prop)
    have hg := (BoltzmannSoft.Plane.gain_measurable k hf.1 hf.1).comp
      (show Measurable (fun u : ℝ => (u,flight (T i) u (X i) (V i),V i)) by
        unfold flight
        fun_prop)
    exact ha.mul hg
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hb] with u hu hbu
    have hn := hf.gain_nonneg u (flight (T i) u (X i) (V i)) (V i)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (attenuation_pos _ _ _ _ _ _).le hn)]
    exact (mul_le_of_le_one_left hn (hf.attenuation_le_global hu.1 _ _)).trans
      (hbu _ _)
  · intro u hu hne
    exact (hf.attenuation_tendsto hc hu.1 ht hT hI hX hV).mul
      (hf.gain_tendsto hc hu hne tendsto_const_nhds (Eventually.of_forall fun _ => hu)
        (flight_tendsto hT hX hV u) hV)

end BoltzmannSoft.Plane
