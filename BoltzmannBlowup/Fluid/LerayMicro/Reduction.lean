module

public import BoltzmannBlowup.Fluid.LerayMicro.Parameters

/-!
# Strong convergence of the microscopic part from the velocity gap

Combining the spectral estimate and short-flight control for Remark 4
(`sec:conclude`), we obtain strong local convergence with unrestricted
velocities. There is no further extraction of a subsequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {K U R C : ℝ} {e : ℕ → ℝ} {G : ℕ → Gas}

/-- Select a threshold and a common profile for all sufficiently
late indices. Work on the enlarged interval for the forward flight. -/
theorem prepare (hk : Gap K) (hK : 0 < K) (h : LerayEntropy.Family e G C)
    (hU : 0 < U) {η : ℝ} (hη : 0 < η) :
    ∃ a > (0:ℝ), ∀ᶠ n in atTop,
      (∫ p, low (e n) a (fluct (e n) (extend (U+1) (G n))) p ∂full (U+1)) ≤ η ∧
      (∫ p, excess (profile a) (fluct (e n) (extend (U+1) (G n))) p ∂full (U+1)) ≤ 3*η := by
  obtain ⟨a,ha,hl,ht⟩ := threshold K (U+1) C hη
  have he : Tendsto (fun n => e n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using h.small.pow 2
  refine ⟨a,ha,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds ha)] with n hn
  exact (data h n (add_nonneg hU.le zero_le_one)).errors hk hK ha hn.le hl ht

/-- Use the prepared envelope to control any high threshold. At a
fixed accuracy, the velocity cutoff and the flight length can be
chosen independently of the approximation index. -/
theorem high_estimate (h : LerayEntropy.Family e G C)
    (hs : Short e (fun n => fluct (e n) (G n))) (hU : 0 < U) (hR : 0 < R)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) {W : Vel → ℝ} (hw : Profile W)
    (hx : ∀ᶠ n in atTop,
      (∫ p, excess W (fluct (e n) (extend (U+1) (G n))) p ∂full (U+1)) ≤ 3*η) :
    ∀ᶠ n in atTop, (∫ p, high (e n) τ (fluct (e n) (extend (U+1) (G n))) p
      ∂cylinder U R) ≤ 14*η := by
  have hv : Tendsto (fun A => U*C * ∫ v, outside W A v) atTop (𝓝 0) := by
    simpa only [mul_zero] using hw.tail.const_mul (U*C)
  obtain ⟨A,hA,hv'⟩ := ((eventually_ge_atTop R).and (hv.eventually (gt_mem_nhds hη))).exists
  obtain ⟨B,hB,hb⟩ := hw.bounded A
  obtain ⟨s,hs',hc⟩ := short_step hs hU (hR.trans_le hA) hη
  have hd := dispersion_small h.small B τ U C s
  filter_upwards [h.small.eventually (gt_mem_nhds zero_lt_one),
    hx,hd.eventually (gt_mem_nhds hη)] with n he' hn hd'
  have hn' : e n ∈ Icc (0:ℝ) 1 := ⟨(h.positive n).le,he'.le⟩
  have ha := data h n (add_nonneg hU.le zero_le_one)
  exact ha.control.concentrated hw hU.le hτ hn' hs' hA hB.le hb
    ((change_extend hn' hs' (G n) U A).trans_le (hc n)) hn hd'.le hv'.le

/-- Estimate of the microscopic error at fixed accuracy. -/
theorem microscopic_estimate (hk : Gap K) (hK : 0 < K) (h : LerayEntropy.Family e G C)
    (hs : Short e (fun n => fluct (e n) (G n))) (hU : 0 < U) (hR : 0 < R)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop,
      (∫ p, field (residual (fluct (e n) (G n))) p ^ 2 ∂cylinder U R) ≤ 15*η := by
  obtain ⟨τ,hτ,hp⟩ := prepare hk hK h hU hη
  have hi := high_estimate h hs hU hR hη hτ (profile_good hτ) (hp.mono fun _ hn => hn.2)
  filter_upwards [hp,hi] with n hn hv
  have ha := data h n (add_nonneg hU.le zero_le_one)
  rw [← residual_extend]
  exact (ha.control.split hU.le hτ (e n) R).trans
    ((add_le_add hn.1 hv).trans_eq (by ring))

/-- The spectral inequality and uniform flight continuity suffice
for local strong microscopic convergence. -/
theorem vanishes_of_gap (hk : Gap K) (hK : 0 < K) (h : LerayEntropy.Family e G C)
    (hs : Short e (fun n => fluct (e n) (G n))) :
    Vanishes (fun n => residual (fluct (e n) (G n))) := by
  intro U R δ hU hR hδ
  filter_upwards [microscopic_estimate hk hK h hs hU hR
    (show 0 < δ/15 by positivity)] with n hn
  exact hn.trans_eq (by ring)

end BoltzmannBlowup.Fluid.LerayMicro
