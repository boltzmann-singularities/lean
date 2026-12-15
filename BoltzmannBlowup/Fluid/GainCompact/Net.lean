module

public import BoltzmannBlowup.Fluid.GainCompact.Smooth

/-!
# Finite sets of velocity tests

Remark 4 after `sec:conclude`. To estimate a smoothed gain at
output velocity `u`, take the angular mean of a translate of the
averaging density. The resulting velocity test is jointly continuous
in the output and partner velocities. A finite net of this parameter
set yields uniform approximation on the support of the inputs.
The main declaration is `finite_probes`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.GainCompact

variable {A R η : ℝ} {k : Vel → ℝ}

/-- Test at prescribed output and partner velocities. -/
def probe (k : Vel → ℝ) (p : Vel × Vel) (v : Vel) : ℝ :=
  angle (fun y => k (y - p.1)) (v,p.2)

/-- Uniform bound of the angular mean of a translated test. -/
theorem probe_bound (hb : ∀ y, |k y| ≤ A) (p : Vel × Vel) (v : Vel) :
    |probe k p v| ≤ A :=
  angle_bound (h := fun y => k (y - p.1)) (fun _ => hb _) _

/-- Joint continuity in all three velocity variables. -/
theorem probe_continuous (hk : Continuous k) (hb : ∀ y, |k y| ≤ A) :
    Continuous (Function.uncurry (probe k)) := by
  unfold Function.uncurry probe angle
  refine continuous_of_dominated (bound := fun _ => A) (fun q => ?_)
    (fun q => ae_of_all _ fun σ => ?_) (integrable_const _) (ae_of_all _ fun σ => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold postV
    fun_prop
  · exact hb _
  · unfold postV
    fun_prop

/-- Continuity of each test in the integration variable. -/
theorem probe_continuous_right (hk : Continuous k) (hb : ∀ y, |k y| ≤ A) (p : Vel × Vel) :
    Continuous (probe k p) :=
  (probe_continuous hk hb).comp (f := fun v : Vel => (p,v)) (by fun_prop)

private theorem net {K : Set (Vel × Vel)} {T : Set Vel} (hK : IsCompact K) (hT : IsCompact T)
    (H : Vel × Vel → Vel → ℝ) (hc : Continuous (Function.uncurry H)) (hη : 0 < η) :
    ∃ s : Finset (Vel × Vel), ∀ p ∈ K, ∃ q ∈ s, ∀ v ∈ T, |H p v - H q v| ≤ η := by
  classical
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod hT).uniformContinuousOn_of_continuous hc.continuousOn) η hη
  obtain ⟨t,ht,hfin,hcover⟩ := hK.finite_cover_balls hδ
  refine ⟨hfin.toFinset,fun p hp => ?_⟩
  obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.mp (hcover hp)
  refine ⟨q,hfin.mem_toFinset.mpr hq,fun v hv => ?_⟩
  have he : dist (p,v) (q,v) < δ := by
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hpq,hδ⟩
  simpa only [Function.uncurry, Real.dist_eq] using (hd (p,v) ⟨hp,hv⟩ (q,v) ⟨ht hq,hv⟩ he).le

/-- For outputs in the ball of radius `2R` and partners in the ball
of radius `R`, all probes are approximated on the support of the
inputs by a fixed finite set of compactly supported continuous tests. -/
theorem finite_probes (hk : Continuous k) (hb : ∀ y, |k y| ≤ A)
    (hR : 0 < R) (hη : 0 < η) :
    ∃ S : Finset (Vel → ℝ), (∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) ∧
      ∀ u w : Vel, ‖u‖ ≤ 2 * R → ‖w‖ ≤ R → ∃ ψ ∈ S,
        ∀ v : Vel, ‖v‖ ≤ R → |probe k (u,w) v - ψ v| ≤ η := by
  classical
  let b : ContDiffBump (0 : Vel) := ⟨R,R+1,hR,by linarith⟩
  let H (p : Vel × Vel) (v : Vel) := b v * probe k p v
  have hT := isCompact_closedBall (0 : Vel) R
  have hK := (isCompact_closedBall (0 : Vel) (2 * R)).prod hT
  obtain ⟨s,hs⟩ := net hK hT (probe k) (probe_continuous hk hb) hη
  refine ⟨s.image H,?_,fun u w hu hw => ?_⟩
  · intro ψ hψ
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hψ
    exact ⟨b.continuous.mul (probe_continuous_right hk hb p),b.hasCompactSupport.mul_right⟩
  · obtain ⟨p,hp,he⟩ := hs (u,w) ⟨by simpa using hu,by simpa using hw⟩
    refine ⟨H p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,fun v hv => ?_⟩
    have hv' : v ∈ closedBall (0 : Vel) R := by simpa using hv
    simpa only [H, b.one_of_mem_closedBall hv', one_mul] using he v hv'

end BoltzmannBlowup.Fluid.GainCompact
