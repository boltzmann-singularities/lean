module

public import BoltzmannBlowup.Fluid.BalanceLimit.Transport

/-!
# Strong convergence of boundary and transport terms

In Remark 4 (`sec:conclude`) both the normalised kinetic equation and
the mass equation have the same type of integrals. Endpoint convergence
is obtained on every time slice, with no exceptional set of times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global.Passage

open Renormalized (normalized)

variable {ε U t : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}
  {Γ γ : ℝ → ℝ} {p : ℝ → Phase → ℝ}

private theorem normalized_tendsto (ha : Approximation ε f a F) (hl : Limit f F G)
    (hn : Renormalized.Bounded Γ γ) (ht : 0 ≤ t) (z : Phase)
    (h : Tendsto (fun i => F i t z.1 z.2) atTop (𝓝 (G t z.1 z.2))) :
    Tendsto (fun i => normalized Γ (F i) t z * p t z) atTop (𝓝 (normalized Γ G t z * p t z)) :=
  ((ratio_tendsto ha hl ht (z := z) h hn.value).const_mul _).mul_const _

/-- Strong convergence of all admissible boundary terms. -/
theorem boundary (ha : Approximation ε f a F) (hl : Limit f F G) (hn : Renormalized.Bounded Γ γ)
    (hp : Admissible p) (ht : 0 ≤ t) :
    Strong (volume.prod volume) (fun i z => normalized Γ (F i) t z * p t z)
      (fun z => normalized Γ G t z * p t z) := by
  refine (density_budget ha ht).strong ?_ ?_ ?_
  · intro i
    have hc := ((ha.solution i).normalized_continuous t hn).mul hp.cont.continuousOn
    exact (hc.comp_continuous (f := fun z => (t,z)) (by fun_prop)
      (fun _ => ⟨⟨ht,le_rfl⟩,trivial⟩)).aestronglyMeasurable
  · exact (hl.slice t ht).mono fun z hz => normalized_tendsto ha hl hn ht z hz
  · intro η hη
    obtain ⟨H,hi,hb⟩ := hp.majorant hn hη
    exact ⟨H,hi,fun i => ae_of_all _ fun z => hb (F i) t z ((ha.solution i).positive t ht _ _).le⟩

/-- Strong convergence in space-time of the transport terms, including
the linear velocity factor in spatial tests. -/
theorem convection (ha : Approximation ε f a F) (hl : Limit f F G) (hn : Renormalized.Bounded Γ γ)
    (hp : Admissible p) (hU : 0 ≤ U) :
    Strong (Renormalized.slab 0 U) (fun i z => normalized Γ (F i) z.1 z.2 * p z.1 z.2)
      (fun z => normalized Γ G z.1 z.2 * p z.1 z.2) := by
  refine (slab_budget ha hU).strong ?_ ?_ ?_
  · exact fun i => Renormalized.continuous_meas
      (((ha.solution i).normalized_continuous U hn).mul hp.cont.continuousOn)
  · filter_upwards [slab_time U,gas_ae ha hl hU] with z ht hz
    exact normalized_tendsto ha hl hn ht.1 z.2 hz
  · intro η hη
    obtain ⟨H,hi,hb⟩ := hp.majorant hn hη
    refine ⟨fun z => H z.2,hi.comp_snd _,fun i => ?_⟩
    filter_upwards [slab_time U] with z ht
    exact hb (F i) _ z.2 ((ha.solution i).positive _ ht.1 _ _).le

/-- The local mass balance passes to the limit before any use of
collision convergence. -/
theorem mass (ha : Approximation ε f a F) (hl : Limit f F G) (hU : 0 ≤ U)
    {ψ : ℝ × Vel → ℝ} (hψ : Renormalized.Test ψ) : Renormalized.Mass ε 0 U G ψ := by
  obtain ⟨hp,hq⟩ := admissible (hψ.mass ε)
  refine strong_balance
    (R := fun i t z => F i t z.1 z.2 * ψ (t,z.1))
    (W := fun i t z => F i t z.1 z.2 * Renormalized.drift ε ψ t z)
    (fun i => (ha.solution i).mass (ha.spatial i) hU hψ) ?_ ?_
  · intro t ht
    simpa only [Renormalized.normalized_identity] using
      boundary ha hl Renormalized.Bounded.identity hp ht.1
  · have h := convection ha hl Renormalized.Bounded.identity hq hU
    simp only [Renormalized.normalized_identity] at h
    exact h

end BoltzmannBlowup.Fluid.Global.Passage
