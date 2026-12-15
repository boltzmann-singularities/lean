module

public import BoltzmannBlowup.Fluid.WeakNS.Discrepancy

/-!
# Recovery of the classical evolution

For `eq:NS`, the velocity discrepancy is both divergence free and
curl free. Its components are square-integrable harmonic functions
and therefore vanish. The resulting integral identity gives a
continuous time derivative at every positive interior time, with
the canonical pressure gauge of `sec:regular`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open Pressure

variable {S T ν t : ℝ} {u : Field}

namespace WeakNS

/-- Divergence and curl together imply that every component of the
integrated discrepancy is harmonic. -/
theorem Laws.harmonic (h : Laws ν S u) (hS : 0 < S) (hv : Velocity S u)
    (ht : t ∈ Icc 0 S) (i : Idx) : lap (discrepancy ν u i t) = 0 := by
  have he (j : Idx) : D j (D j (discrepancy ν u i t)) =
      D i (D j (discrepancy ν u j t)) := by
    rw [h.discrepancy_curl hS hv ht i j,hv.discrepancy_comm ht ν j j i]
  unfold lap
  simp_rw [he]
  rw [← D_sum (fun j => hv.discrepancy_diff_D ht ν j j),hv.discrepancy_div ht ν]
  funext x
  simp [D,Regular.xDeriv]

/-- The weak equations determine every velocity increment on the closed slab. -/
theorem Laws.evolves (h : Laws ν S u) (hS : 0 < S) (hv : Velocity S u) (i : Idx) :
    Evolves S (component u i) (rate ν u i) := by
  intro t ht
  exact sub_eq_zero.mp (harmonic_zero (hv.discrepancy_diff ht ν i)
    (hv.discrepancy_mem ht ν i []) (hv.discrepancy_diff_D ht ν i)
    (fun j => hv.discrepancy_mem ht ν i [j]) (fun j => hv.discrepancy_mem ht ν i [j,j])
    (h.harmonic hS hv ht i))

end WeakNS

namespace DistributionalFlow

/-- The velocity is pointwise divergence free on closed subintervals. -/
theorem regular (h : DistributionalFlow ν T u) (hS : S ∈ Ioo 0 T) : Velocity S u :=
  (h.laws S hS).velocity hS.1 (h.velocity S hS)

/-- Integrated evolution with the spatially reconstructed acceleration. -/
theorem evolves (h : DistributionalFlow ν T u) (hS : S ∈ Ioo 0 T) (i : Idx) :
    Evolves S (component u i) (rate ν u i) :=
  (h.laws S hS).evolves hS.1 (h.regular hS) i

/-- Classical time derivative at fixed spatial position. -/
theorem derivative (h : DistributionalFlow ν T u) (ht : t ∈ Ioo 0 T) (i : Idx) (x : Vel) :
    HasDerivAt (fun r => component u i r x) (rate ν u i t x) t := by
  obtain ⟨S,hs,hS⟩ := exists_between ht.2
  have hi : S ∈ Ioo 0 T := ⟨ht.1.trans hs,hS⟩
  exact ((h.evolves hi i).deriv ((h.regular hi).rate_reg ν i)
    ⟨ht.1.le,hs.le⟩ x).hasDerivAt (Icc_mem_nhds ht.1 hs)

/-- The velocity-only distributional assumptions give the ordinary
classical solution with a single pressure on the entire time domain. -/
theorem classicalFlow (h : DistributionalFlow ν T u) : ClassicalFlow ν T u := by
  refine ⟨h.velocity,h.compact,?_,fun _ ht i x => (h.derivative ht i x).differentiableAt,
    ?_,⟨pressure u,?_⟩⟩
  · intro t ht x
    obtain ⟨S,hs,hS⟩ := exists_between ht.2
    have hi : S ∈ Ioo 0 T := ⟨ht.1.trans_lt hs,hS⟩
    have he := congrFun ((h.regular hi).div t ⟨ht.1,hs.le⟩) x
    rw [Finset.sum_apply] at he
    exact he
  · intro i
    have hc : ContinuousOn (Function.uncurry (rate ν u i)) (Ioo 0 T ×ˢ univ) := by
      intro z hz
      obtain ⟨S,hs,hS⟩ := exists_between hz.1.2
      have hi : S ∈ Ioo 0 T := ⟨hz.1.1.trans hs,hS⟩
      exact (((h.regular hi).rate_reg ν i).joint.continuousAt
        (prod_mem_nhds (Icc_mem_nhds hz.1.1 hs) univ_mem)).continuousWithinAt
    exact hc.congr fun z hz => (h.derivative hz.1 i z.2).deriv
  · intro t ht
    have hv := h.regular ht
    have hs : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1.le
    refine ⟨(hv.pressure_reg.smooth t hs).differentiable (by simp),fun x i => ?_⟩
    rw [(h.derivative ht i x).deriv]
    exact hv.momentum hs ν i x

/-- Recovery of the regular pressure and all velocity and pressure
estimates used in the hydrodynamic expansion. -/
theorem strongFlow (h : DistributionalFlow ν T u) : StrongFlow ν T u :=
  h.classicalFlow.strongFlow

end DistributionalFlow

end BoltzmannBlowup.Fluid
