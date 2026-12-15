module

public import BoltzmannBlowup.Regularity.Weights

/-!
# Smoothness in the original phase coordinates

For Theorem 1 (`theo:main`), after `eq:product` (2.7), the differentiated
integral equation gives smoothness in characteristic coordinates on each
closed slab. The time-dependent shear is smooth including at time zero.
Theorem `contDiffOn_of_moving` returns to the original coordinates and
covers the full half-open time interval.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Regular

/-- Remove the free-transport shear on a closed time slab. -/
theorem contDiffOn_of_moving_slab {f : Gas} {T : ℝ}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => moving f p.1 p.2) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ) := by
  let S := fun p : ℝ × Phase => (p.1,p.2.1 - p.1 • p.2.2,p.2.2)
  have hS : ContDiff ℝ ∞ S := by unfold S; fun_prop
  have hs : MapsTo S (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun _ hp => ⟨hp.1,mem_univ _⟩
  refine (h.comp hS.contDiffOn hs).congr ?_
  intro p _
  simp only [Function.comp_apply,S,moving,sub_add_cancel]

/-- Smoothness of every closed pre-focus slab in characteristic coordinates
gives joint smoothness in time, position and velocity on the half-open slab. -/
theorem contDiffOn_of_moving {f : Gas}
    (hsm : ∀ T : ℝ, 0 < T → T < 1 →
      ContDiffOn ℝ ∞ (fun p : ℝ × Phase => moving f p.1 p.2) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) := by
  intro p hp
  let T := (1 + p.1) / 2
  have ht : p.1 ∈ Ico (0 : ℝ) 1 := hp.1
  have hpt : p.1 < T := by unfold T; linarith only [ht.2]
  have hT : T < 1 := by unfold T; linarith only [ht.2]
  have h := contDiffOn_of_moving_slab (hsm T (ht.1.trans_lt hpt) hT)
  refine (h p ⟨⟨ht.1,hpt.le⟩,mem_univ _⟩).mono_of_mem_nhdsWithin ?_
  have hlt : ∀ᶠ q in 𝓝 p, q.1 < T := (continuous_fst.tendsto p).eventually (gt_mem_nhds hpt)
  filter_upwards [eventually_mem_nhdsWithin,hlt.filter_mono nhdsWithin_le_nhds] with q hq hqt
  exact ⟨⟨hq.1.1,hqt.le⟩,mem_univ _⟩

end BoltzmannBlowup.Regular
