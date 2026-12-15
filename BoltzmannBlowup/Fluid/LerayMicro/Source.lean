module

public import BoltzmannBlowup.Fluid.LerayMicro.SourceBound

/-!
# Vanishing local conservation defects

For Remark 4 (`sec:conclude`), momentum and kinetic energy are tested
with the same rational density normalisation and velocity cutoff.
Their scaled collision sources vanish in local L¹ in space-time
along the whole family.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging LerayMicro.Source

variable {e : ℕ → ℝ} {F : ℕ → Gas} {C U R : ℝ}

/-- Conservation defects for the three momentum tests and the pressure
test are locally integrable and tend to zero in local L¹. -/
theorem Family.defect (h : Family e F C) (hU : 0 < U) (hR : 0 < R)
    {W : Vel → ℝ} (hw : W = Dynamic.energy ∨ ∃ j, W = Dynamic.coord j) :
    (∀ n, Integrable (Dynamic.defect (e n) (F n) W) (box U R)) ∧
    Tendsto (fun n => ∫ z, |Dynamic.defect (e n) (F n) W z| ∂box U R)
      atTop (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := linearised.estimates
  have hd {a : ℝ} (ha : 0 < a) := source_bound h hU hR hw (K := K) (fun s hs => (hk s hs).1) ha
  refine ⟨fun n => (hd zero_lt_one n).1,Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  obtain ⟨a,ha,hb⟩ := LerayMicro.small_multiple C hδ
  have ht : Tendsto (fun n => coefficient (e n)) atTop (𝓝 0) := by
    simpa only [coefficient,Real.sqrt_zero,mul_zero,zero_add] using
      h.small.add (h.small.sqrt.const_mul 4)
  have he := ((ht.add_const a).mul_const C).add
    ((budget_small h hU hR (mode hw).growth K).zero.const_mul a⁻¹)
  rw [zero_add,mul_zero,add_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds hb)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact (hd ha n).2.trans_lt hn

end BoltzmannBlowup.Fluid.LerayEntropy
