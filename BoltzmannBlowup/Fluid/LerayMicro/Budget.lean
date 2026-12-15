module

public import BoltzmannBlowup.Fluid.LerayMicro.PairError

/-!
# Decay of the integrated error budget

The six collision-space costs of Remark 4 (`sec:conclude`) decay
on every bounded cylinder. We combine the weighted microscopic
convergence of the renormalised factor with the unweighted convergence
of the second square root.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Source

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy

/-- An integrable sequence on a space-time box with vanishing integral. -/
structure Small (U R : ℝ) (f : ℕ → ST → ℝ) : Prop where
  /-- Finiteness for every index. -/
  int : ∀ n, Integrable (f n) (box U R)
  /-- The integrals converge to zero. -/
  zero : Tendsto (fun n => ∫ z, f n z ∂box U R) atTop (𝓝 0)

variable {U R C : ℝ} {e : ℕ → ℝ} {G : ℕ → Gas} {W : Vel → ℝ}
  {f g : ℕ → ST → ℝ}

/-- Add two integrable costs with vanishing integral. -/
theorem Small.add (hf : Small U R f) (hg : Small U R g) :
    Small U R (fun n z => f n z + g n z) := by
  refine ⟨fun n => (hf.int n).add (hg.int n),?_⟩
  simp_rw [integral_add (hf.int _) (hg.int _)]
  simpa only [zero_add] using hf.zero.add hg.zero

/-- Multiplication by a fixed coefficient. -/
theorem Small.scale (hf : Small U R f) (a : ℝ) :
    Small U R (fun n z => a * f n z) := by
  refine ⟨fun n => (hf.int n).const_mul a,?_⟩
  simp_rw [integral_const_mul]
  simpa only [mul_zero] using hf.zero.const_mul a

/-- Integrate out velocity while retaining convergence. -/
theorem Small.average {k : ℕ → ST × Vel → ℝ}
    (hi : ∀ n, MemLp (k n) 2 (cylinder U R))
    (ht : Tendsto (fun n => ∫ p, k n p ^ 2 ∂cylinder U R) atTop (𝓝 0)) :
    Small U R (fun n z => ∫ v, k n (z,v) ^ 2) := by
  refine ⟨fun n => (hi n).integrable_sq.integral_prod_left,?_⟩
  exact ht.congr (fun n => integral_prod _ (hi n).integrable_sq)

/-- Constant in space-time with vanishing coefficient. -/
theorem Small.constant {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (U R : ℝ) :
    Small U R (fun n _ => a n) := by
  refine ⟨fun _ => integrable_const _,?_⟩
  simp_rw [integral_const,smul_eq_mul]
  simpa only [mul_zero] using ha.const_mul ((box U R).real univ)

/-- Multiplication of the uniformly bounded density integrals by a
vanishing coefficient. -/
theorem Small.energy (h : LerayEntropy.Family e G C) (hU : 0 ≤ U)
    (R : ℝ) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Small U R (fun n z => a n * density (fluct (e n) (G n)) z) := by
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hi (n) := density_bounds h n hU
  refine ⟨fun n => ((hi n).1.mono_measure hl).const_mul _,?_⟩
  simp_rw [integral_const_mul]
  have hd : Tendsto (fun n => |a n| * (U*C)) atTop (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using ha.abs.mul_const (U*C)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hd.eventually (gt_mem_nhds hδ)] with n hn
  refine lt_of_le_of_lt ?_ hn
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg
    (integral_nonneg (density_nonneg (fluct (e n) (G n))))]
  exact mul_le_mul_of_nonneg_left
    ((integral_mono_measure hl (ae_of_all _ (density_nonneg _)) (hi n).1).trans
      (hi n).2) (abs_nonneg _)

/-- The observed first variation error is square integrable for almost
every point of space-time. -/
theorem remainder_ae (h : LerayEntropy.Family e G C) (hU : 0 < U)
    (hR : 0 < R) (hw : Function.HasTemperateGrowth W) (n : ℕ) :
    ∀ᵐ z ∂box U R, Integrable (fun v => remainder W (e n) (G n) z v ^ 2) :=
  ((weighted_micro h hU hR linearised hw).1 n).integrable_sq.prod_right_ae

/-- The aggregate square cost tends to zero on every space-time box. -/
theorem budget_small (h : LerayEntropy.Family e G C) (hU : 0 < U)
    (hR : 0 < R) (hw : Function.HasTemperateGrowth W) (K : ℝ) :
    Small U R (fun n => budget K W (e n) (G n)) := by
  have h₂ : Tendsto (fun n => e n ^ 2) atTop (𝓝 0) := by simpa using h.small.pow 2
  have h₄ : Tendsto (fun n => e n ^ 4) atTop (𝓝 0) := by simpa using h.small.pow 4
  have hh (a : ℝ) : Tendsto (fun n => e n ^ 4 * a) atTop (𝓝 0) := by
    simpa using h₄.mul_const a
  have ha := Small.constant (show Tendsto (fun n => e n ^ 2 * (∫ v, tail W v)) atTop (𝓝 0)
    from by simpa using h₂.mul_const (∫ v, tail W v)) U R
  have hb := Small.energy h hU.le R (hh (∫ v, tailModes W v))
  have hc := Small.energy h hU.le R (hh (∫ v, tail W v))
  have hd := weighted_micro h hU hR linearised hw
  have he := micro_limit h hU hR
  have hf : Small U R (fun n => mixed W (e n) (fluct (e n) (G n))) :=
    ⟨fun n => (mixed_bound h hU.le hw zero_lt_one R n).1,mixed_zero h hU hR hw⟩
  exact (((ha.add hb).add (hc.add (Small.average hd.1 hd.2))).scale 8).add
    ((((Small.average he.1 he.2).scale (∫ v, weight W v)).add (hf.scale K)).scale 4)

end BoltzmannBlowup.Fluid.LerayMicro.Source
