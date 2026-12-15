module

public import BoltzmannBlowup.Fluid.Spectral.Tails
public import BoltzmannBlowup.Fluid.Spectral.Rigidity

/-!
# The spectral gap on the microscopic unit sphere

Remark 4 after `sec:conclude`. The localised kernel and tail estimates
give weak continuity of the mixed term on the unit ball. A normalised
microscopic sequence with vanishing collision difference would therefore
have a unit weak limit with zero collision difference. This contradicts
the exact description of the null space.
The main declarations are `cross_limit` and `unit_gap`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Spectral

open Energy (SquareBound)
open LerayEntropy (Weak weak_compact)

variable {F : ℕ → Vel → ℝ} {f : Vel → ℝ}

/-- The untruncated mixed collision term is weakly continuous on
the velocity L² unit ball. -/
theorem cross_limit (hn : ∀ n, Measurable (F n)) (hm : Measurable f)
    (hw : Weak volume F f) (hb : ∀ n, (∫ v, F n v ^ 2) ≤ 1)
    (hf : (∫ v, f v ^ 2) ≤ 1) :
    Tendsto (fun n => cross (F n)) atTop (𝓝 (cross f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hτ : 0 < ε / 8 := by positivity
  obtain ⟨A,D,hD,h⟩ := uniform_cutoff hτ
  have he := h (f := f) ⟨hm,hw.limit.integrable_sq,hf⟩
  have ht := localized_limit hn hm hw hb hf A hD
  filter_upwards [Metric.tendsto_nhds.mp ht _ hτ] with n h₁
  have h₂ := h (f := F n) ⟨hn n,(hw.seq n).integrable_sq,hb n⟩
  rw [← Real.dist_eq] at h₂ he
  exact (dist_triangle _ (localized A D (F n)) _).trans_lt
    (by linarith [dist_triangle (localized A D (F n)) (localized A D f) (cross f),
      dist_comm (cross f) (localized A D f)])

/-- Vanishing of the five collision moments. -/
def Microscopic (f : Vel → ℝ) : Prop := ∀ i : Fin 5, (∫ v, basis i v * f v) = 0

/-- The microscopic condition passes to weak limits. -/
theorem microscopic_limit (hw : Weak volume F f) (ho : ∀ n, Microscopic (F n)) :
    Microscopic f := by
  intro i
  have h := hw.test _ (basis_memLp i)
  simp_rw [mul_comm _ (basis i _),fun n => ho n i] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private theorem Microscopic.form (ho : Microscopic f) (hm : Measurable f)
    (hf : MemLp f 2 volume) :
    dirichlet f = 4 * (∫ v, f v ^ 2) - 8 * cross f := by
  have hz : (∫ v, sqrtM v * f v) = 0 := ho 0
  rw [dirichlet_eq hm hf,hz]
  ring

private theorem no_escape (hn : ∀ n, Measurable (F n)) (hm : Measurable f)
    (hw : Weak volume F f) (hb : ∀ n, (∫ v, F n v ^ 2) = 1)
    (hf : (∫ v, f v ^ 2) ≤ 1) (ho : ∀ n, Microscopic (F n))
    (hd : Tendsto (fun n => dirichlet (F n)) atTop (𝓝 0)) : False := by
  have hc := cross_limit hn hm hw (fun n => (hb n).le) hf
  have hl : Tendsto (fun n => dirichlet (F n)) atTop (𝓝 (4 - 8 * cross f)) := by
    refine (tendsto_const_nhds.sub (hc.const_mul 8)).congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [(ho n).form (hn n) (hw.seq n),hb n,mul_one]
  have he := tendsto_nhds_unique hl hd
  have hmi := microscopic_limit hw ho
  have hform := hmi.form hm hw.limit
  have hpos := dirichlet_nonneg f
  have hz : dirichlet f = 0 := by linarith
  have hu : (∫ v, f v ^ 2) = 1 := by linarith
  have hp := rigidity hm hw.limit hz
  have hz' : (∫ v, f v ^ 2) = 0 := by
    refine Eq.trans (integral_congr_ae (hp.mono fun v hv => congrArg (· ^ 2) hv)) ?_
    unfold Microscopic at hmi
    simp [P_energy,hmi]
  linarith

/-- The collision energy has a strictly positive lower bound on
the unit sphere orthogonal to the five collision invariants. -/
theorem unit_gap :
    ∃ α > (0 : ℝ), ∀ {f : Vel → ℝ}, Measurable f → MemLp f 2 volume →
      (∫ v, f v ^ 2) = 1 → Microscopic f → α ≤ dirichlet f := by
  by_contra! h
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  choose F hn hi hb ho hd using fun n : ℕ => h (d n) (by unfold d; positivity)
  have hc : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => dirichlet (F n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => dirichlet_nonneg _) (fun n => (hd n).le) hc
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨σ,hσ,f,hm,hw,hf⟩ := weak_compact hi (fun n => (hb n).le)
  exact no_escape (fun n => hn (σ n)) hm hw (fun n => hb (σ n)) hf
    (fun n => ho (σ n)) (ht.comp hσ.tendsto_atTop)

end BoltzmannBlowup.Fluid.Spectral
