module

public import BoltzmannBlowup.Fluid.LerayMicro.Tightness

/-!
# Uniform short flights with unrestricted velocities

For the Leray limit of Remark 4 (`sec:conclude`), velocity tightness
extends the local transport estimate to all velocities. This statement
retains the whole sequence, even those indices at which the time scale
is large.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {K U R A C s ε δ : ℝ} {e : ℕ → ℝ} {G : ℕ → Gas} {H : Gas}

/-- Local L² in time with all spatial and velocity coordinates retained. -/
theorem fluct_full (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) :
    MemLp (field (fluct (e n) (G n))) 2 (full U) :=
  (h.fluct_window n hU).1.comp_measurePreserving
    (measurePreserving_prodAssoc (volume.restrict (Icc 0 U)) volume volume)

/-- Separate the short-flight error into the part inside a velocity
ball and two exterior energies. -/
theorem change_split (H : Gas) (ε s A : ℝ) (p : ST × Vel) :
    change ε s H p ^ 2 ≤
      (univ ×ˢ closedBall (0:Vel) A).indicator (fun q => change ε s H q ^ 2) p +
      2 * (tailEnergy A H p + tailEnergy A H (move ε s p)) := by
  by_cases hv : p.2 ∈ closedBall (0:Vel) A
  · rw [indicator_of_mem (show p ∈ univ ×ˢ closedBall (0:Vel) A from ⟨trivial,hv⟩)]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two
      (add_nonneg (tailEnergy_nonneg ..) (tailEnergy_nonneg ..)))
  · have hp : p ∈ exterior A := ⟨trivial,hv⟩
    have hq : move ε s p ∈ exterior A := ⟨trivial,hv⟩
    rw [indicator_of_notMem (show p ∉ univ ×ˢ closedBall (0:Vel) A from fun h => hv h.2),
      zero_add,tailEnergy,indicator_of_mem hp,indicator_of_mem hq]
    change (field H (move ε s p) - field H p)^2 ≤ _
    nlinarith only [sq_nonneg (field H p + field H (move ε s p))]

/-- Integrated estimate on a fixed spatial ball. -/
theorem flight_split (hi : MemLp (field H) 2 (full (U+1))) (ht : ε*s ∈ Icc 0 1)
    (hA : R ≤ A) :
    (∫ p, change ε s H p ^ 2 ∂cylinder U R) ≤
      (∫ p, change ε s H p ^ 2 ∂phaseBox U A) +
      4 * ∫ p, tailEnergy A H p ∂full (U+1) := by
  have hle := full_mono (show U ≤ U+1 from le_add_of_nonneg_right zero_le_one)
  have hm := (hi.comp_measurePreserving (pullback_preserving ε s U)).mono_measure
    (full_le_pullback ht U)
  have hc : Integrable (fun p => change ε s H p ^ 2) (cylinder U A) :=
    ((hm.sub (hi.mono_measure hle)).mono_measure (cylinder_le U A)).integrable_sq
  have h₁ : Integrable (tailEnergy A H) (full (U+1)) :=
    hi.integrable_sq.indicator (exterior_meas A)
  have h₂ := shift_full ht h₁ (tailEnergy_nonneg _ _)
  have hx := (cylinder_le U A).trans hle
  have hx' := h₁.mono_measure hx
  have hy' := h₂.1.mono_measure (cylinder_le U A)
  have hh := (hx'.add hy').const_mul 2
  have hv : MeasurableSet ((univ : Set ST) ×ˢ closedBall (0:Vel) A) :=
    MeasurableSet.univ.prod measurableSet_closedBall
  have hs : cylinder U R ≤ cylinder U A :=
    Measure.prod_mono (Measure.prod_mono le_rfl (Measure.restrict_mono_set _
      (closedBall_subset_closedBall hA))) le_rfl
  refine (integral_mono_measure hs (ae_of_all _ fun _ => sq_nonneg _) hc).trans ?_
  refine (integral_mono hc ((hc.indicator hv).add hh) (change_split H ε s A)).trans ?_
  rw [integral_add' (hc.indicator hv) hh,integral_indicator hv,integral_const_mul,
    integral_add' hx' hy']
  refine add_le_add ?_ ?_
  · rw [cylinder,← Measure.prod_restrict,Measure.restrict_univ]
  · have h₃ := integral_mono_measure hx (ae_of_all _ (tailEnergy_nonneg A H)) h₁
    have h₄ := (integral_mono_measure (cylinder_le U A)
      (ae_of_all _ fun _ => tailEnergy_nonneg _ _ _) h₂.1).trans h₂.2
    exact (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) zero_le_two).trans_eq (by ring)

/-- Full-velocity version of the short-flight estimate. -/
theorem all_velocities_of_gap (hk : Gap K) (hK : 0 < K) (h : LerayEntropy.Family e G C)
    (hs : Short e (fun n => fluct (e n) (G n))) (hU : 0 < U) (hR : 0 < R)
    (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[≥] (0:ℝ), ∀ n,
      (∫ p, change (e n) s (fluct (e n) (G n)) p ^ 2 ∂cylinder U R) ≤ δ := by
  have hu : 0 < U+1 := by positivity
  have hη : 0 < δ/5 := by positivity
  obtain ⟨A,hA,ht⟩ := ((eventually_ge_atTop R).and (tight_of_gap hk hK h hu hη)).exists
  obtain ⟨E,hE⟩ := h.small.bddAbove_range
  have hε (n : ℕ) : e n ≤ E := hE (mem_range_self n)
  have hp : 0 < E := (h.positive 0).trans_le (hε 0)
  filter_upwards [Icc_mem_nhdsGE (div_pos zero_lt_one hp),
    hs U A _ hU (hR.trans_le hA) hη] with s h₁ h₂ n
  have he : e n * s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (h.positive n).le h₁.1,
      (mul_le_mul_of_nonneg_right (hε n) h₁.1).trans ((le_div_iff₀' hp).mp h₁.2)⟩
  exact (flight_split (fluct_full h n hu.le) he hA).trans
    ((add_le_add (h₂ n) (mul_le_mul_of_nonneg_left (ht n) (by norm_num))).trans_eq (by ring))

end BoltzmannBlowup.Fluid.LerayMicro
