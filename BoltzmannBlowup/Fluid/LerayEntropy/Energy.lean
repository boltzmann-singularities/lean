module

public import BoltzmannBlowup.Fluid.LerayEntropy.SharpLimit
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Sharp limiting entropy and dissipation inequality

For Remark 4, `sec:conclude`, `Convergence.energy` gives the
limiting inequality at almost every time. The rate occurs with
coefficient one and the square-root fluctuation with coefficient two.
The argument takes simultaneous estimates at rational earlier times
and uses continuity of the cumulative dissipation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

variable {C E U s t : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate}

/-- The limiting quadratic entropy on a time slice. -/
def sliceEnergy (h : Gas) (t : ℝ) :=
  2 * ∫ z : Phase, h t z.1 z.2 ^ 2 ∂volume.prod volume

/-- The limiting square-root fluctuation belongs to L² on almost every slice. -/
theorem Convergence.mem_slice (hc : Convergence e F h q) (hU : 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), MemLp (Function.uncurry (h t)) 2 (volume.prod volume) := by
  filter_upwards [(hc.phase U hU).limit.integrable_sq.prod_right_ae] with t ht
  have hm : Measurable (Function.uncurry (h t)) :=
    hc.hmeas.comp (f := fun z => (t,z)) (by fun_prop)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ht

/-- Integrability of the limiting slice energies. -/
theorem Convergence.energy_integrable (hc : Convergence e F h q) (hU : 0 ≤ U) :
    IntegrableOn (sliceEnergy h) (Icc 0 U) :=
  (hc.phase U hU).limit.integrable_sq.integral_prod_left.const_mul 2

/-- Continuity of the accumulated collision dissipation. -/
theorem Convergence.cumulative_cont (hc : Convergence e F h q) (hU : 0 ≤ U) :
    ContinuousOn (cumulative q) (Icc 0 U) := by
  have hi := (hc.pair U hU).limit.integrable_sq
  have hh := intervalIntegral.continuousOn_primitive_Icc hi.integral_prod_left
  refine hh.congr (fun t ht => ?_)
  exact integral_prod _ (hc.pair t ht.1).limit.integrable_sq

/-- Energy inequality at almost every later time, with collision
dissipation accumulated through a fixed earlier time. -/
theorem Convergence.energy_earlier (hc : Convergence e F h q) (ha : Family e F C)
    (he : Tendsto (initialScale e F) atTop (𝓝 E)) (hs : 0 ≤ s) (hsU : s ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc s U), sliceEnergy h t + cumulative q s ≤ E := by
  have hU := hs.trans hsU
  have hi := (hc.energy_integrable hU).mono_set (Icc_subset_Icc hs le_rfl)
  have h₀ : IntegrableOn (fun _ => E - cumulative q s) (Icc s U) :=
    continuousOn_const.integrableOn_Icc
  suffices sliceEnergy h ≤ᵐ[volume.restrict (Icc s U)] (fun _ => E - cumulative q s) by
    exact this.mono fun _ ht => le_sub_iff_add_le.mp ht
  refine ae_le_of_forall_setIntegral_le hi h₀ (fun A hA _ => ?_)
  rw [Measure.restrict_restrict hA,setIntegral_const,smul_eq_mul]
  have hm := hA.inter (measurableSet_Icc (a := s) (b := U))
  have h₁ := hc.energy_region ha he hs hsU hm inter_subset_right
  have h₂ := hc.region hU hm (inter_subset_right.trans (Icc_subset_Icc hs le_rfl))
  rw [integral_prod _ h₂.limit.integrable_sq,← integral_const_mul] at h₁
  exact h₁

private theorem close_earlier {d : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) U)
    (hd : ContinuousWithinAt d (Icc 0 U) t)
    (hh : ∀ r : ℚ, 0 ≤ (r:ℝ) → (r:ℝ) ≤ t → d r ≤ E) : d t ≤ E := by
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · simpa [← ht₀] using hh 0 (by simp) (by simp [← ht₀])
  by_contra! hE
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp hd _ (sub_pos.mpr hE)
  have hp : max 0 (t-δ) < t := max_lt ht₀ (sub_lt_self _ hδ)
  obtain ⟨r,hr,hrt⟩ := exists_rat_btwn hp
  obtain ⟨hr₀,hrδ⟩ := max_lt_iff.mp hr
  have hw : dist (r:ℝ) t < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hrt)]
    linarith only [hrδ]
  have hh' := hc (show (r:ℝ) ∈ Icc 0 U from ⟨hr₀.le,hrt.le.trans ht.2⟩) hw
  rw [Real.dist_eq] at hh'
  linarith only [(abs_lt.mp hh').1,hh r hr₀.le hrt.le]

/-- Almost everywhere sharp energy bound on any finite interval. -/
theorem Convergence.energy_window (hc : Convergence e F h q) (ha : Family e F C)
    (he : Tendsto (initialScale e F) atTop (𝓝 E)) (hU : 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), sliceEnergy h t + cumulative q t ≤ E := by
  have hp (r : ℚ) : ∀ᵐ t ∂volume.restrict (Icc 0 U),
      0 ≤ (r:ℝ) → (r:ℝ) ≤ t → sliceEnergy h t + cumulative q r ≤ E := by
    by_cases hr : 0 ≤ (r:ℝ) ∧ (r:ℝ) ≤ U
    · have hh := (ae_restrict_iff' measurableSet_Icc).mp (hc.energy_earlier ha he hr.1 hr.2)
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hh] with t ht hh'
      exact fun _ hrt => hh' ⟨hrt,ht.2⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht hr₀ hrt
      exact (hr ⟨hr₀,hrt.trans ht.2⟩).elim
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_all_iff.mpr hp] with t ht hh
  exact close_earlier (d := fun s => sliceEnergy h t + cumulative q s) ht
    (continuousWithinAt_const.add (hc.cumulative_cont hU t ht)) hh

/-- Sharp energy inequality on the entire future half-line. -/
theorem Convergence.energy (hc : Convergence e F h q) (ha : Family e F C)
    (he : Tendsto (initialScale e F) atTop (𝓝 E)) :
    ∀ᵐ t ∂volume.restrict (Ici 0), sliceEnergy h t + cumulative q t ≤ E := by
  have hh (n : ℕ) := (ae_restrict_iff' measurableSet_Icc).mp
    (hc.energy_window ha he (Nat.cast_nonneg (α := ℝ) n))
  refine (ae_restrict_iff' measurableSet_Ici).mpr ?_
  filter_upwards [ae_all_iff.mpr hh] with t ht ht₀
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact ht n ⟨ht₀,hn⟩

end BoltzmannBlowup.Fluid.LerayEntropy
