module

public import BoltzmannBlowup.Fluid.LerayMicro.Reduction

/-!
# No concentration of the spatial energy density

The same argument for Remark 4 (`sec:conclude`) gives a useful
separate conclusion. The mass of the local energy density on sets
where its ε² multiple is appreciable tends to zero, with all
velocities included.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {K τ U R C : ℝ} {e : ℕ → ℝ} {G : ℕ → Gas}

/-- The density of the extended field agrees on the original time interval. -/
theorem density_extend {z : ST} (hz : z.1 ∈ Icc (0:ℝ) U) (F : Gas) (ε : ℝ) :
    density (fluct ε (extend (U+1) F)) z = density (fluct ε F) z := by
  have ht := Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) hz
  simp only [density,fluct,extend_eq _ ht]

/-- Integrability and a uniform bound for the density of the actual
fluctuations, without extending time. -/
theorem density_bounds (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) :
    Integrable (density (fluct (e n) (G n))) (slab U) ∧
    (∫ z, density (fluct (e n) (G n)) z ∂slab U) ≤ U*C := by
  have ha := (control_extend h n (add_nonneg hU zero_le_one)).density_slab hU
  have he : density (fluct (e n) (extend (U+1) (G n))) =ᵐ[slab U]
      density (fluct (e n) (G n)) := by
    have ht : ∀ᵐ z ∂slab U, z.1 ∈ Icc 0 U :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    exact ht.mono fun _ hz => density_extend hz _ _
  exact ⟨ha.1.congr he,(integral_congr_ae he).symm.trans_le ha.2⟩

/-- Integration in velocity of the concentrated fraction gives a
truncated scalar density. -/
theorem high_density (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U)
    (hτ : 0 < τ) (R : ℝ) :
    let H := fluct (e n) (G n)
    let Q := fun z => fraction (e n) τ H z * density H z
    Integrable Q (box U R) ∧
    (∫ z, Q z ∂box U R) = ∫ p, high (e n) τ (fluct (e n) (extend (U+1) (G n))) p
      ∂cylinder U R := by
  intro H Q
  let L := fluct (e n) (extend (U+1) (G n))
  have ha := control_extend h n (add_nonneg hU zero_le_one)
  have hi := (ha.high_int hτ (e n) hU).mono_measure (cylinder_le U R)
  have he : (fun z => ∫ v, high (e n) τ L (z,v)) =ᵐ[box U R] Q := by
    have ht : ∀ᵐ z ∂box U R, z.1 ∈ Icc 0 U :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [ht] with z hz
    simp only [high,integral_const_mul]
    change fraction (e n) τ L z * density L z = fraction (e n) τ H z * density H z
    have hd : density L z = density H z := density_extend hz _ _
    rw [fraction,fraction,hd]
  exact ⟨hi.integral_prod_left.congr he,(integral_congr_ae he).symm.trans
    (integral_prod _ hi).symm⟩

/-- Concentrated mass tends to zero for each fixed positive threshold. -/
theorem high_density_of_gap (hk : Gap K) (hK : 0 < K) (h : LerayEntropy.Family e G C)
    (hs : Short e (fun n => fluct (e n) (G n))) (hU : 0 < U) (hR : 0 < R)
    (hτ : 0 < τ) :
    Tendsto (fun n => ∫ z, fraction (e n) τ (fluct (e n) (G n)) z *
      density (fluct (e n) (G n)) z ∂box U R) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hη : 0 < δ/15 := by positivity
  obtain ⟨a,ha,hp⟩ := prepare hk hK h hU hη
  have hi := high_estimate h hs hU hR hη hτ (profile_good ha) (hp.mono fun _ hn => hn.2)
  filter_upwards [hi] with n hn
  rw [Real.dist_eq,sub_zero,(high_density h n hU.le hτ R).2]
  rw [abs_of_nonneg (integral_nonneg (high_nonneg hτ _ _))]
  exact hn.trans_lt (by linarith only [hδ])

end BoltzmannBlowup.Fluid.LerayMicro
