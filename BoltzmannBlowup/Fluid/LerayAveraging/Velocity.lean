module

public import BoltzmannBlowup.Fluid.LerayAveraging.Slow
public import BoltzmannBlowup.Fluid.LerayAveraging.Translations
public import BoltzmannBlowup.Fluid.Current.VelocityWeak

/-!
# Velocity data on a fixed time interval

In the compactness argument for Remark 4 of `sec:conclude`, extend
each velocity component by zero outside the selected time interval.
This lets us estimate the translation error of the difference from
the weak limit on the entire Euclidean space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy

/-- A time-restricted velocity component. -/
def trim (U : ℝ) (u : Field) (i : Fin 3) : ST → ℝ :=
  {z : ST | z.1 ∈ Icc 0 U}.indicator (fieldComponent u i)

/-- The velocity difference, extended by zero in time. -/
def discrepancy (U : ℝ) (u v : Field) (i : Fin 3) (z : ST) :=
  trim U u i z - trim U v i z

/-- Properties of a sequence and its limit needed for strong local convergence. -/
structure VelocityData (U : ℝ) (u : ℕ → Field) (v : Field) : Prop where
  /-- The testing interval has positive length. -/
  positive : 0 < U
  /-- All velocity components have a common L² bound. -/
  bounded : ∃ C > (0:ℝ), ∀ n i, SquareBound volume (trim U (u n) i) C
  /-- The weak limit also belongs to L². -/
  limit : ∀ i, ∃ C, SquareBound volume (trim U v i) C
  /-- Weak convergence on the physical time slab. -/
  weak : ∀ i, Weak (slab U) (fun n => trim U (u n) i) (trim U v i)
  /-- Spatial equicontinuity of the given velocities. -/
  translations : ∀ (i : Fin 3) (R δ : ℝ), 0 < R → 0 < δ → ∀ᶠ y in 𝓝 (0 : Vel), ∀ n,
    (∫ z, shift y (trim U (u n) i) z ^ 2 ∂box U R) ≤ δ

variable {U R C : ℝ} {u : ℕ → Field} {v : Field} {f : ST → ℝ}

/-- Volume restricted to the physical time interval and arbitrary position. -/
theorem slab_eq (U : ℝ) : slab U = volume.restrict {z : ST | z.1 ∈ Icc 0 U} := by
  rw [slab, Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  congr 1
  ext z
  simp

/-- The slab is a restriction of space-time volume. -/
theorem slab_le (U : ℝ) : slab U ≤ volume := by
  rw [slab_eq]
  exact Measure.restrict_le_self

/-- Almost every time of the slab lies in the prescribed interval. -/
theorem ae_time (U : ℝ) : ∀ᵐ z ∂slab U, z.1 ∈ Icc 0 U :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

/-- Exact identification of the restricted velocity on physical times. -/
theorem trim_eq (v : Field) (i : Fin 3) {z : ST} (ht : z.1 ∈ Icc 0 U) :
    trim U v i z = v z.1 z.2 i :=
  indicator_of_mem (s := {z : ST | z.1 ∈ Icc 0 U}) ht _

/-- Uniform bound on the squared velocity differences. -/
theorem VelocityData.difference (h : VelocityData U u v) (i : Fin 3) :
    ∃ C > (0:ℝ), ∀ n, SquareBound volume (discrepancy U (u n) v i) C := by
  obtain ⟨A,hA,ha⟩ := h.bounded
  obtain ⟨B,hb⟩ := h.limit i
  have hB := hb.nonneg
  exact ⟨2*(A+B), by positivity, fun n => (ha n i).sub hb⟩

/-- The velocity differences converge weakly to zero on the chosen slab. -/
theorem VelocityData.weak_difference (h : VelocityData U u v) (i : Fin 3) :
    Weak (slab U) (fun n => discrepancy U (u n) v i) 0 := by
  have hv := h.weak i
  refine ⟨fun n => (hv.seq n).sub hv.limit, MemLp.zero, fun ψ hψ => ?_⟩
  have hi (n) : Integrable (fun z => trim U (u n) i z * ψ z) (slab U) :=
    (hv.seq n).integrable_mul hψ
  have hj : Integrable (fun z => trim U v i z * ψ z) (slab U) := hv.limit.integrable_mul hψ
  simp only [discrepancy, sub_mul, integral_sub (hi _) hj, Pi.zero_apply, zero_mul, integral_zero]
  simpa using (hv.test ψ hψ).sub_const (∫ z, trim U v i z * ψ z ∂slab U)

/-- Strong continuity of translations for a single space-time field. -/
theorem shift_continuous (hf : MemLp f 2 volume) :
    Tendsto (fun y : Vel => ∫ z, shift y f z ^ 2) (𝓝 0) (𝓝 0) := by
  let d (y : Vel) : C(ST,ST) := ⟨fun z => (z.1,z.2+y), by fun_prop⟩
  have hd : Continuous d := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Vel × ST => (p.2.1,p.2.2 + p.1))
    fun_prop
  have hp : ∀ y, MeasurePreserving (d y) volume volume := spatial_preserving
  have hc : Continuous (fun y => Lp.compMeasurePreserving (d y) (hp y) (hf.toLp f)) :=
    continuous_const.compMeasurePreservingLp hd hp (by simp)
  have ht := (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto 0)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  refine ht.congr fun y => ?_
  rw [dist_eq_norm, Lp.toLp_compMeasurePreserving, Lp.toLp_compMeasurePreserving,
    ← MemLp.toLp_sub, square_norm]
  simp [d, shift]

/-- Spatial equicontinuity persists after subtracting the fixed weak limit. -/
theorem VelocityData.shift_small (h : VelocityData U u v) (i : Fin 3)
    (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 (0 : Vel), ∀ n,
      SquareBound (box U R) (shift y (discrepancy U (u n) v i)) δ := by
  obtain ⟨_,_,hu⟩ := h.bounded
  obtain ⟨_,hv⟩ := h.limit i
  have h₀ : 0 < δ / 4 := by positivity
  have hμ : box U R ≤ volume := by rw [box_eq]; exact Measure.restrict_le_self
  filter_upwards [h.translations i R (δ / 4) hR h₀,
    (shift_continuous hv.memLp).eventually (gt_mem_nhds h₀)] with y hy hy' n
  have hs := reduce (shift_bound (hu n i) y) hμ
  have hs' := shift_bound hv y
  have h₁ : SquareBound (box U R) (shift y (trim U (u n) i)) (δ / 4) :=
    ⟨hs.meas, hs.int, hy n⟩
  have h₂ : SquareBound volume (shift y (trim U v i)) (δ / 4) :=
    ⟨hs'.meas, hs'.int, hy'.le⟩
  have he : shift y (discrepancy U (u n) v i) = fun z =>
      shift y (trim U (u n) i) z - shift y (trim U v i) z := by
    funext z
    unfold shift discrepancy
    ring
  rw [he]
  exact (h₁.sub (reduce h₂ hμ)).widen (by linarith)

end BoltzmannBlowup.Fluid.LerayAveraging
