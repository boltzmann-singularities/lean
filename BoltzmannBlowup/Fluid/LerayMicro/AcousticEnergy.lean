module

public import BoltzmannBlowup.Fluid.LerayMicro.Source
public import BoltzmannBlowup.Fluid.LerayEntropy.DynamicBound

/-!
# Acoustic energy on every time slice

For Remark 4 (`sec:conclude`), the pressure and momentum are
velocity projections of the square-root fluctuation. Their
uniform-in-time L² bounds follow by testing in the velocity variable
with normalised Gaussian modes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Endpoint

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy Source

/-- The linearised velocity moment, evaluated on a time slice. -/
def linear (W : Vel → ℝ) (H : Gas) (t : ℝ) (x : Vel) :=
  ∫ v, 2 * sqrtM v * H t x v * W v

variable {W : Vel → ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {C U : ℝ}

/-- The pressure and velocity pairings have measurable representatives
on each time slab. -/
theorem linear_meas (h : LerayEntropy.Family e F C) (hw : Function.HasTemperateGrowth W)
    (n : ℕ) (hU : 0 ≤ U) :
    AEStronglyMeasurable (Function.uncurry (linear W (fluct (e n) (F n)))) (slab U) := by
  let H := fluct (e n) (extend U (F n))
  have hh : Measurable (field H) := (control_extend h n hU).meas
  have hm : Measurable (fun p : ST × Vel => 2 * sqrtM p.2 * field H p * W p.2) :=
    (((continuous_sqrtM.measurable.comp measurable_snd).const_mul 2).mul hh).mul
      (hw.1.continuous.measurable.comp measurable_snd)
  refine (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr ?_
  have ht : ∀ᵐ z ∂slab U, z.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with z hz
  simp only [Function.uncurry,linear,field,H,fluct,extend_eq _ hz]

/-- The energy bound for one moment, with a constant uniform in
time and in the Knudsen number. -/
theorem linear_energy (h : LerayEntropy.Family e F C) (hw : Function.HasTemperateGrowth W) :
    ∃ B > (0:ℝ), ∀ n t, 0 ≤ t →
      SquareBound volume (linear W (fluct (e n) (F n)) t) B := by
  let r := 1 + ∫ v, weight W v
  have hr : 0 < r := add_pos_of_pos_of_nonneg zero_lt_one (observed_root hw).nonneg
  have hb : r⁻¹ ^ 2 * (∫ v, weight W v) ≤ 1 := by
    field_simp
    unfold r
    linarith only [sq_nonneg (∫ v, weight W v), (observed_root hw).nonneg]
  have ht := ((observed_root hw).scale r⁻¹).widen hb
  let B := (2*r)^2 * C
  have hB : B ≤ |B|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨|B|+1,by positivity,fun n t hu => ?_⟩
  have he := ((ht.project (h.fluct_slice n hu)).scale (2*r)).widen hB
  convert he using 1
  funext x
  rw [linear,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun v => by
    simp only [Function.uncurry]
    field_simp)

end BoltzmannBlowup.Fluid.LerayMicro.Endpoint

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy Averaging LerayAveraging LerayMicro.Endpoint

variable {e : ℕ → ℝ} {F : ℕ → Gas} {C : ℝ}

/-- Joint measurability on every slab and a common bound for pressure
and momentum on every time slice, as used in the acoustic system. -/
theorem Family.acoustic_energy (h : Family e F C) :
    (∀ n U, 0 ≤ U → AEStronglyMeasurable
      (Function.uncurry (Dynamic.pressure (fluct (e n) (F n)))) (slab U)) ∧
    (∀ n i U, 0 ≤ U → AEStronglyMeasurable
      (fun z : ℝ × Vel => velocity (fluct (e n) (F n)) z.1 z.2 i) (slab U)) ∧
    ∃ K > (0:ℝ), ∀ n t, 0 ≤ t →
      SquareBound volume (Dynamic.pressure (fluct (e n) (F n)) t) K ∧
      ∀ i, SquareBound volume (fun x => velocity (fluct (e n) (F n)) t x i) K := by
  have hp : Function.HasTemperateGrowth Dynamic.energy := Spectral.CollisionMode.pressure.growth
  have hv (i) : Function.HasTemperateGrowth (Dynamic.coord i) :=
    (Spectral.CollisionMode.coord i).growth
  refine ⟨fun n _ hU => linear_meas h hp n hU,fun n i _ hU => linear_meas h (hv i) n hU,?_⟩
  obtain ⟨P,hP,hp'⟩ := linear_energy h hp
  choose B hB hb using fun i => linear_energy h (hv i)
  have h₁ : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
  refine ⟨P + ∑ i, B i,add_pos_of_pos_of_nonneg hP h₁,fun n t ht => ?_⟩
  refine ⟨(hp' n t ht).widen (le_add_of_nonneg_right h₁),fun i => ?_⟩
  exact (hb i n t ht).widen ((Finset.single_le_sum (f := B) (fun j _ => (hB j).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left hP.le))

end BoltzmannBlowup.Fluid.LerayEntropy
