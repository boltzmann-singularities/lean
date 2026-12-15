module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Density
public import BoltzmannBlowup.Conservation.Transport

/-!
# The free transport group on spatial H²

For §2 (`sec:regular`, `eq:approx`), `transport` is a linear isometry on
the Hilbert product, jointly continuous in time and the input. It preserves
the weak derivative identities by transporting their test functions in
the opposite direction. `Represents.transport` identifies its value with
the prescribed representative along free characteristics.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- Pullback by the phase shear of slope `a`. In the Boltzmann scaling the
solution of the free equation uses `a = -t / ε`. -/
def shear (a : ℝ) (z : Phase) : Phase := (z.1 + a • z.2,z.2)

/-- Shear by the sum of two parameters. -/
theorem shear_add (a b : ℝ) (z : Phase) : shear b (shear a z) = shear (a+b) z := by
  simp [shear,add_smul,add_assoc]

/-- Zero time acts trivially. -/
theorem shear_zero : shear 0 = id := by funext z; simp [shear]

/-- Free transport preserves phase volume. -/
theorem shear_volume (a : ℝ) : MeasurePreserving (shear a) phaseVolume phaseVolume :=
  measurePreserving_flight_shear a

/-- The linear transport isometry on the ambient Hilbert product. -/
def transport (a : ℝ) : Data →ₗᵢ[ℝ] Data where
  toFun U := WithLp.toLp 2 fun l => Lp.compMeasurePreservingₗᵢ ℝ (shear a) (shear_volume a) (U l)
  map_add' U V := PiLp.ext fun l =>
    map_add (Lp.compMeasurePreservingₗᵢ ℝ (shear a) (shear_volume a)) (U l) (V l)
  map_smul' c U := PiLp.ext fun l =>
    map_smul (Lp.compMeasurePreservingₗᵢ ℝ (shear a) (shear_volume a)) c (U l)
  norm_map' U := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun l _ =>
      congrArg (· ^ (2:ℕ)) (Lp.norm_compMeasurePreserving (U l) (shear_volume a))

/-- The transported entries are given by the phase shear, almost everywhere. -/
theorem transport_ae (a : ℝ) (U : Data) (l : Index) :
    transport a U l =ᵐ[phaseVolume] U l ∘ shear a :=
  Lp.coeFn_compMeasurePreserving (U l) (shear_volume a)

/-- Zero-time transport is the identity. -/
theorem transport_zero (U : Data) : transport 0 U = U := by
  refine PiLp.ext fun l => Lp.ext ?_
  simpa only [shear_zero,Function.comp_id] using transport_ae 0 U l

/-- The group law on the ambient Hilbert product. -/
theorem transport_add (a b : ℝ) (U : Data) :
    transport a (transport b U) = transport (a+b) U := by
  refine PiLp.ext fun l => Lp.ext ?_
  refine ((transport_ae _ _ _).trans
    ((shear_volume a).quasiMeasurePreserving.ae_eq_comp (transport_ae b U l))).trans ?_
  simpa only [Function.comp_def,shear_add] using (transport_ae (a+b) U l).symm

/-- Joint strong continuity of the transport group. -/
theorem transport_continuous : Continuous (fun p : ℝ × Data => transport p.1 p.2) := by
  let σ : ℝ × Data → C(Phase,Phase) := fun p => ⟨shear p.1,by unfold shear; fun_prop⟩
  have hc : Continuous σ := ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous (fun p : (ℝ × Data) × Phase => shear p.1.1 p.2) by unfold shear; fun_prop)
  have hm (p : ℝ × Data) : MeasurePreserving (σ p) phaseVolume phaseVolume := shear_volume p.1
  let G : ℝ × Data → Index → Lp ℝ 2 phaseVolume :=
    fun p l => Lp.compMeasurePreserving (σ p) (hm p) (p.2 l)
  have hg : Continuous G := by
    refine continuous_pi fun l => ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Index => Lp ℝ 2 phaseVolume) l).comp
      continuous_snd).compMeasurePreservingLp hc hm (by norm_num)
  exact (PiLp.continuous_toLp 2 (fun _ : Index => Lp ℝ 2 phaseVolume)).comp hg

variable {φ f : Phase → ℝ} {U : Data}

/-- Phase-space tests are preserved by transport. -/
theorem Probe.shear (hp : Probe φ) (a : ℝ) : Probe (φ ∘ H2.shear a) := by
  refine ⟨hp.smooth.comp (by unfold H2.shear; fun_prop),?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (hp.compact.isCompact.image (show Continuous (H2.shear (-a)) by unfold H2.shear; fun_prop))
    (fun z hz => ?_)
  exact ⟨H2.shear a z,subset_closure (show H2.shear a z ∈ Function.support φ from hz),
    by rw [shear_add,add_neg_cancel,shear_zero]; rfl⟩

/-- Spatial derivatives of tests commute with free transport. -/
theorem Probe.shear_slot (hp : Probe φ) (a : ℝ) (l : List Idx) :
    slot l (φ ∘ H2.shear a) = slot l φ ∘ H2.shear a := by
  funext z
  simpa only [H2.shear,slot,Function.comp_def,sub_neg_eq_add] using
    congrFun (translated_derivative (hp.spatial z.2) (-(a • z.2)) l) z.1

private theorem transport_pair (a : ℝ) (U : Data) (l : Index) (φ : Phase → ℝ) :
    (∫ z, transport a U l z * φ z ∂phaseVolume) =
      ∫ z, U l z * φ (shear (-a) z) ∂phaseVolume := by
  rw [← integral_flight_shear a (fun z => U l z * φ (shear (-a) z))]
  refine integral_congr_ae ((transport_ae a U l).mono fun z hz => ?_)
  change transport a U l z * φ z = U l (shear a z) * φ (shear (-a) (shear a z))
  rw [hz,shear_add,add_neg_cancel,shear_zero]
  rfl

/-- Preservation of the weak derivative equations. -/
theorem WeakData.transport (hu : WeakData U) (a : ℝ) : WeakData (H2.transport a U) := by
  intro i l hl hi φ hp
  have he := hu hl hi (hp.shear (-a))
  rw [hp.shear_slot] at he
  rw [transport_pair,transport_pair]
  exact he

/-- Transport in the H² graph is the actual spatial shift of a phase-space
representative and preserves its graph norm. -/
theorem Represents.transport (hf : Represents f U) (a : ℝ) :
    Represents (f ∘ shear a) (H2.transport a U) ∧ ‖H2.transport a U‖ = ‖U‖ :=
  ⟨represents_iff.mpr ⟨hf.measurable.comp (shear_volume a).measurable,
    (transport_ae a U base).trans ((shear_volume a).quasiMeasurePreserving.ae_eq_comp hf.base_eq),
    WeakData.transport hf.weakData a⟩,(H2.transport a).norm_map U⟩

end BoltzmannBlowup.Fluid.H2
