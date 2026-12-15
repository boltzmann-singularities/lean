module

public import BoltzmannBlowup.Torus.Regularity.JetNorm

/-!
# One step of the signed iteration in the weighted jet norms (§3.1)

In the moving frame `y = x + τ v` the signed map (`eq:signed`) is the
time-independent datum plus a time integral of the collision term at a
fixed phase point, and `W_*` is constant along the frame. Hence, given phase
regularity of the collision terms,

* the signed map is phase regular (`volterra_signedSlabMap_regular`), and
* the norm `N_k` of the difference of two signed maps at time `t` is at
  most the time integral of `N_k` of the difference of the collision terms
  (`volterra_step`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The shear `(x,v) ↦ (v,0)`. -/
private def shearCLM : (Vel × Vel) →L[ℝ] (Vel × Vel) :=
  (ContinuousLinearMap.snd ℝ Vel Vel).prod 0

private theorem shear_continuous (c : ℝ → ℝ) (hc : Continuous c) :
    Continuous (fun t => ContinuousLinearMap.id ℝ (Vel × Vel) + c t • shearCLM) :=
  continuous_const.add (hc.smul continuous_const)

private theorem shear_apply (a : ℝ) (z : Vel × Vel) :
    (ContinuousLinearMap.id ℝ (Vel × Vel) + a • shearCLM) z = (z.1 + a • z.2, z.2) := by
  refine Prod.ext ?_ ?_ <;> simp [shearCLM]

/-- The free part of the iteration in the moving frame does not depend on time. -/
private theorem datum_moving_contDiff (d : ℝ) :
    ContDiff ℝ 8 (fun w : Vel × Vel => datum d (w.1 - w.2) w.2) :=
  (datum_contDiff d).comp (f := fun w : Vel × Vel => (w.1 - w.2, w.2))
    ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd)

/-- The signed map preserves phase regularity once the collision term is
phase regular. -/
theorem volterra_signedSlabMap_regular {d : ℝ} {g : Gas} (hQ : PhaseRegular (collisionGas g)) :
    PhaseRegular (signedSlabMap d g) := by
  have h1 := frame_family_regular hQ
    (fun s => ContinuousLinearMap.id ℝ (Vel × Vel) + (-τ s) • shearCLM)
    (shear_continuous _ (by unfold τ; fun_prop))
  have h2 := (integral_family_regular h1).1
  have h3 := (FamilyRegular.const (N := 8) (datum_moving_contDiff d)).add h2
  have h4 := frame_family_regular h3
    (fun t => ContinuousLinearMap.id ℝ (Vel × Vel) + τ t • shearCLM)
    (shear_continuous _ (by unfold τ; fun_prop))
  refine h4.congr fun t ht => ?_
  funext z
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  simp only [shear_apply, signedSlabMap, ht2, ↓reduceIte, collisionGas, free]
  congr 1
  · congr 1
    unfold τ; module
  · refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    simp only [flight]
    congr 1
    unfold τ; module

/-- A phase-regular density is a phase-regular family in the moving frame. -/
private theorem volterra_frame_regular {h : Gas} (hh : PhaseRegular h) : FamilyRegular 8 (movingFrame h) := by
  have h1 := frame_family_regular hh
    (fun s => ContinuousLinearMap.id ℝ (Vel × Vel) + (-τ s) • shearCLM)
    (shear_continuous _ (by unfold τ; fun_prop))
  refine h1.congr fun t _ => ?_
  funext w
  simp only [shear_apply, movingFrame, neg_smul, ← sub_eq_add_neg]

/-- The difference of two phase-regular families is phase regular. -/
private theorem volterra_familyRegular_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {G G' : ℝ → E → ℝ} (hG : FamilyRegular N G) (hG' : FamilyRegular N G') :
    FamilyRegular N (fun t w => G t w - G' t w) := by
  refine ⟨fun t ht => (hG.1 t ht).sub (hG'.1 t ht), fun j hj => ?_⟩
  refine ((hG.2 j hj).sub (hG'.2 j hj)).congr fun p hp => ?_
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ N := by exact_mod_cast hj
  exact iteratedFDeriv_sub_apply ((hG.1 p.1 hp.1).contDiffAt.of_le hj')
    ((hG'.1 p.1 hp.1).contDiffAt.of_le hj')

/-- Time continuity of the derivatives of a phase-regular family at a fixed point. -/
private theorem family_deriv_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {G : ℝ → E → ℝ} (hG : FamilyRegular N G) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {j : ℕ} (hj : j ≤ N) (w : E) :
    ContinuousOn (fun s => iteratedFDeriv ℝ j (G s) w) (Icc 0 t) :=
  (hG.2 j hj).comp (f := fun s : ℝ => (s, w)) (continuous_id.prodMk continuous_const).continuousOn
    fun _ hs => ⟨⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩, mem_univ _⟩

/-- Time continuity of a phase-regular family at a fixed point. -/
private theorem family_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {G : ℝ → E → ℝ} (hG : FamilyRegular N G) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (w : E) :
    ContinuousOn (fun s => G s w) (Icc 0 t) := by
  have h := (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.comp_continuousOn
    (family_deriv_continuousOn hG ht (Nat.zero_le N) w)
  refine h.congr fun _ _ => ?_
  simp

/-- The free flight in the moving frame. -/
private theorem flight_frame (t s : ℝ) (w : Vel × Vel) :
    flight t s (w.1 - τ t • w.2) w.2 = w.1 - τ s • w.2 := by
  simp only [flight, τ]; module

/-- The time integral of the collision term along a line, in the moving frame. -/
private theorem line_integrableOn {f : Gas} (hQ : PhaseRegular (collisionGas f)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (w : Vel × Vel) :
    IntegrableOn (fun s => collisionRhs κ f s (flight t s (w.1 - τ t • w.2) w.2) w.2)
      (Icc 0 t) := by
  have h : IntegrableOn (fun s => movingFrame (collisionGas f) s w) (Icc 0 t) :=
    (family_continuousOn (volterra_frame_regular hQ) ht w).integrableOn_compact isCompact_Icc
  refine h.congr_fun (fun s _ => ?_) measurableSet_Icc
  simp only [movingFrame, collisionGas, flight_frame]

/-- One step of the signed iteration: in the moving frame `N_k` of the
difference of two signed maps at time `t` is bounded by the time integral
of `N_k` of the difference of the collision terms (`W_*` is transported). -/
theorem volterra_step {d : ℝ} {f g : Gas} (hf : PhaseRegular (collisionGas f))
    (hg : PhaseRegular (collisionGas g)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    volterraNorm k (signedSlabMap d f - signedSlabMap d g) t ≤
      ∫⁻ s in Icc 0 t, volterraNorm k (collisionGas f - collisionGas g) s := by
  set G := movingFrame (collisionGas f - collisionGas g) with hGdef
  have hG : FamilyRegular 8 G := volterra_familyRegular_sub (volterra_frame_regular hf)
    (volterra_frame_regular hg)
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  have hrep : movingFrame (signedSlabMap d f - signedSlabMap d g) t =
      fun w => ∫ s in Icc 0 t, G s w := by
    funext w
    simp only [movingFrame, Pi.sub_apply, signedSlabMap, ht2, ↓reduceIte]
    rw [add_sub_add_left_eq_sub, ← integral_sub (line_integrableOn hf ht w)
      (line_integrableOn hg ht w)]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    simp only [hGdef, movingFrame, Pi.sub_apply, collisionGas, flight_frame]
  refine volterra_norm_le fun j hj hj8 w => ?_
  have hder : iteratedFDeriv ℝ j (movingFrame (signedSlabMap d f - signedSlabMap d g) t) w =
      ∫ s in Icc 0 t, iteratedFDeriv ℝ j (G s) w := by
    rw [hrep]; exact (integral_family_regular hG).2 t ht j hj8 w
  set L := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => frameScale (D w.2)⁻¹)
  have hint : Integrable (fun s => iteratedFDeriv ℝ j (G s) w) (volume.restrict (Icc 0 t)) :=
    (family_deriv_continuousOn hG ht hj8 w).integrableOn_compact isCompact_Icc
  have hL : (∫ s in Icc 0 t, iteratedFDeriv ℝ j (G s) w).compContinuousLinearMap
      (fun _ => frameScale (D w.2)⁻¹) = ∫ s in Icc 0 t, L (iteratedFDeriv ℝ j (G s) w) := by
    rw [L.integral_comp_comm hint]; rfl
  have hW := Wstar_pos t (w.1 - τ t • w.2) w.2
  unfold volterraTerm
  rw [hder, hL]
  calc ENNReal.ofReal (‖∫ s in Icc 0 t, L (iteratedFDeriv ℝ j (G s) w)‖ /
        Wstar t (w.1 - τ t • w.2) w.2)
      = ENNReal.ofReal (Wstar t (w.1 - τ t • w.2) w.2)⁻¹ *
          ‖∫ s in Icc 0 t, L (iteratedFDeriv ℝ j (G s) w)‖ₑ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
    _ ≤ ENNReal.ofReal (Wstar t (w.1 - τ t • w.2) w.2)⁻¹ *
          ∫⁻ s in Icc 0 t, ‖L (iteratedFDeriv ℝ j (G s) w)‖ₑ := by
        gcongr; exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ s in Icc 0 t, ENNReal.ofReal (volterraTerm j (collisionGas f - collisionGas g) s w) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        unfold volterraTerm
        rw [volterra_Wstar_frame s t, div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_norm, mul_comm]
        rfl
    _ ≤ ∫⁻ s in Icc 0 t, volterraNorm k (collisionGas f - collisionGas g) s :=
        lintegral_mono fun s => volterra_term_le_norm hj hj8 _ _ _

end BoltzmannBlowup.Torus
