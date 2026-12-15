module

public import BoltzmannBlowup.Fluid.BalanceLimit.Production

/-!
# Strong convergence of the renormalised collision source

For Remark 4 (`sec:conclude`), the entropy production estimate controls
the large-ratio part of the collision integrand. Its mass remainder is
in turn bounded by a small multiple of the integrated entropy plus a
constant. On compact phase sets both small terms have uniform integral
bounds.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global.Passage

variable {ε U η : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}
  {Γ γ : ℝ → ℝ}

private theorem column_ae (ha : Approximation ε f a F) (hU : 0 ≤ U) (i : ℕ) :
    ∀ᵐ p ∂Renormalized.slab 0 U, Integrable (fun v => density (F i) p.1 (p.2.1,v)) := by
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc 0 U))
    (volume : Measure Vel) (volume : Measure Vel)
  have hi := (hp.integrable_comp_of_integrable ((slab_budget ha hU).terms i)).prod_right_ae
  exact hp.symm.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hi)

private theorem mass_estimate (ha : Approximation ε f a F) (hU : 0 ≤ U)
    (hη : 0 < η) (i : ℕ) :
    ∀ᵐ p ∂Renormalized.slab 0 U, rho (F i) p.1 p.2.1 ≤
      η * column (F i) p.1 p.2.1 + η * Real.exp η⁻¹ := by
  filter_upwards [slab_time U,column_ae ha hU i] with p ht hi
  have hm := ((ha.solution i).collision_integrable ht.1 p.2.1).1
  refine (integral_mono hm ((hi.const_mul η).add (integrable_M.const_mul (η*Real.exp η⁻¹)))
    (fun v => Renormalized.density_dom v
      ((ha.solution i).positive _ ht.1 p.2.1 v).le hη)).trans_eq ?_
  rw [integral_add' (hi.const_mul η) (integrable_M.const_mul _),integral_const_mul,
    integral_const_mul,integral_M,mul_one]
  rfl

/-- An arbitrarily small multiple of partial production and entropy
suffices for a pointwise bound up to a fixed constant. -/
theorem source_majorant (ha : Approximation ε f a F) (hU : 0 ≤ U)
    (hn : Renormalized.Normalizer Γ γ) (hη : 0 < η) :
    ∃ B : ℝ, ∀ i, ∀ᵐ p ∂Renormalized.slab 0 U,
      |Capped.normalizedSource (a i) γ (F i) p.1 p.2| ≤
        B + η * (cost (a i) (F i) p + column (F i) p.1 p.2.1) := by
  obtain ⟨C,hC,hc⟩ := hn.multiplier
  obtain ⟨D,hD,hd⟩ := Renormalized.source_bound hC hη
  let r := η/D
  have hr : 0 < r := div_pos hη hD
  refine ⟨D * (r * Real.exp r⁻¹),fun i => ?_⟩
  obtain ⟨A,hA⟩ := (ha.solution i).slab hU
  filter_upwards [slab_time U,cost_ae ha hU i,mass_estimate ha hU hr i] with p ht hp hm
  have h := hA.slice p.1 ht p.2.1
  have hk := (ha.solution i).factor_bounds ht.1 p.2.1
  have hq := (Capped.mixed_gain h.pos.le h.meas h.integrable h.nonneg h.upper p.2.2).integrable
    h.meas h.meas
  have hb := hd ((ha.solution i).positive p.1 ht.1 p.2.1) h.integrable hq hp
    ⟨hk.1.le,hk.2⟩ (hc p.2.2 _ (h.nonneg p.2.2))
  rw [Capped.normalizedSource,Renormalized.source,← mul_assoc,cost_eq]
  refine hb.trans ?_
  change _ + D * rho (F i) p.1 p.2.1 ≤ _
  have he : D * r = η := mul_div_cancel₀ _ hD.ne'
  have he' := mul_le_mul_of_nonneg_left hm hD.le
  rw [mul_add,← mul_assoc D r (column _ _ _),he] at he'
  linarith only [he']

/-- Strong local convergence of the renormalised collision response. -/
theorem source (ha : Approximation ε f a F) (hl : Limit f F G) (hc : CollisionLimit F G)
    (hU : 0 ≤ U) (hn : Renormalized.Normalizer Γ γ) (K : Set Phase) (hK : IsCompact K) :
    Strong (localSlab U K)
      (fun i => Function.uncurry (Capped.normalizedSource (a i) γ (F i)))
      (Function.uncurry (Renormalized.source γ G)) := by
  have hb := ((cost_budget ha hU).mono (local_le U K)).add (column_budget ha hU hK)
  refine hb.strong (fun i => ((ha.solution i).normalizedSource_integrable
    (ha.spatial i) hU hn).aestronglyMeasurable.mono_measure (local_le U K))
    (ae_mono (local_le U K) (source_ae ha hl hc hU hn)) ?_
  intro η hη
  obtain ⟨B,hh⟩ := source_majorant ha hU hn hη
  have : IsFiniteMeasure ((volume.prod volume).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact ⟨fun _ => B,integrable_const B,fun i => ae_mono (local_le U K) (hh i)⟩

end BoltzmannBlowup.Fluid.Global.Passage
