module

public import BoltzmannBlowup.Fluid.Uniqueness.Collision

/-!
# Order-zero estimates on the transported difference

Remark after `sec:conclude`. Each mild identity need only hold for almost
every trajectory at the specified terminal time. The flight shear is
volume preserving, and the signed source difference is integrable in
phase space after subtracting the common homogeneous part.
The main declarations are `mild_difference` and `transport_estimate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open BoltzmannBlowup.Fluid.Moments

namespace BoltzmannBlowup.Fluid.Uniqueness

variable {ε U : ℝ} {F G : Gas} {a b : ℝ → ℝ}

/-- The distance between the two trajectories in the phase L¹ space. -/
def distance (F G : Gas) (t : ℝ) := phaseNorm 0 (F t - G t)

/-- The time-dependent distance is nonnegative. -/
theorem distance_nonneg (F G : Gas) (t : ℝ) : 0 ≤ distance F G t :=
  phaseNorm_nonneg _ _

/-- Vanishing distance of admissible solutions is equivalent to equality
almost everywhere on this time slice. -/
theorem distance_zero (hf : Admissible ε U F) (hg : Admissible ε U G)
    {t : ℝ} (ht : t ∈ Icc 0 U) :
    distance F G t = 0 ↔ Same (F t) (G t) := by
  have hi := (hf.difference hg ht ht).integrable
  have he := integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ (phaseWeight_nonneg 0 (F t - G t))) hi
  refine he.trans ?_
  simp only [Same,Filter.EventuallyEq,Function.uncurry,phaseWeight_zero,
    Pi.sub_apply,Pi.zero_apply,abs_eq_zero,sub_eq_zero]

/-- Continuity of the phase distance from continuity of the fluctuations. -/
theorem distance_continuous (hf : Admissible ε U F) (hg : Admissible ε U G) :
    ContinuousOn (distance F G) (Icc 0 U) := by
  intro t ht
  have hh := (hf.continuous _ ht).add (hg.continuous _ ht)
  rw [zero_add] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hd := (hf.difference hf hs ht).sub (hg.difference hg hs ht)
  have h₁ := (hf.difference hg ht ht).add hd
  have h₂ := (hf.difference hg hs hs).sub hd
  rw [show F t - G t + (F s - F t - (G s - G t)) = F s - G s by abel] at h₁
  rw [show F s - G s - (F s - F t - (G s - G t)) = F t - G t by abel] at h₂
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  unfold distance
  constructor <;> linarith only [h₁.le,h₂.le]

/-- Extended measurable representative of the signed difference of collision sources. -/
def source (ε U : ℝ) (F G : Gas) : Gas :=
  Mild.signed ε (extend U F) - Mild.signed ε (extend U G)

/-- The chosen representative is jointly measurable. -/
theorem source_measurable (hf : Admissible ε U F) (hg : Admissible ε U G) :
    Joint (source ε U F G) :=
  ((hf.measurable.collide hf.measurable).scale _).sub
    ((hg.measurable.collide hg.measurable).scale _)

/-- On the closed slab the extension changes neither input. -/
theorem source_eq {t : ℝ} (ht : t ∈ Icc 0 U) (ε : ℝ) (F G : Gas) :
    source ε U F G t = Mild.signed ε F t - Mild.signed ε G t := by
  ext x v
  simp only [source, Mild.signed, Pi.sub_apply, extend_eq F ht, extend_eq G ht]

/-- Subtract the mild identities with the same initial value on almost
every trajectory. The exceptional set may depend on the time. -/
theorem mild_difference (hf : Admissible ε U F) (hg : Admissible ε U G)
    (h₀ : Same (F 0) (G 0)) {t : ℝ} (ht : t ∈ Icc 0 U) :
    ∀ᵐ z : Phase ∂volume.prod volume,
      (F t - G t) (freeX ε t z.1 z.2) z.2 =
        ∫ s in Icc 0 t, source ε U F G s (freeX ε s z.1 z.2) z.2 := by
  have hu := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  filter_upwards [hf.mild t ht,hg.mild t ht,hf.flight,hg.flight,h₀] with z hF hG hi hj hz
  change F 0 z.1 z.2 = G 0 z.1 z.2 at hz
  simp only [Pi.sub_apply,hF,hG,hz,add_sub_add_left_eq_sub]
  rw [← integral_sub (hi.mono_set hu) (hj.mono_set hu)]
  exact setIntegral_congr_fun measurableSet_Icc fun s hs => by rw [source_eq (hu hs)]; rfl

/-- A phase bound on the source difference gives the corresponding
integrated bound on the distance between the solutions. -/
theorem transport_estimate {k : ℝ → ℝ} (hf : Admissible ε U F) (hg : Admissible ε U G)
    (h₀ : Same (F 0) (G 0)) (hi : IntegrableOn k (Icc 0 U))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 U), Bound 0 (Mild.signed ε F s - Mild.signed ε G s) (k s))
    {t : ℝ} (ht : t ∈ Icc 0 U) :
    distance F G t ≤ ∫ s in Icc 0 t, k s := by
  have hu := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  let R := fun s y v => source ε U F G s (freeX ε s y v) v
  have hm : Joint R := (source_measurable hf hg).eval measurable_fst
    (by unfold freeX; fun_prop) measurable_snd.snd
  have he : ∀ᵐ s ∂volume.restrict (Icc 0 t), Bound 0 (R s) (k s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae_restrict_of_subset hu hb]
      with s hs h
    unfold R
    rw [source_eq (hu hs)]
    exact h.flight ε s
  have hA := Bound.average (F := R) hm (hi.mono_set hu) he
  have hD := ((hf.difference hg ht ht).flight ε t).measurable
  have hR : Bound 0 (fun y v => (F t - G t) (freeX ε t y v) v) (∫ s in Icc 0 t, k s) := by
    refine Bound.of_le hD hA.integrable ?_ hA.le
    filter_upwards [mild_difference hf hg h₀ ht] with z hz
    rw [phaseWeight_zero,phaseWeight_zero,hz]
  have hh := hR.flight ε (-t)
  simpa only [Mild.freeX_add,add_neg_cancel,Mild.freeX_zero,distance] using hh.le

end BoltzmannBlowup.Fluid.Uniqueness
