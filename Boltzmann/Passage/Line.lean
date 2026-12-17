module

public import Boltzmann.Passage.Convergence
public import Boltzmann.Data.Limit

/-!
# Classical evolution on each side of the focus

Away from time one, the joint majorant of §5 gives continuity of the
source along every free characteristic. The mild identity therefore
differentiates there, including the one-sided derivatives at 0 and 2.
The result is given in the original scattering variables as well as
in the Carleman parametrisation.

Section 5 (`sec:limit`). See `Passage.derivative_of_identity` and
`Passage.classical_of_identity`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Passage
open MeasureTheory Set Filter Topology

variable {p γ s t A M : ℝ} {N : Bool} {f : Gas}
    {F : ℕ → Gas} {n : ℕ → ℕ}

/-- Pointwise convergence of regularised sources at all ordinary slab
times, for a sequence bounded at phase orders zero through three. -/
theorem source_convergence (hp : Parameters p γ s N) (L : AngularLaw s N) (hA : 0 ≤ A)
    (hn : Tendsto n atTop atTop)
    (hF : ∀ i, Slice p A M t (F i)) (hf : Slice p A M t f)
    (hc : ∀ x v, Tendsto (fun i => F i t x v) atTop (𝓝 (f t x v))) (ht : t ≠ 1) (x v : Vel) :
    Tendsto (fun i => carleman (radialApprox γ (n i)) (L.μn (n i)) (F i t x) (F i t x) v)
      atTop (𝓝 (source γ L.μ f t x v)) := by
  have hδ := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have hp' : 0 ≤ p := by linarith [hp.p_gt]
  have hout {g : Gas} (h : Slice p A M t g) :
      Outside p (A * lineFactor |1 - t| (x - t • v) v) M v (g t x) := by
    simpa only [sub_add_cancel] using h.outside hp' hA hδ le_rfl (x - t • v) v
  exact tendsto_regularized hp L hn (Eventually.of_forall fun i => hout (hF i)) (hout hf) (hc x)

/-- The source is continuous along each line off the singular time.
Only continuity within the slab is required of the profiles. -/
theorem continuous_source_line (hp : Parameters p γ s N) (L : AngularLaw s N) (hA : 0 ≤ A)
    (hF : ∀ r ∈ Icc (0 : ℝ) 2, Slice p A M r f)
    (hc : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ))
    (y v : Vel) (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1) :
    ContinuousWithinAt (fun r => source γ L.μ f r (y + r • v) v) (Icc 0 2) t := by
  let δ := |1 - t| / 2
  have hpos := abs_pos.mpr (sub_ne_zero.mpr ht'.symm)
  have hδ : 0 < δ := half_pos hpos
  have hd : δ < |1 - t| := half_lt_self hpos
  have hp' : 0 ≤ p := by linarith [hp.p_gt]
  have he : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 2] t, δ < |1-r| :=
    (show Continuous (fun r : ℝ => |1 - r|) by fun_prop).continuousWithinAt.eventually
      (lt_mem_nhds hd)
  have hg : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 2] t,
      Outside p (A * lineFactor δ y v) M v (f r (y + r • v)) := by
    filter_upwards [self_mem_nhdsWithin, he] with r hr h
    exact (hF r hr).outside hp' hA hδ h.le y v
  have hv (w : Vel) : ContinuousOn (fun r => f r (y + r • v) w) (Icc (0 : ℝ) 2) :=
    hc.comp' (f := fun r : ℝ => (r,y + r • v,w)) (by fun_prop) fun _ hr => ⟨hr, mem_univ _⟩
  exact tendsto_collision (g := fun r => f r (y + r • v)) hp L hg
    ((hF t ht).outside hp' hA hδ hd.le y v) (fun w => hv w t ht)

/-- Differentiate the mild equation using only continuity within the slab
at the evaluation point. -/
theorem derivative_of_identity {Q : Gas} (h : CharacteristicIdentity f Q)
    {y v : Vel} (hi : IntegrableOn (fun r => Q r (y + r • v) v) (Ioo (0 : ℝ) 2))
    (ht : t ∈ Icc (0 : ℝ) 2)
    (hc : ContinuousWithinAt (fun r => Q r (y + r • v) v) (Icc 0 2) t) :
    HasDerivWithinAt (fun r => f r (y + r • v) v) (Q t (y + t • v) v) (Icc 0 2) t := by
  have : Fact (t ∈ Icc (0 : ℝ) 2) := ⟨ht⟩
  have hj : IntegrableOn (fun r => Q r (y + r • v) v) (Icc (0 : ℝ) 2) := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hm : StronglyMeasurableAtFilter (fun r => Q r (y + r • v) v) (𝓝[Icc 0 2] t) :=
    ⟨Icc 0 2, self_mem_nhdsWithin, hj.aestronglyMeasurable⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 2)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hj.mono_set (Icc_subset_Icc le_rfl ht.2))) hm hc
  exact (hd.const_add (f 0 y v)).congr_of_mem (h y v) ht

/-- Both parts of the pointwise equation with the physical scattering law. -/
theorem classical_of_identity (hp : Parameters p γ s N) (L : AngularLaw s N) (hA : 0 ≤ A)
    (hF : ∀ r ∈ Icc (0 : ℝ) 2, Slice p A M r f)
    (hc : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ))
    (hid : CharacteristicIdentity f (source γ L.μ f))
    (hi : ∀ y v, IntegrableOn (fun r => source γ L.μ f r (y + r • v) v) (Ioo (0 : ℝ) 2))
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1) (x v : Vel) :
    ClassicalAt γ L.μ f 2 t x v := by
  let y := x - t • v
  have he : y + t • v = x := sub_add_cancel _ _
  have hδ := abs_pos.mpr (sub_ne_zero.mpr ht'.symm)
  have h := (hF t ht).outside (by linarith [hp.p_gt]) hA hδ le_rfl y v
  rw [he] at h
  refine ⟨h.hasCollision hp L (mul_nonneg hA (lineFactor_pos _ _ _).le), ?_⟩
  have hd := derivative_of_identity hid (hi y v) ht
    (continuous_source_line hp L hA hF hc y v ht ht')
  rw [he] at hd
  refine hd.congr_of_mem (fun r _ => ?_) ht
  rw [show x + (r - t) • v = y + r • v by unfold y; module]

end Boltzmann.Passage
