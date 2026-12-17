module

public import Landau.Data.EntropyDissipation
public import Landau.Conservation.Entropy

/-!
# Entropy identity through the focusing time

Section 4.1 of Theorem 1 (`theo:main`). The moving entropy derivative,
after the volume-preserving shear, is exactly the collision integral
tested against 1 + log f. We use the local symmetrised identity at each
x, recover absolute integrability of the pair production on (x,v,w), and
pass to the trace in the time integral. The main result is
`Controlled.entropyIdentity`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace Landau

namespace Controlled

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- The sheared entropy derivative is the negative local dissipation
after the velocity integration. -/
theorem integral_entropyDeriv_velocity (ht : t ∈ Ico (0:ℝ) 1) (x : Vel) :
    (∫ v, entropyDeriv ε ε g t (x + (1-t) • v, v)) =
      -localDissipation (physical ε g t x) := by
  have h := (hg.entropySlice ht x).collision_entropy
  simp only [collision_physical (hg.smooth _ ht)] at h
  exact h

/-- The entropy derivative remains integrable in the laboratory variables. -/
theorem integrable_entropyDeriv_physical (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (fun z : Phase => entropyDeriv ε ε g t (z.1 + (1-t) • z.2, z.2))
      (volume.prod volume) :=
  (measurePreserving_flight_shear (1-t)).integrable_comp_of_integrable
    (hg.integrable_entropyDeriv hg.pos ht)

/-- The velocity pair dissipation has a finite spatial integral. -/
theorem integrable_localDissipation (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (fun x => localDissipation (physical ε g t x)) := by
  refine (hg.integrable_entropyDeriv_physical ht).integral_prod_left.neg.congr
    (.of_forall fun x => ?_)
  exact (congrArg Neg.neg (hg.integral_entropyDeriv_velocity ht x)).trans (neg_neg _)

/-- The full integral in position and both velocities converges absolutely. -/
theorem integrable_entropyPair (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (fun z : Vel × Vel × Vel => entropyPair (physical ε g t z.1) z.2)
      (volume.prod (volume.prod volume)) :=
  integrable_triple_of_local (h := physical ε g t) (fun x v => (hg.positive ht x v).le)
    (hg.measurable_entropyPair ht) (fun x => (hg.entropySlice ht x).integrable_pair)
    (hg.integrable_localDissipation ht)

/-- Identification of the global entropy derivative with the negative
symmetrised entropy production. -/
theorem integral_entropyDeriv_eq (ht : t ∈ Ico (0:ℝ) 1) :
    (∫ q, entropyDeriv ε ε g t q ∂volume.prod volume) =
      -dissipationAt (physical ε g) t := by
  rw [← integral_flight_shear (1-t) (entropyDeriv ε ε g t),
    integral_prod _ (hg.integrable_entropyDeriv_physical ht)]
  simp only [hg.integral_entropyDeriv_velocity ht, integral_neg]
  rfl

/-- The differential form of the entropy identity, including the initial right derivative. -/
theorem entropy_derivative (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (entropyAt (physical ε g)) (-dissipationAt (physical ε g) t) (Ico 0 1) t :=
  (hg.entropy_hasDerivWithinAt ht).congr_deriv (hg.integral_entropyDeriv_eq ht)

/-- The upper bound in the entropy identity is uniform in the amplitude. -/
theorem dissipation_bound (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ dissipationAt (physical ε g) t ∧
    dissipationAt (physical ε g) t ≤
      dissipationConst C * ε ^ 2 * Lambda (1-t) ^ (1 / 4 : ℝ) := by
  have hn : 0 ≤ dissipationAt (physical ε g) t :=
    dissipation_nonneg (F := fun z : Phase => physical ε g t z.1 z.2)
      (fun z => (hg.positive ht z.1 z.2).le)
  have he := hg.integral_entropyDeriv_le ht
  rw [hg.integral_entropyDeriv_eq ht, abs_neg, abs_of_nonneg hn] at he
  exact ⟨hn, he⟩

/-- The whole production rate is integrable up to time one. -/
theorem intervalIntegrable_dissipation :
    IntervalIntegrable (dissipationAt (physical ε g)) volume 0 1 := by
  refine intervalIntegrable_of_entropy_rate
    (mul_nonneg (dissipationConst_pos hg).le (sq_nonneg ε)) (fun _ ht => hg.entropy_derivative ht)
    (fun t ht => ?_)
  rw [abs_of_nonneg (hg.dissipation_bound ht).1]
  exact (hg.dissipation_bound ht).2

/-- Section 4.1. The integrated entropy identity through the focusing time
with the quantitative bound in Theorem 1. -/
theorem entropyIdentity :
    EntropyIdentity ε (dissipationConst C) (physical ε g) (focusTrace ε g) := by
  have hi := hg.intervalIntegrable_dissipation
  have hd := fun t (ht : t ∈ Ico (0:ℝ) 1) => hg.entropy_derivative ht
  exact {
    flux := hg.entropy_flux
    finite := hg.entropy_trace.1
    limit := hg.entropy_trace.2
    pairs := fun _ ht => hg.integrable_entropyPair ht
    bound := fun _ ht => hg.dissipation_bound ht
    derivative := hd
    integrable := hi
    total := integral_le_of_entropy_rate (mul_nonneg (dissipationConst_pos hg).le (sq_nonneg ε))
      hi (fun _ ht => (hg.dissipation_bound ht).2)
    balance := fun _ ht => entropy_balance_before hd hi ht
    endpoint := entropy_balance_endpoint hd hi hg.entropy_trace.2
  }

end Controlled

namespace EntropyIdentity

variable {ε A : ℝ} {f : Gas} {F : Phase → ℝ} (h : EntropyIdentity ε A f F)
include h

/-- Entropy is nonincreasing throughout the regular time interval. -/
theorem antitone : AntitoneOn (entropyAt f) (Ico (0:ℝ) 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
    (f' := fun t => -dissipationAt f t) (fun t ht => (h.derivative t ht).continuousWithinAt)
    (fun t ht => (h.derivative t (interior_subset ht)).mono interior_subset) ?_
  exact fun t ht => neg_nonpos.mpr (h.bound t (interior_subset ht)).1

/-- The trace realises the limiting lower bound on physical entropy. -/
theorem trace_le {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : entropy F ≤ entropyAt f t := by
  refine le_of_tendsto h.limit ?_
  filter_upwards [Ico_mem_nhdsLT ht.2] with r hr
  exact h.antitone ht ⟨ht.1.trans hr.1, hr.2⟩ hr.1

end EntropyIdentity
end Landau
