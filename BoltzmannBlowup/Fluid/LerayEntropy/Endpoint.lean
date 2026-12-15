module

public import BoltzmannBlowup.Fluid.Spectral.Momentum
public import BoltzmannBlowup.Fluid.LerayAveraging.Testing

/-!
# Passing both endpoint terms in the momentum law

For Remark 4 of `sec:conclude`, the renormalized traces approximate
the velocity pairings uniformly in time. At the initial time we use
the prescribed weak convergence of the moments. At the final time
only a subsequence, allowed to depend on the spatial test, is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Dynamic

open Averaging LerayAveraging

open LerayFlight
open Pressure (D)

/-- Testing all three components of a vector field in space. -/
def pairingAt (W : Probe) (f : Vel → Vel) :=
  ∑ j, ∫ x, f x j * W j x

/-- Testing the corresponding three renormalized unknowns. -/
def normalizedAt (ε : ℝ) (F : Gas) (W : Probe) (t : ℝ) :=
  ∑ j, ∫ x, W j x * moment ε F (coord j) (t,x)

/-- Testing the convection and collision stress after the weak limit. -/
def testedFlux (h : Gas) (q : Rate) (W : Probe) (U : ℝ) :=
  ∑ j, ∑ i, ∫ z, Spectral.limitingFlux h q i j (D i (W j)) z ∂slab U

/-- Convergence of the initial velocities against static tests. -/
def Initial (e : ℕ → ℝ) (F : ℕ → Gas) (f : Vel → Vel) : Prop :=
  ∀ W : Probe, (∀ j, Korn.Kernel (W j)) →
    Tendsto (fun n => pairingAt W (velocity (fluct (e n) (F n)) 0)) atTop
      (𝓝 (pairingAt W f))

variable {U t C : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate}
    {W : Probe} {f : Vel → Vel} {p : ℕ → Scalar}

private theorem trace_error (hf : Family e F C) (hw : ∀ j, Korn.Kernel (W j))
    (ht : 0 ≤ t) :
    Tendsto (fun n => normalizedAt (e n) (F n) W t -
      pairingAt W (velocity (fluct (e n) (F n)) t)) atTop (𝓝 0) := by
  simp only [normalizedAt,pairingAt,← Finset.sum_sub_distrib]
  have he (j : Fin 3) : Tendsto (fun n =>
      (∫ x, W j x * moment (e n) (F n) (coord j) (t,x)) -
      ∫ x, velocity (fluct (e n) (F n)) t x j * W j x) atTop (𝓝 0) := by
    obtain ⟨δ,hd,hl⟩ :=
      (hf.balance zero_lt_one (W := coord j) (Or.inr ⟨j,rfl⟩) (hw j)).2.2.2
    exact squeeze_zero_norm (fun n => hl n t ht) hd
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => he j)

private theorem flux_balance (hf : Family e F C) (hw : ∀ j, Korn.Kernel (W j))
    (ht : 0 ≤ t) (n : ℕ) :
    normalizedAt (e n) (F n) W t - normalizedAt (e n) (F n) W 0 =
      ∑ j, ∫ z, Spectral.rawMomentum (e n) (F n) W j z ∂slab t := by
  rw [normalizedAt,normalizedAt,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (hf.balance (show 0 < t+1 by positivity) (W := coord j) (Or.inr ⟨j,rfl⟩)
    (hw j)).2.2.1 n 0 ⟨le_rfl,by positivity⟩ t ⟨ht,le_add_of_nonneg_right zero_le_one⟩ ht

private theorem flux_slice (hc : Convergence e F h q) (hf : Family e F C)
    (ha : Acoustic e p (fun n => velocity (fluct (e n) (F n)))) (hi : Initial e F f)
    (hw : ∀ j, Korn.Kernel (W j)) (hd : ∀ x, (∑ i, D i (W i) x) = 0)
    (hU : 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U),
      pairingAt W (velocity h t) - pairingAt W f = testedFlux h q W t := by
  obtain ⟨σ,hσ,he⟩ := hc.velocity_testing hf ha hU hw
  filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht ht'
  have h₀ : Tendsto (fun n => normalizedAt (e n) (F n) W 0) atTop (𝓝 (pairingAt W f)) := by
    simpa only [zero_add,sub_add_cancel] using (trace_error hf hw le_rfl).add (hi W hw)
  have h₁ : Tendsto (fun n => normalizedAt (e (σ n)) (F (σ n)) W t) atTop
      (𝓝 (pairingAt W (velocity h t))) := by
    have hu : Tendsto
        (fun n => pairingAt W (velocity (fluct (e (σ n)) (F (σ n))) t)) atTop
        (𝓝 (pairingAt W (velocity h t))) := ht
    simpa only [Function.comp_apply,zero_add,sub_add_cancel] using
      ((trace_error hf hw ht'.1).comp hσ).add hu
  exact tendsto_nhds_unique ((h₁.sub (h₀.comp hσ)).congr (fun n =>
    flux_balance hf hw ht'.1 (σ n))) ((hc.momentum_rate hf ha ht'.1 hw hd).comp hσ)

/-- The limit of the momentum equation, before substituting the stress law. -/
theorem flux_identity (hc : Convergence e F h q) (hf : Family e F C)
    (ha : Acoustic e p (fun n => velocity (fluct (e n) (F n)))) (hi : Initial e F f)
    (hw : ∀ j, Korn.Kernel (W j)) (hd : ∀ x, (∑ i, D i (W i) x) = 0) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      pairingAt W (velocity h t) - pairingAt W f = testedFlux h q W t := by
  have ha' (n : ℕ) := (ae_restrict_iff' measurableSet_Icc).mp
    (flux_slice hc hf ha hi hw hd (show 0 ≤ (n:ℝ) by positivity))
  refine (ae_restrict_iff' measurableSet_Ici).mpr ?_
  filter_upwards [ae_all_iff.mpr ha'] with t ht ht'
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact ht n ⟨ht',hn⟩

end BoltzmannBlowup.Fluid.LerayEntropy.Dynamic
