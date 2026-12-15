module

public import BoltzmannBlowup.Fluid.Current.TraceMeasurable
public import BoltzmannBlowup.Fluid.Hydro.Space
public import BoltzmannBlowup.Fluid.LerayAveraging.Harmonic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Completeness of spatial tests for weak traces

For the Leray limit of Remark 4 in `sec:conclude`, the closed space
of tests with continuous time pairings contains both gradients and
solenoidal tests. Its orthogonal complement vanishes by smoothing
against arbitrary reflected test functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy.Trace

open LerayAveraging LerayFlight
open Pressure (D)

variable {a b : Vel → Vel} {W : Probe} {φ : Potential}

/-- L² class of a vector field, set to zero outside its natural domain. -/
def classOf (a : Vel → Vel) : H := by
  classical
  exact if h : MemLp a 2 volume then h.toLp a else 0

/-- On its domain this L² class represents the given field. -/
theorem class_eq (ha : MemLp a 2 volume) : ⇑(classOf a) =ᵐ[volume] a := by
  rw [classOf,dite_eq_left ha]
  exact ha.coeFn_toLp

/-- Passing a Hilbert representative back to its class gives the same vector. -/
theorem class_self (v : H) : classOf (⇑v) = v :=
  Lp.ext (class_eq (Lp.memLp v))

/-- Equality of representatives gives equality of L² vectors. -/
theorem class_congr (ha : MemLp a 2 volume) (he : b =ᵐ[volume] a) :
    classOf b = classOf a := by
  exact Lp.ext ((class_eq (ha.ae_eq he.symm)).trans (he.trans (class_eq ha).symm))

/-- Pairing in the Hilbert space, in terms of representatives. -/
theorem inner_class (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    ⟪classOf a,classOf b⟫ = ∫ x, ⟪a x,b x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [class_eq ha,class_eq hb] with x hx hy
  rw [hx,hy]

/-- Squared norm of the Hilbert vector. -/
theorem class_norm (ha : MemLp a 2 volume) :
    ‖classOf a‖^2 = ∫ x, ‖a x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_class ha ha]
  simp only [real_inner_self_eq_norm_sq]

/-- Reassemble the three components of a probe. -/
def pack (W : Probe) (x : Vel) : Vel := WithLp.toLp 2 fun i => W i x

/-- A smooth compact probe gives a square-integrable vector field. -/
theorem pack_mem (hW : ∀ i, Korn.Kernel (W i)) : MemLp (pack W) 2 volume :=
  memLp_piLp_iff.mpr fun i => (show Good (W i) from
    ⟨(hW i).smooth,(hW i).compact⟩).sq.memLp

/-- The scalar equations are the Hilbert pairings with packed probes. -/
theorem inner_pack (ha : MemLp a 2 volume) (hW : ∀ i, Korn.Kernel (W i)) :
    ⟪classOf a,classOf (pack W)⟫ = ∑ i, ∫ x, a x i * W i x := by
  rw [inner_class ha (pack_mem hW)]
  simp only [PiLp.inner_apply,Real.inner_apply,pack]
  exact integral_finsetSum _ (fun i _ => (memLp_piLp_iff.mp ha i).integrable_mul
    (memLp_piLp_iff.mp (pack_mem hW) i))

private theorem harmonic {z : H}
    (hs : Annihilates (fun i x => z x i))
    (hd : ∀ φ, Korn.Kernel φ → (∑ i, ∫ x, z x i * D i φ x) = 0) :
    z = 0 := by
  let G : Probe := fun i x => z x i
  have hG (i) : MemLp (G i) 2 volume := memLp_piLp_iff.mp (Lp.memLp z) i
  have hz (i) : ∀ᵐ x ∂volume, G i x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hG i).locallyIntegrable (by norm_num))
    intro k hk hc
    have hr := reflected_good (show Korn.Kernel k from ⟨hk,hc⟩) 0
    have hR : Korn.Kernel (reflected k 0) := ⟨hr.1,hr.2⟩
    have he (y) : spatialPair G (gradient (reflected k 0) y) = 0 := by
      have hh := reflected_good hR y
      exact hd _ ⟨hh.1,hh.2⟩
    have hh := congrFun (smoothed_zero hR hG hs he i) 0
    simpa only [Korn.blend,reflected,zero_sub,neg_neg,Pi.zero_apply,
      smul_eq_mul,mul_comm] using hh
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hz,Lp.coeFn_zero Vel 2 (volume : Measure Vel)] with x hx he
  rw [he]
  exact PiLp.ext hx

/-- Gradients and solenoidal tests together suffice in a closed subspace of spatial L². -/
theorem total {S : Submodule ℝ H} (hc : IsClosed (S : Set H))
    (hs : ∀ W : Probe, (∀ i, Korn.Kernel (W i)) →
      (∀ x, (∑ i, D i (W i) x) = 0) → classOf (pack W) ∈ S)
    (hd : ∀ φ, Korn.Kernel φ → classOf (pack (fun i => D i φ)) ∈ S) :
    S = ⊤ := by
  have : CompleteSpace S := hc.completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  have hw (W : Probe) (hg : ∀ i, Korn.Kernel (W i)) (h : classOf (pack W) ∈ S) :
      (∑ i, ∫ x, z x i * W i x) = 0 := by
    rw [← inner_pack (Lp.memLp z) hg,class_self]
    exact (S.mem_orthogonal' z).mp hz _ h
  refine harmonic (fun W hW h => ?_) (fun φ hφ => hw _ hφ.derivative (hd _ hφ))
  have hg (i) : Korn.Kernel (W i) := ⟨(hW i).1,(hW i).2⟩
  exact hw _ hg (hs W hg fun x => by
    simpa only [divergence,Finset.sum_apply,Pi.zero_apply] using congrFun h x)

end BoltzmannBlowup.Fluid.LerayEntropy.Trace
