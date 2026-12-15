module

public import BoltzmannBlowup.Fluid.LerayMicro.Balance
public import BoltzmannBlowup.Fluid.LerayFlight.Pairing
public import BoltzmannBlowup.Fluid.Spectral.Limit

/-!
# Uniform control of sources against fixed static tests

For the acoustic argument in Remark 4 (`sec:conclude`) we require a
time-integrable majorant with uniformly bounded integral over a fixed
time horizon. It is enough to control the spatial integral of each
source term against a bounded test of compact support.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Acoustic

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic LerayFlight MomentBalance
open Pressure (D)

/-- An L¹ bound uniform in the index on a time slab. -/
structure Uniform (U : ℝ) (f : ℕ → ST → ℝ) : Prop where
  /-- Integrability on the full slab. -/
  int : ∀ n, Integrable (f n) (slab U)
  /-- The absolute integrals are bounded. -/
  bound : ∃ B, ∀ n, (∫ z, |f n z| ∂slab U) ≤ B

/-- Corresponding local estimate on every fixed spatial ball. -/
def OnBoxes (U : ℝ) (f : ℕ → ST → ℝ) : Prop :=
  ∀ R > (0:ℝ), ∃ B > (0:ℝ), ∀ n, Integrable (f n) (box U R) ∧
    (∫ z, |f n z| ∂box U R) ≤ B

variable {U C : ℝ} {f g : ℕ → ST → ℝ} {ψ W : Vel → ℝ}
  {e : ℕ → ℝ} {F : ℕ → Gas}

/-- A `Good` spatial probe is a smooth kernel. -/
theorem kernel (h : Good ψ) : Korn.Kernel ψ := ⟨h.1,h.2⟩

/-- Add two sources under the common integral bound. -/
theorem Uniform.add (hf : Uniform U f) (hg : Uniform U g) :
    Uniform U (fun n z => f n z + g n z) := by
  obtain ⟨A,ha⟩ := hf.bound
  obtain ⟨B,hb⟩ := hg.bound
  refine ⟨fun n => (hf.int n).add (hg.int n),A+B,fun n => ?_⟩
  have hi := (hf.int n).abs
  have hj := (hg.int n).abs
  refine (integral_mono ((hf.int n).add (hg.int n)).abs (hi.add hj)
    (fun z => abs_add_le ..)).trans ?_
  rw [integral_add' hi hj]
  exact add_le_add (ha n) (hb n)

/-- Sum three terms, as in the divergence and flux contractions. -/
theorem Uniform.sum {k : Fin 3 → ℕ → ST → ℝ} (h : ∀ i, Uniform U (k i)) :
    Uniform U (fun n z => ∑ i, k i n z) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

/-- Local estimates suffice after multiplication by a spatial test. -/
theorem OnBoxes.test (h : OnBoxes U f) (hs : Good ψ) :
    Uniform U (fun n z => ψ z.2 * f n z) := by
  obtain ⟨R,B,hb⟩ := localise (kernel hs)
  obtain ⟨K,_,hk⟩ := h R hb.radius
  refine ⟨fun n => (hb.slab (hk n).1).1,B*K,fun n => ?_⟩
  exact (hb.slab (hk n).1).2.trans (mul_le_mul_of_nonneg_left (hk n).2 hb.pos.le)

/-- The conservation defects obey these bounds since their absolute
integrals actually tend to zero. -/
theorem defect_bound (h : LerayEntropy.Family e F C) (hU : 0 < U)
    (hw : W = energy ∨ ∃ j, W = coord j) :
    OnBoxes U (fun n => Dynamic.defect (e n) (F n) W) := by
  intro R hR
  obtain ⟨hi,he⟩ := h.defect hU hR hw
  obtain ⟨B,hb⟩ := he.bddAbove_range
  exact ⟨max 1 B,by positivity,fun n => ⟨hi n,(hb (mem_range_self n)).trans (le_max_right ..)⟩⟩

/-- Error left after retaining only the singular acoustic transport. -/
def error (ε : ℝ) (G : Gas) (φ : Potential) (V : Probe) (z : ST) :=
  ((∑ i, D i φ z.2 * Spectral.energyError ε G i z) +
    φ z.2 * Dynamic.defect ε G energy z) +
  ∑ j, ((∑ i, D i (V j) z.2 * Spectral.coordError ε G i j z) +
    V j z.2 * Dynamic.defect ε G (coord j) z)

variable {φ : Potential} {V : Probe}

/-- All acoustic errors satisfy a uniform L¹ bound on the full slab
after testing. -/
theorem error_bound (h : LerayEntropy.Family e F C) (hU : 0 < U)
    (hφ : Good φ) (hv : ∀ i, Good (V i)) :
    Uniform U (fun n => error (e n) (F n) φ V) := by
  have hi (i) : OnBoxes U (fun n => Spectral.energyError (e n) (F n) i) :=
    fun _ hR => Spectral.energy_bound h hU hR i
  have hj (i j) : OnBoxes U (fun n => Spectral.coordError (e n) (F n) i j) :=
    fun _ hR => Spectral.coord_bound h hU hR i j
  have hp := defect_bound h hU (W := energy) (.inl rfl)
  have hu (j) := defect_bound h hU (W := coord j) (.inr ⟨j,rfl⟩)
  exact ((Uniform.sum (fun i => (hi i).test (hφ.coord i))).add (hp.test hφ)).add
    (Uniform.sum (fun j => (Uniform.sum (fun i => (hj i j).test ((hv j).coord i))).add
      ((hu j).test (hv j))))

end BoltzmannBlowup.Fluid.LerayMicro.Acoustic
