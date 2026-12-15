module

public import BoltzmannBlowup.Fluid.LerayAveraging.Subsequence
public import BoltzmannBlowup.Fluid.Pressure.Harmonic

/-!
# Curl tests for the spatial limit

In Remark 4 of `sec:conclude`, each weak spatial limit of the time
pairings annihilates solenoidal tests. Testing with two derivatives
of the same scalar potential gives the symmetry needed for the
curl-free property after spatial convolution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight
open Pressure (D D_sub D_comm)

variable {U : ℝ} {u : ℕ → Field} {v : Field} {G : Probe} {φ : Potential}
  {e : ℕ → ℝ} {p : ℕ → Scalar} {g : ℕ → ℝ → ℝ} {σ : ℕ → ℕ}

/-- Orthogonality to all smooth compactly supported solenoidal tests. -/
def Annihilates (G : Probe) : Prop :=
  ∀ W : Probe, (∀ i, Good (W i)) → divergence W = 0 → spatialPair G W = 0

/-- Every profile limit of weakly null time measurements is orthogonal to
the solenoidal tests, by the acoustic equations. -/
theorem annihilates_limit (h : VelocityData U u v) (ha : Acoustic e p u)
    (hg : WeakNull U g) (hσ : Tendsto σ atTop atTop)
    (hl : ∀ i, Weak volume (fun k => timeTest U (g (σ k)) (u (σ k)) i) (G i)) :
    Annihilates G := by
  intro W hw hd
  have ht := (solenoidal_slow ha h.positive hw hd).test hg h.positive
  exact tendsto_nhds_unique (tested_limit h hg hl hw) (ht.comp hσ)

private def slot (i : Fin 3) (φ : Potential) : Probe := fun l => if l = i then φ else 0

private theorem slot_good (hf : Good φ) (i l : Fin 3) : Good (slot i φ l) := by
  unfold slot
  split
  · exact hf
  exact ⟨contDiff_const, HasCompactSupport.zero⟩

private theorem div_slot (i : Fin 3) (φ : Potential) : divergence (slot i φ) = D i φ := by
  have he (l) : D l (slot i φ l) = if l = i then D i φ else 0 := by
    by_cases h : l = i
    · simp [slot,h]
    funext x
    simp [slot,h,D,Regular.xDeriv]
  simp [divergence,he]

private theorem pair_slot (G : Probe) (i : Fin 3) (φ : Potential) :
    spatialPair G (slot i φ) = ∫ x, G i x * φ x := by
  have he (l) : (∫ x, G l x * slot i φ l x) =
      if l = i then ∫ x, G i x * φ x else 0 := by
    by_cases h : l = i <;> simp [slot,h]
  simp only [spatialPair, he]
  simp

/-- The mixed first-order tests of a spatial annihilator are symmetric. -/
theorem Annihilates.curl (h : Annihilates G) (hG : ∀ i, MemLp (G i) 2 volume)
    (hf : Good φ) (i j : Fin 3) :
    (∫ x, G i x * D j φ x) = ∫ x, G j x * D i φ x := by
  let A := slot i (D j φ)
  let B := slot j (D i φ)
  have ha (l) : Good (A l) := slot_good (hf.coord j) i l
  have hb (l) : Good (B l) := slot_good (hf.coord i) j l
  have hc (l) : Good ((A - B) l) :=
    ⟨(ha l).1.sub (hb l).1, (ha l).2.sub (hb l).2⟩
  have hd : divergence (A - B) = 0 := by
    have he (l) : D l ((A - B) l) = D l (A l) - D l (B l) :=
      D_sub ((ha l).1.differentiable (by simp)) ((hb l).1.differentiable (by simp)) l
    simp only [divergence,he, Finset.sum_sub_distrib]
    change divergence (slot i _) - divergence (slot j _) = _
    rw [div_slot, div_slot, D_comm hf.1, sub_self]
  have hp : spatialPair G (A - B) = spatialPair G A - spatialPair G B := by
    rw [spatialPair, spatialPair, spatialPair, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.sub_apply, mul_sub]
    exact integral_sub ((hG l).integrable_mul (ha l).sq.memLp)
      ((hG l).integrable_mul (hb l).sq.memLp)
  have hh := h _ hc hd
  rw [hp, sub_eq_zero] at hh
  exact (pair_slot G i _).symm.trans (hh.trans (pair_slot G j _))

end BoltzmannBlowup.Fluid.LerayAveraging
