module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornLaw

/-!
# Recovery of the smooth symmetric gradient

Testing the law of Remark 4 in `sec:conclude` with a translated
spatial kernel identifies the mollified stress almost everywhere.
Fubini allows the exceptional set of times to depend on the translation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Korn

open Pressure (D D_comm smooth_D)

open Averaging LerayAveraging

/-- A spatially smoothed time slice of a vector field. -/
def value (k : Vel → ℝ) (u : Field) (t : ℝ) (j : Fin 3) (x : Vel) :=
  spatial k (fieldComponent u j) (t,x)

/-- The gradients obtained by moving the spatial derivative to the kernel. -/
def trial (k : Vel → ℝ) (u : Field) (i j : Fin 3) :=
  spatial (D i k) (fieldComponent u j)

variable {u : Field} {S : MatrixField} {U B : ℝ} {k : Vel → ℝ}

/-- A gradient component is measurable on space-time. -/
theorem Data.trial_meas (h : Data u S B) (hk : Kernel k) (i j : Fin 3) :
    Measurable (trial k u i j) :=
  (hk.derivative i).meas (h.value_meas j)

/-- Each smoothed gradient is in L² on each finite time interval. -/
theorem Data.trial_mem (h : Data u S B) (hk : Kernel k) (hU : 0 ≤ U) (i j : Fin 3) :
    MemLp (trial k u i j) 2 (slab U) :=
  (hk.derivative i).slab_mem (h.value_meas j) (h.value_mem j U hU)

/-- On almost every time slice the classical derivative agrees with the trial field. -/
theorem Data.smooth (h : Data u S B) (hk : Kernel k) (hU : 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), (∀ j, Smooth (value k u t j)) ∧
      ∀ i j, D i (value k u t j) = fun x => trial k u i j (t,x) := by
  filter_upwards [h.slice hU] with t ht
  exact ⟨fun j => hk.regular (ht j),fun i j => hk.diff (ht j) i⟩

/-- A reflection reverses the derivative of the kernel. -/
theorem Kernel.reflect (hk : Kernel k) (x y : Vel) (i : Fin 3) :
    D i (fun z => k (x-z)) y = -D i k (x-y) := by
  change fderiv ℝ (k ∘ fun z : Vel => x-z) y (axis i) =
    -fderiv ℝ k (x-y) (axis i)
  rw [fderiv_comp y (f := fun z : Vel => x-z) (g := k)
    (hk.smooth.differentiable (by simp) (x-y)) (by fun_prop)]
  rw [fderiv_fun_sub (differentiableAt_const x) (g := fun z : Vel => z) (by fun_prop)]
  simp

/-- Identification of the smoothed stress for each fixed translation. -/
theorem Data.law_at (h : Data u S B) (hk : Kernel k) (i j : Fin 3) (x : Vel) :
    ∀ᵐ t ∂volume.restrict (Ici 0), spatial k (S i j) (t,x) =
      -2 * (trial k u i j (t,x) + trial k u j i (t,x)) := by
  have hs : ContDiff ℝ ∞ (fun y => k (x-y)) := hk.smooth.comp (by fun_prop)
  have hc : HasCompactSupport (fun y => k (x-y)) :=
    hk.compact.comp_homeomorph (Homeomorph.subLeft x)
  filter_upwards [h.law i j _ hs hc] with t ht
  simp only [hk.reflect,mul_neg,integral_neg] at ht
  simp only [trial,spatial,fieldComponent,blend]
  rw [ht]
  ring

/-- Fubini moves the exceptional time set outside the spatial translation variable. -/
theorem Data.law_ae (h : Data u S B) (hk : Kernel k) (hU : 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ i j, ∀ᵐ x,
      spatial k (S i j) (t,x) = symm (value k u t) i j x := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  let P (t : ℝ) (x : Vel) := spatial k (S i j) (t,x) =
    -2 * (trial k u i j (t,x) + trial k u j i (t,x))
  have hm : MeasurableSet {z : ST | P z.1 z.2} :=
    measurableSet_eq_fun (hk.meas (h.stress_meas i j))
      (((h.trial_meas hk i j).add (h.trial_meas hk j i)).const_mul _)
  have hp : ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x, P t x := by
    refine (Measure.ae_ae_comm (p := P) hm).mpr (ae_of_all _ fun x => ?_)
    exact (h.law_at hk i j x).filter_mono
      (ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl))
  filter_upwards [hp,h.smooth hk hU] with t ht hs
  simp_rw [symm,hs.2]
  exact ht

/-- The energy of a matrix at a given time, with the entries integrated separately. -/
def matrixSlice (A : MatrixField) (t : ℝ) := ∑ i, ∑ j, ∫ x, A i j (t,x) ^ 2

/-- Smoothed stress components. -/
def average (k : Vel → ℝ) (S : MatrixField) (i j : Fin 3) := spatial k (S i j)

/-- The sharp estimate at almost every time after smoothing. -/
theorem Data.slice_bound (h : Data u S B) (hk : Kernel k) (hU : 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U),
      8 * matrixSlice (trial k u) t ≤ matrixSlice (average k S) t := by
  filter_upwards [h.law_ae hk hU,h.smooth hk hU] with t ht hs
  have hh := smooth_bound hs.1
  simp_rw [hs.2] at hh
  refine hh.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  exact integral_congr_ae ((ht i j).mono fun _ hx => congrArg (· ^ 2) hx.symm)

end BoltzmannBlowup.Fluid.LerayEntropy.Korn
