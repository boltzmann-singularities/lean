module

public import Boltzmann.Limit.Subsequence
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Identification of all limiting phase derivatives in §5

Currying the limit of order `j+1` gives the Fréchet derivative of the
limit of order `j`. The theorem on differentiation of locally uniform
limits applies on each fixed-time phase slice, including the focus and
the two endpoints. The limit is set to zero outside the slab.

Section 5 (`sec:limit`). See `PhaseConverges` and `PhaseBounds.subsequence`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology
open scoped ContDiff

private theorem identify_phase_limits {g : ℕ → Vel × Vel → ℝ}
    {G : ∀ j : ℕ, Vel × Vel → PhaseTensor j} {f : Vel × Vel → ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (g n))
    (hG : ∀ j, TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ j (g n)) (G j) atTop)
    (hf : ∀ z, f z = G 0 z 0) :
    ContDiff ℝ ∞ f ∧ ∀ j, iteratedFDeriv ℝ j f = G j := by
  let e (j : ℕ) : PhaseTensor (j + 1) ≃ₗᵢ[ℝ] ((Vel × Vel) →L[ℝ] PhaseTensor j) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ => Vel × Vel) ℝ
  have hd (j : ℕ) (x : Vel × Vel) :
      HasFDerivAt (G j) (e j (G (j + 1) x)) x := by
    have h₁ := (e j).isometry.uniformContinuous.comp_tendstoLocallyUniformly (hG (j + 1))
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn
      (f := fun n => iteratedFDeriv ℝ j (g n)) isOpen_univ
      (tendstoLocallyUniformlyOn_univ.mpr h₁) ?_ ?_ (mem_univ x)
    · intro n z _
      change HasFDerivAt (iteratedFDeriv ℝ j (g n)) (e j (iteratedFDeriv ℝ (j+1) (g n) z)) z
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      change HasFDerivAt _ (e j ((e j).symm _)) z
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact ((hs n).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) z).hasFDerivAt
    · intro z hz
      exact (tendstoLocallyUniformlyOn_univ.mpr (hG j)).tendsto_at hz
  have hid (j : ℕ) : iteratedFDeriv ℝ j f = G j := by
    induction j with
    | zero =>
      funext z
      apply (continuousMultilinearCurryFin0 ℝ (Vel × Vel) ℝ).injective
      exact hf z
    | succ i ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext z
      rw [Function.comp_apply, (hd i z).fderiv]
      exact (e i).symm_apply_apply _
  refine ⟨contDiff_iff_continuous_differentiable.mpr ⟨?_, ?_⟩, hid⟩
  · intro j _
    rw [hid]
    exact continuous_iff_continuousAt.mpr fun x => (hd j x).continuousAt
  · intro j _
    rw [hid]
    exact fun x => (hd j x).differentiableAt

/-- Locally uniform convergence in all variables of every phase derivative
on the closed time interval. -/
def PhaseConverges (F : ℕ → Gas) (f : Gas) : Prop :=
  ∀ j : ℕ, TendstoLocallyUniformlyOn
    (fun n (z : ℝ × Vel × Vel) => phaseD j (F n) z.1 z.2.1 z.2.2)
    (fun z : ℝ × Vel × Vel => phaseD j f z.1 z.2.1 z.2.2) atTop
    (Icc (0 : ℝ) 2 ×ˢ univ)

variable {F : ℕ → Gas}

/-- Compactness in §5. The same subsequence works for every phase derivative,
uniformly on compact subsets up to and through the focusing time. -/
theorem PhaseBounds.subsequence (h : PhaseBounds F) (hT : PhaseIncrements F) :
    ∃ (φ : ℕ → ℕ) (f : Gas), StrictMono φ ∧ PhaseRegular 0 f ∧ PhaseConverges (F ∘ φ) f := by
  classical
  obtain ⟨φ, G, hφ, hG⟩ := h.tensor_subsequence hT
  let H (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (z : Vel × Vel) : SlabPoint :=
    ⟨(t, z), ht, mem_univ z⟩
  let f : Gas := fun t x v =>
    if ht : t ∈ Icc (0 : ℝ) 2 then G 0 (H t ht (x, v)) 0 else 0
  have hid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) ∧
      ∀ j, iteratedFDeriv ℝ j (fun z : Vel × Vel => f t z.1 z.2) = G j ∘ H t ht := by
    refine identify_phase_limits (g := fun n z => F (φ n) t z.1 z.2)
      (fun n => h.smooth (φ n) t ht) ?_ ?_
    · intro j
      exact (hG j).2.comp (H t ht) (by unfold H; fun_prop)
    · intro z
      simp only [f, dite_eq_left ht, Function.comp_apply]
  have heq (j : ℕ) : phaseOnSlab j f = G j := by
    funext z
    exact congrFun ((hid z.1.1 z.2.1).2 j) z.1.2
  have hcont (j : ℕ) : Continuous (phaseOnSlab j f) := heq j ▸ (hG j).1
  refine ⟨φ, f, hφ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x v
    rw [Nat.cast_zero, contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
    let s : Icc (0 : ℝ) 2 → SlabPoint := fun t => H t.1 t.2 (x, v)
    have hs : Continuous s := by unfold s H; fun_prop
    exact (continuousMultilinearCurryFin0 ℝ (Vel × Vel) ℝ).continuous.comp ((hcont 0).comp hs)
  · intro i hi t ht
    rw [Nat.eq_zero_of_le_zero hi, slabD_zero]
    exact (hid t ht).1
  · intro i hi j
    rw [Nat.eq_zero_of_le_zero hi, slabD_zero, continuousOn_iff_continuous_domRestrict]
    exact hcont j
  · intro j
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    exact (hG j).2.congr_right (fun z => (congrFun (heq j) z).symm)

end Boltzmann
