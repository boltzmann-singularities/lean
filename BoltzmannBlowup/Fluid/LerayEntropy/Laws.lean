module

public import BoltzmannBlowup.Fluid.LerayEntropy.Integrated
public import BoltzmannBlowup.Fluid.LerayEntropy.Korn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Spatial laws on almost every time slice

In Remark 4 of `sec:conclude`, differentiating the two slab identities
in the upper limit gives distributional incompressibility and the
viscous stress. The Korn inequality then provides the full gradient
and the sharp Leray energy inequality.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging
open Pressure (D)

variable {ψ : Vel → ℝ} {U C E : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas}
    {h : Gas} {q : Rate} {u : Field}

private theorem time_zero {f : ℝ → ℝ}
    (hf : ∀ U ≥ 0, IntegrableOn f (Icc 0 U) ∧ (∫ t in Icc 0 U, f t) = 0) :
    ∀ᵐ t ∂volume.restrict (Ici 0), f t = 0 := by
  have hi (n : ℕ) : IntervalIntegrable f volume 0 n :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mpr (hf n (by positivity)).1
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  filter_upwards [ae_all_iff.mpr fun n => (hi n).ae_hasDerivAt_integral,hn] with t ht hn' ht'
  have hp : 0 < t := lt_of_le_of_ne ht' (Ne.symm hn')
  obtain ⟨n,hN⟩ := exists_nat_ge t
  have hd := ht n (uIcc_of_le (by positivity : 0 ≤ (n:ℝ)) ▸
    (show t ∈ Icc 0 (n:ℝ) from ⟨ht',hN⟩)) 0 left_mem_uIcc
  refine hd.unique <| (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hp] with b hb
  have hb' := (show 0 < b from hb).le
  rw [intervalIntegral.integral_of_le hb',← integral_Icc_eq_integral_Ioc]
  exact (hf b hb').2

/-- Each scalar velocity component is square integrable on a finite time slab. -/
theorem component_mem (hu : MemLp (Function.uncurry u) 2 (slab U)) (i : Fin 3) :
    MemLp (fieldComponent u i) 2 (slab U) :=
  hu.continuousLinearMap_comp (EuclideanSpace.proj i : Vel →L[ℝ] ℝ)

private theorem tested_integral (hu : MemLp (Function.uncurry u) 2 (slab U))
    (hs : Korn.Kernel ψ) (i : Fin 3) :
    IntegrableOn (fun t => ∫ x, u t x i * ψ x) (Icc 0 U) ∧
    (∫ t in Icc 0 U, ∫ x, u t x i * ψ x) = Leading.tested u ψ U i := by
  have hi := (component_mem hu i).integrable_mul
    (hs.memLp.comp_snd (volume.restrict (Icc 0 U)))
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

/-- The limiting fluid is distributionally divergence free. -/
theorem Convergence.incompressible (hc : Convergence e F h q) (hf : Family e F C)
    (ψ : Vel → ℝ) (hs : Korn.Kernel ψ) :
    ∀ᵐ t ∂volume.restrict (Ici 0), (∑ i, ∫ x, velocity h t x i * D i ψ x) = 0 := by
  apply time_zero
  intro U hU
  have hi (i : Fin 3) := tested_integral (hc.velocity_mem hU) (hs.derivative i) i
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  simp_rw [fun i => (hi i).2]
  exact Leading.divergence hc hf hU hs

/-- The space-time collision rate yields precisely the viscous part of the stress. -/
theorem Convergence.constitutive (hc : Convergence e F h q) (hf : Family e F C) :
    StressLaw (velocity h) (stressField q) := by
  intro i j ψ hψ hp
  have hs : Korn.Kernel ψ := ⟨hψ,hp⟩
  conv => enter [1,t]; rw [← sub_eq_zero]
  apply time_zero
  intro U hU
  have hi := tested_integral (hc.velocity_mem hU) (hs.derivative i) j
  have hj := tested_integral (hc.velocity_mem hU) (hs.derivative j) i
  have hk : Integrable (fun z => stressField q i j z * ψ z.2) (slab U) :=
    (hc.stress_mem hU i j).integrable_mul (hs.memLp.comp_snd _)
  have hl := hk.integral_prod_left
  have hm := hi.1.integrable.add hj.1.integrable
  refine ⟨hl.sub (hm.const_mul _),?_⟩
  erw [integral_sub hl (hm.const_mul 2), integral_const_mul,
    integral_add hi.1.integrable hj.1.integrable,hi.2,hj.2,
    ← integral_prod _ hk,Leading.viscous hc hf hU hs,sub_self]

/-- Sharp energy inequality for the limit, with no constitutive hypothesis. -/
theorem Convergence.dissipation (hc : Convergence e F h q) (hf : Family e F C)
    (he : Tendsto (initialScale e F) atTop (𝓝 E)) :
    ∃ G, WeakGradient (velocity h) G ∧
      (∀ i j, stressField q i j =ᵐ[future] fun z => -2 * (G i j z + G j i z)) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0), MemLp (velocity h t) 2 volume ∧
        (1/2:ℝ) * (∫ x, ‖velocity h t x‖ ^ 2) +
          2 * (∫ z, matrixSq G z ∂slab t) ≤ E :=
  hc.leray_energy hf he (hc.constitutive hf)

end BoltzmannBlowup.Fluid.LerayEntropy
