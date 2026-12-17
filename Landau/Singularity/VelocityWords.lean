module

public import Landau.Singularity.VelocityTrace
public import Landau.Singularity.IncomingVelocity

/-!
# Coordinate formulas for every velocity derivative of the trace

The limits of pure Z words in §4.3 are precisely the components of the
iterated velocity Fréchet differentials. Each component is jointly C¹
in the two phase variables. Its full differential in any of the six
coordinate directions is given by a word with one additional letter.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Landau
open Bernstein

namespace Singularity

variable {n : ℕ}

/-- A list of velocity indices regarded as a pure Z word. -/
def zWord (I : Fin n → Fin 3) : Word n := fun i => (false, I i)

/-- Velocity words have no spatial letters. -/
@[simp] theorem count_zWord (I : Fin n → Fin 3) : wCount (zWord I) = 0 := by
  simp [wCount_eq_sum, cost, zWord]

/-- The first coordinate and the tail give the recursion of a pure word. -/
theorem zWord_succ (I : Fin (n + 1) → Fin 3) :
    zWord I = prepend (false, I 0) (zWord (Fin.tail I)) := by
  exact (Fin.cons_self_tail (zWord I)).symm

/-- The two-coordinate word agrees with the Hessian convention. -/
theorem zWord_pair (i j : Fin 3) : zWord ![i,j] = zz i j := by
  funext a
  fin_cases a <;> rfl

/-- Identification of the velocity coordinates before taking a limit. -/
theorem velocity_iterated {F : Phase → ℝ} (hF : ContDiff ℝ ∞ F)
    (x v : Vel) (I : Fin n → Fin 3) :
    iteratedFDeriv ℝ n (fun w => F (x,w)) v (basisVec ∘ I) =
      mixed (zWord I) 1 F (x,v) := by
  have hs : ContDiff ℝ ∞ (fun w => F (x,w)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have hd := hs.differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n) v
    rw [hd.iteratedFDeriv_succ_apply_left', zWord_succ,
      show Fin.tail (basisVec ∘ I) = basisVec ∘ Fin.tail I by rfl]
    simp_rw [ih]
    exact mixed_velocity_dir _ hF _ _ _

end Singularity

namespace Controlled
open Singularity

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g) {n : ℕ}
include hg

/-- Velocity regularity of the unscaled limiting profile. -/
theorem movingTrace_velocity_smooth (x : Vel) :
    ContDiff ℝ ∞ (fun v => movingTrace g (x,v)) :=
  hg.mixedTrace_velocity_smooth (n := 0) Fin.elim0 (by simp) x

/-- Every velocity derivative of the moving trace is the limit of
the corresponding pure Z word. -/
theorem movingTrace_velocity_iterated (x v : Vel) (I : Fin n → Fin 3) :
    iteratedFDeriv ℝ n (fun w => movingTrace g (x,w)) v (basisVec ∘ I) =
      mixedTrace (zWord I) g (x,v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have hd := (hg.movingTrace_velocity_smooth x).differentiable_iteratedFDeriv
      (m := n) (mod_cast ENat.natCast_lt_top n) v
    rw [hd.iteratedFDeriv_succ_apply_left', zWord_succ,
      show Fin.tail (basisVec ∘ I) = basisVec ∘ Fin.tail I by rfl]
    simp_rw [ih]
    exact hg.mixedTrace_velocity_dir _ (by simp) _ _ _

/-- All velocity components of the physical trace, including the amplitude. -/
theorem focusTrace_velocity_iterated (x v : Vel) (I : Fin n → Fin 3) :
    iteratedFDeriv ℝ n (fun w => focusTrace ε g (x,w)) v (basisVec ∘ I) =
      ε * mixedTrace (zWord I) g (x,v) := by
  have hs := (hg.movingTrace_velocity_smooth x).contDiffAt (x := v)
  change iteratedFDeriv ℝ n (ε • (fun w => movingTrace g (x,w))) v (basisVec ∘ I) = _
  rw [iteratedFDeriv_const_smul_apply (hs.of_le (by simp)), smul_apply,
    smul_eq_mul, hg.movingTrace_velocity_iterated]

/-- Every velocity derivative of the terminal trace is itself jointly
continuously differentiable in space and velocity, component by component. -/
theorem focusTrace_velocity_coordinate_c1 (I : Fin n → Fin 3) :
    ContDiff ℝ 1 (fun q : Phase =>
      iteratedFDeriv ℝ n (fun w => focusTrace ε g (q.1,w)) q.2 (basisVec ∘ I)) := by
  simp_rw [hg.focusTrace_velocity_iterated]
  exact contDiff_const.mul (hg.mixedTrace_differential (zWord I) (count_zWord _)).1

/-- One further phase derivative, which may be spatial, is again
identified by the limit of the corresponding mixed word. -/
theorem focusTrace_velocity_coordinate_deriv (I : Fin n → Fin 3) (q : Phase) (d : Direction) :
    fderiv ℝ (fun p : Phase =>
      iteratedFDeriv ℝ n (fun w => focusTrace ε g (p.1,w)) p.2 (basisVec ∘ I))
      q (dir 1 d) = ε * mixedTrace (prepend d (zWord I)) g q := by
  have hd := (hg.mixedTrace_differential (zWord I) (count_zWord _)).1.differentiable one_ne_zero
  simp_rw [hg.focusTrace_velocity_iterated]
  change fderiv ℝ (fun p => ε * mixedTrace (zWord I) g p) q (dir 1 d) = _
  rw [((hd q).hasFDerivAt.const_mul ε).fderiv, smul_apply, smul_eq_mul,
    hg.fderiv_mixedTrace_dir _ (count_zWord _)]

end Controlled
end Landau
