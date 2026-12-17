module

public import Boltzmann.Derivatives
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Module

/-!
# Transport fields and their ordered words

Section 4, (4.2) `eq:fields`. The fields act by the Fréchet derivative on each
time slice. In the frame x = y + tv their coefficients are independent of time.
Repetitions and the order of application are kept. The zero rotation with equal
indices is allowed.

Main declarations
* `TransportField`
* `word`
* `TransportField.material_act`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open scoped ContDiff

/-- A canonical coordinate vector in three dimensions. -/
def coord (i : Fin 3) : Vel := EuclideanSpace.single i 1

/-- Coordinate directions have unit length. -/
theorem norm_coord (i : Fin 3) : ‖coord i‖ = 1 := by
  simp [coord]

/-- Infinitesimal rotation in the coordinate plane indexed by i and j. -/
def rotationDir (i j : Fin 3) (x : Vel) : Vel := x i • coord j - x j • coord i

/-- The families in `eq:fields`. -/
inductive TransportField where
  /-- Spatial translation. -/
  | space (i : Fin 3)
  /-- Velocity translation in moving coordinates. -/
  | boost (i : Fin 3)
  /-- Simultaneous dilation of space and velocity. -/
  | scale
  /-- Simultaneous coordinate rotation of space and velocity. -/
  | rotate (i j : Fin 3)
  deriving DecidableEq, Fintype

/-- Tangent vector at a phase point. -/
def TransportField.dir : TransportField → ℝ → Vel × Vel → Vel × Vel
  | .space i, _, _ => (coord i, 0)
  | .boost i, t, _ => (t • coord i, coord i)
  | .scale, _, z => z
  | .rotate i j, _, z => (rotationDir i j z.1, rotationDir i j z.2)

/-- At a fixed time the tangent vectors are smooth in phase. -/
theorem TransportField.dir_contDiff (Z : TransportField) (t : ℝ) :
    ContDiff ℝ ∞ (Z.dir t) := by
  have hrot (i j : Fin 3) : ContDiff ℝ ∞ (rotationDir i j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.smul (contDiff_const (c := coord j))).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.smul (contDiff_const (c := coord i)))
  cases Z with
  | space i => exact contDiff_const
  | boost i => exact contDiff_const
  | scale => exact contDiff_id
  | rotate i j => exact ((hrot i j).comp contDiff_fst).prodMk ((hrot i j).comp contDiff_snd)

/-- Action of a field on a density at fixed time. -/
def TransportField.act (Z : TransportField) (f : Gas) : Gas := fun t x v =>
  fderiv ℝ (fun z : Vel × Vel => f t z.1 z.2) (x, v) (Z.dir t (x, v))

/-- Ordered product of the specified transport fields, outermost first. -/
def word (I : List TransportField) (f : Gas) : Gas := I.foldr TransportField.act f

/-- An empty word acts by the identity. -/
@[simp] theorem word_nil (f : Gas) : word [] f = f := rfl

/-- Expose the outermost derivative. -/
@[simp] theorem word_cons (Z : TransportField) (I : List TransportField) (f : Gas) :
    word (Z :: I) f = Z.act (word I f) := rfl

/-- All words preserve phase smoothness. -/
theorem word_contDiff {t : ℝ} {f : Gas}
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2)) (I : List TransportField) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => word I f t z.1 z.2) := by
  induction I with
  | nil => exact hf
  | cons Z I ih => exact (ih.fderiv_right (by simp)).clm_apply (Z.dir_contDiff t)

/-- The density in coordinates fixed along the free flow. -/
def movingFrame (f : Gas) (t : ℝ) (z : Vel × Vel) : ℝ := f t (z.1 + t • z.2) z.2

/-- Exact transformation law of all tangent vectors under free flight. -/
theorem TransportField.dir_shear (Z : TransportField) (t : ℝ) (y v : Vel) :
    Z.dir t (y + t • v, v) =
      ((Z.dir 0 (y, v)).1 + t • (Z.dir 0 (y, v)).2, (Z.dir 0 (y, v)).2) := by
  cases Z with
  | space i => simp [dir]
  | boost i => simp [dir]
  | scale => rfl
  | rotate i j =>
    simp only [dir, rotationDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    module

/-- The field acts in the moving frame with time-independent coefficients. -/
theorem TransportField.movingFrame_act (Z : TransportField) {t : ℝ} {f : Gas}
    (hf : Differentiable ℝ (fun z : Vel × Vel => f t z.1 z.2)) (y v : Vel) :
    movingFrame (Z.act f) t (y, v) =
      fderiv ℝ (movingFrame f t) (y, v) (Z.dir 0 (y, v)) := by
  let a := (Z.dir 0 (y, v)).1
  let b := (Z.dir 0 (y, v)).2
  have h₁ : HasDerivAt (fun r : ℝ => y + r • a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add y
  have h₂ : HasDerivAt (fun r : ℝ => v + r • b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add v
  have h₃ := ((h₁.add (h₂.const_smul t)).prodMk h₂)
  have h₄ := (hf (y + t • v, v)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h₃ (by simp)
  have h₅ : Differentiable ℝ (movingFrame f t) :=
    hf.comp (show Differentiable ℝ (fun z : Vel × Vel => (z.1 + t • z.2, z.2)) by fun_prop)
  have h₆ := (h₅ (y,v)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (h₁.prodMk h₂) (by simp)
  unfold movingFrame act
  rw [dir_shear]
  exact h₄.unique h₆

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem partial_spatial {F : ℝ × P → ℝ} (hF : Differentiable ℝ F)
    (t : ℝ) (z a : P) :
    fderiv ℝ (fun y : P => F (t, y)) z a = fderiv ℝ F (t, z) (0, a) := by
  have hl : HasDerivAt (fun r : ℝ => z + r • a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add z
  have hd : Differentiable ℝ (fun y : P => F (t, y)) :=
    hF.comp (differentiable_const t |>.prodMk differentiable_id)
  have h₁ := (hd z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h₂ := (hF (t,z)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0 : ℝ) t).prodMk hl) (by simp)
  exact h₁.unique h₂

private theorem partial_time {F : ℝ × P → ℝ} (hF : Differentiable ℝ F) (t : ℝ) (z : P) :
    deriv (fun a => F (a, z)) t = fderiv ℝ F (t, z) (1, 0) :=
  ((hF (t,z)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).deriv

/-- Interchange a time derivative and a constant phase derivative on a
smooth moving-frame density. -/
theorem mixed_time_phase {F : ℝ × P → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ) (z a : P) :
    deriv (fun u => fderiv ℝ (fun y : P => F (u, y)) z a) t =
      fderiv ℝ (fun y => deriv (fun u => F (u, y)) t) z a := by
  have hd := hF.differentiable (by norm_num)
  have hdd := (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hlin (d : ℝ × P) : Differentiable ℝ (fun x => fderiv ℝ F x d) :=
    hdd.clm_apply (differentiable_const d)
  have he (d e : ℝ × P) :
      fderiv ℝ (fun x => fderiv ℝ F x d) (t, z) e = fderiv ℝ (fderiv ℝ F) (t, z) e d := by
    have hl : HasDerivAt (fun r : ℝ => (t,z) + r • e) e 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add (t,z)
    have h₁ := (hlin d (t,z)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have h₂ := ((hdd (t,z)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)).clm_apply (hasDerivAt_const 0 d)
    simp only [map_zero, add_zero] at h₂
    exact h₁.unique h₂
  simp only [partial_spatial hd, partial_time hd]
  rw [partial_time (hlin (0,a)), partial_spatial (hlin (1,0)), he, he]
  exact hF.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- The free-transport derivative in physical variables. -/
def material (f : Gas) : Gas := fun t x v =>
  deriv (fun a => movingFrame f a (x - t • v, v)) t

/-- Pulling the material derivative back turns it into a pure time derivative. -/
theorem movingFrame_material (f : Gas) (t : ℝ) (z : Vel × Vel) :
    movingFrame (material f) t z = deriv (fun a => movingFrame f a z) t := by
  simp only [movingFrame, material, add_sub_cancel_right]

/-- The material derivative agrees with ∂t + v·∇x for differentiable densities. -/
theorem material_eq {f : Gas} (hf : Differentiable ℝ
    (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)) (t : ℝ) (x v : Vel) :
    material f t x v = fderiv ℝ (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)
      (t,x,v) (1,v,0) := by
  have h : HasDerivAt (fun a : ℝ => x - t • v + a • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (x - t • v)
  exact ((hf (t,x,v)).hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk (h.prodMk (hasDerivAt_const t v))) (by simp)).deriv

private theorem phase_diff_of_moving {f : Gas}
    (hf : Differentiable ℝ (Function.uncurry (movingFrame f))) (t : ℝ) :
    Differentiable ℝ (fun z : Vel × Vel => f t z.1 z.2) := by
  have hs : Differentiable ℝ (fun z : Vel × Vel => (t, z.1 - t • z.2, z.2)) := by
    fun_prop
  simpa only [Function.comp_def, Function.uncurry, movingFrame, sub_add_cancel] using hf.comp hs

/-- Each generator of `eq:fields` commutes with free transport. -/
theorem TransportField.material_act (Z : TransportField) {f : Gas}
    (hf : ContDiff ℝ 2 (Function.uncurry (movingFrame f))) :
    material (Z.act f) = Z.act (material f) := by
  have hd := hf.differentiable (by norm_num)
  have hm : Differentiable ℝ (Function.uncurry (movingFrame (material f))) := by
    have hme : Function.uncurry (movingFrame (material f)) =
        fun z => fderiv ℝ (Function.uncurry (movingFrame f)) z (1,0) := by
      funext z
      exact (movingFrame_material f z.1 z.2).trans (partial_time hd z.1 z.2)
    rw [hme]
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).clm_apply
      (differentiable_const _)
  have h (t : ℝ) (y v : Vel) : movingFrame (material (Z.act f)) t (y,v) =
      movingFrame (Z.act (material f)) t (y,v) := by
    rw [movingFrame_material, Z.movingFrame_act (phase_diff_of_moving hm t)]
    simp only [Z.movingFrame_act (phase_diff_of_moving hd _)]
    rw [show movingFrame (material f) t = fun z => deriv (fun a => movingFrame f a z) t from
      funext (movingFrame_material f t)]
    exact mixed_time_phase hf t (y,v) (Z.dir 0 (y,v))
  funext t x v
  simpa only [movingFrame, sub_add_cancel] using h t (x - t • v) v

/-- Pullback of a word on a freely transported function is constant in time. -/
theorem word_free_transport {f : Gas}
    (hf : ∀ t, ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (hfree : ∀ t y v, f t (y + t • v) v = f 0 y v)
    (I : List TransportField) (t : ℝ) (y v : Vel) :
    word I f t (y + t • v) v = word I f 0 y v := by
  induction I generalizing y v with
  | nil => exact hfree t y v
  | cons Z I ih =>
    have he : movingFrame (word I f) t = fun z => word I f 0 z.1 z.2 := by
      funext z
      exact ih z.1 z.2
    change movingFrame (Z.act (word I f)) t (y,v) = _
    rw [Z.movingFrame_act ((word_contDiff (hf t) I).differentiable (by simp)), he]
    rfl

end Boltzmann
