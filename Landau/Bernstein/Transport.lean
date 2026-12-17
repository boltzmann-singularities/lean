module

public import Landau.Bernstein.Words
public import Landau.Construction.Classical
public import Landau.Data.Sobolev
public import Landau.Joint.Regular
public import Mathlib.Analysis.Calculus.VectorField

/-!
# The commuting velocity vector fields in physical coordinates

Section 2, immediately after (2.1) (`eq:g`), identifies Z in physical
coordinates with ∇ᵥ + (t − 1) ∇ₓ and observes that it commutes with
free transport. We identify an entire word under the coordinate shear,
then prove the commutator identity for the actual transport operator
at every time in [0,1), including the right derivative at zero.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Landau.Bernstein
open Joint

/-- The two letters of §2 expressed in the physical phase coordinates. -/
def physicalDirection (t : ℝ) (d : Direction) : Phase :=
  if d.1 then ((1 - t) • basisVec d.2, 0) else ((t - 1) • basisVec d.2, basisVec d.2)

/-- The shear sends each physical direction to the specified moving direction. -/
theorem shear_physicalDirection (t : ℝ) (d : Direction) :
    shearCLM (1 - t) (physicalDirection t d) = dir (1 - t) d := by
  unfold physicalDirection dir
  split
  · simp
  · simp [← add_smul]

/-- All orders transform with the same factor ε, one shear per derivative position. -/
theorem physical_word {ε t : ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}
    (hg : ContDiff ℝ n (g t)) (I : Word n) (x v : Vel) :
    iteratedFDeriv ℝ n (fun q : Phase => physical ε g t q.1 q.2) (x, v)
      (physicalDirection t ∘ I) =
      ε * mixed I (1 - t) (g t) (x + (1 - t) • v, v) := by
  change iteratedFDeriv ℝ n (fun p => ε * g t (shearCLM (1 - t) p)) _ _ = _
  rw [iteratedFDeriv_shear hg, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [Function.comp_def, shear_physicalDirection, smul_eq_mul, mixed]
  rfl

/-- The component Zᵢ in the original variables. -/
def kineticZ (i : Fin 3) (f : Gas) : Gas := fun t x v =>
  directional (physicalDirection t (false, i)) (fun q => f t q.1 q.2) (x, v)

variable {f : Gas} {t : ℝ}

/-- Expansion into the ordinary velocity and space derivatives. -/
theorem kineticZ_eq (i : Fin 3) (x v : Vel)
    (hf : DifferentiableAt ℝ (fun q : Phase => f t q.1 q.2) (x, v)) :
    kineticZ i f t x v = fderiv ℝ (f t x) v (basisVec i) +
      (t - 1) * fderiv ℝ (fun y => f t y v) x (basisVec i) := by
  let A := fderiv ℝ (fun q : Phase => f t q.1 q.2) (x, v)
  have hv : fderiv ℝ (f t x) v (basisVec i) = A (0, basisVec i) := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id v)
    exact congrArg (fun L : Vel →L[ℝ] ℝ => L (basisVec i)) (hf.hasFDerivAt.comp v h).fderiv
  have hx : fderiv ℝ (fun y => f t y v) x (basisVec i) = A (basisVec i, 0) := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const v x)
    exact congrArg (fun L : Vel →L[ℝ] ℝ => L (basisVec i)) (hf.hasFDerivAt.comp x h).fderiv
  change A ((t - 1) • basisVec i, basisVec i) = _
  rw [hv, hx, ← smul_eq_mul, ← map_smul, ← map_add]
  simp

/-- The time-space-velocity direction of free transport. -/
def transportField (p : Space) : Space := (1, p.2.2, 0)

/-- The time-space-velocity direction of Zᵢ. -/
def zField (i : Fin 3) (p : Space) : Space := (0, physicalDirection p.1 (false, i))

/-- The derivative of the time coefficient in Zᵢ exactly cancels the derivative
of the velocity coefficient in free transport. -/
theorem bracket_transport_zField (i : Fin 3) {p : Space} (hp : p ∈ domain) :
    VectorField.lieBracketWithin ℝ transportField (zField i) domain p = 0 := by
  have h₁ := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).prodMk
    ((hasFDerivAt_snd (p := p) (𝕜 := ℝ)).snd.prodMk (hasFDerivAt_const (0 : Vel) p))
  have h₂ := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).prodMk
    ((((hasFDerivAt_fst (p := p) (𝕜 := ℝ)).sub_const 1).smul_const (basisVec i)).prodMk
      (hasFDerivAt_const (basisVec i) p))
  unfold VectorField.lieBracketWithin
  change fderivWithin ℝ (fun y : Space => (0, (y.1 - 1) • basisVec i, basisVec i))
    domain p (transportField p) -
      fderivWithin ℝ (fun y : Space => (1, y.2.2, 0)) domain p (zField i p) = 0
  rw [h₁.hasFDerivWithinAt.fderivWithin (Joint.unique _ hp),
    h₂.hasFDerivWithinAt.fderivWithin (Joint.unique _ hp)]
  simp [transportField, zField, physicalDirection]

private theorem transport_eq_joint {p : Space} (hp : p ∈ domain)
    (hf : DifferentiableWithinAt ℝ (fun q : Space => f q.1 q.2.1 q.2.2) domain p) :
    transportDerivative f p.1 p.2.1 p.2.2 =
      fderivWithin ℝ (fun q : Space => f q.1 q.2.1 q.2.2) domain p (transportField p) := by
  rcases p with ⟨t, x, v⟩
  have ht : t ∈ Ico (0 : ℝ) 1 := hp.1
  have hu := uniqueDiffOn_Ico _ _ _ ht
  have h := hasDerivWithinAt_characteristic ht x v hf
  have hx := ((hasDerivAt_id' t).smul_const v).const_add (x - t • v)
  have hline := (hasDerivAt_id' t).prodMk (hx.prodMk (hasDerivAt_const t v))
  have hh := hf.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq t
    (hline.hasDerivWithinAt (s := Ico 0 1)) (fun _ hr => ⟨hr, trivial⟩) (by simp)
  rw [← h.derivWithin hu]
  simpa only [one_smul, transportField, Function.comp_def] using hh.derivWithin hu

private theorem kineticZ_eq_joint (i : Fin 3) {p : Space} (hp : p ∈ domain)
    (hf : DifferentiableWithinAt ℝ (fun q : Space => f q.1 q.2.1 q.2.2) domain p) :
    kineticZ i f p.1 p.2.1 p.2.2 =
      fderivWithin ℝ (fun q : Space => f q.1 q.2.1 q.2.2) domain p (zField i p) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact congrArg (fun L : Phase →L[ℝ] ℝ => L (physicalDirection p.1 (false, i)))
    (hf.hasFDerivWithinAt.comp_hasFDerivAt_of_eq p.2 h (.of_forall fun _ =>
      ⟨hp.1, trivial⟩) rfl).fderiv

/-- Free transport commutes with every Zᵢ on the physical slab, with the
time derivative interpreted from the right on the initial face. -/
theorem transport_kineticZ (i : Fin 3)
    (hf : ContDiffOn ℝ 2 (fun q : Space => f q.1 q.2.1 q.2.2) domain)
    (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    transportDerivative (kineticZ i f) t x v = kineticZ i (transportDerivative f) t x v := by
  let p : Space := (t, x, v)
  let F := fun q : Space => f q.1 q.2.1 q.2.2
  have hp : p ∈ domain := ⟨ht, trivial⟩
  have hp' : p ∈ closure (interior domain) := by
    rw [domain, interior_prod_eq, closure_prod_eq, interior_Ico, closure_Ioo zero_ne_one,
      interior_univ, closure_univ]
    exact ⟨⟨ht.1, ht.2.le⟩, trivial⟩
  have hT : DifferentiableWithinAt ℝ transportField domain p := by
    unfold transportField
    fun_prop
  have hZ : DifferentiableWithinAt ℝ (zField i) domain p := by
    change DifferentiableWithinAt ℝ (fun q : Space =>
      ((0 : ℝ), (q.1 - 1) • basisVec i, basisVec i)) domain p
    fun_prop
  have hdf : DifferentiableOn ℝ F domain := hf.differentiableOn (by decide)
  have h₁ : EqOn (fun q : Space => kineticZ i f q.1 q.2.1 q.2.2)
      (fun q => fderivWithin ℝ F domain q (zField i q)) domain :=
    fun q hq => kineticZ_eq_joint i hq (hdf q hq)
  have h₂ : EqOn (fun q : Space => transportDerivative f q.1 q.2.1 q.2.2)
      (fun q => fderivWithin ℝ F domain q (transportField q)) domain :=
    fun q hq => transport_eq_joint hq (hdf q hq)
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ F domain) domain p :=
    (hf.fderivWithin Joint.unique (m := 1) (by decide)).differentiableOn one_ne_zero p hp
  have hbr := VectorField.fderivWithin_apply_lieBracket (hf p hp) (by simp)
    Joint.unique hp' hp hT hZ
  rw [bracket_transport_zField i hp, map_zero, eq_comm, sub_eq_zero] at hbr
  rw [transport_eq_joint (f := kineticZ i f) hp ((hd.clm_apply hZ).congr h₁ (h₁ hp)),
    kineticZ_eq_joint i (f := transportDerivative f) hp ((hd.clm_apply hT).congr h₂ (h₂ hp)),
    fderivWithin_congr h₁ (h₁ hp), fderivWithin_congr h₂ (h₂ hp)]
  exact hbr

end Landau.Bernstein
