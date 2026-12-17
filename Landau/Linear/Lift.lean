module

public import Landau.Linear.Dilation
public import Landau.Linear.Smooth

/-!
# Coefficients and their tangent lifts

The cutoff and forcing in §3.1 (`eq:delay`) have compact support in the
original six variables. In the finite difference construction we must also
control coefficients after arbitrarily many differentiations. The tangent
lift of a vector field intertwines the lifted dilations, and the directional
derivative of the forcing gains one degree of homogeneity. These facts follow
from the chain rule and are independent of the discretisation parameter.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Landau.Linear

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {a b : ℝ}

/-- The spatial derivative evaluated on the tangent vector. -/
def liftSource (f : ℝ → E → Y) (t : ℝ) (z : E × E) : Y :=
  fderiv ℝ (f t) z.1 z.2

/-- A vector field and its directional derivative, regarded as one field
on the tangent space. -/
def liftField (v : ℝ → E → E) (t : ℝ) (z : E × E) : E × E :=
  (v t z.1, liftSource v t z)

/-- Lifting to tangent directions preserves smooth dependence in space. -/
theorem SpatiallySmooth.liftSource {f : ℝ → E → Y} (hf : SpatiallySmooth a b f) :
    SpatiallySmooth a b (Linear.liftSource f) :=
  (hf.deriv.precomp (ContinuousLinearMap.fst ℝ E E)).clm_apply
    (.of_contDiff contDiff_snd)

/-- Lifting the vector field preserves the regularity on the slab. -/
theorem SpatiallySmooth.liftField {v : ℝ → E → E} (hv : SpatiallySmooth a b v) :
    SpatiallySmooth a b (Linear.liftField v) :=
  (hv.precomp (ContinuousLinearMap.fst ℝ E E)).prodMk hv.liftSource

/-- When a map intertwines linear actions, its derivatives do too. -/
theorem fderiv_intertwine (A : E →L[ℝ] E) (B : Y →L[ℝ] Y) {f : E → Y}
    (hf : Differentiable ℝ f) (h : ∀ z, f (A z) = B (f z)) (x v : E) :
    fderiv ℝ f (A x) (A v) = B (fderiv ℝ f x v) := by
  have he : f ∘ A = B ∘ f := funext h
  have ht := congrArg (fun g => fderiv ℝ g x) he
  change fderiv ℝ (f ∘ A) x = fderiv ℝ (B ∘ f) x at ht
  rw [fderiv_comp x (hf _) A.differentiableAt, fderiv_comp x B.differentiableAt (hf _),
    A.fderiv, B.fderiv] at ht
  exact DFunLike.congr_fun ht v

/-- Spatially smooth, homogeneous coefficients over a compact region in
the original phase variables. This includes the coefficients in §3.1
without any homogeneity restriction on those six variables. -/
structure Controlled (a b : ℝ) (V : Fin 3 → ℝ → E → E) (F : ℝ → E → ℝ) where
  /-- Dilation of the tangent coordinates. -/
  frame : Dilation E
  /-- Compact region in the original variables. -/
  region : Set Phase
  /-- Compactness of the region. -/
  compact : IsCompact region
  /-- Uniform spatial support in the original variables. -/
  supported : ∀ t ∈ Icc a b, ∀ z, frame.base z ∉ region →
    F t z = 0 ∧ ∀ i, V i t z = 0
  /-- Regularity of each column. -/
  fields : ∀ i, SpatiallySmooth a b (V i)
  /-- Regularity of the forcing. -/
  source : SpatiallySmooth a b F
  /-- Degree of homogeneity of the source in the tangent coordinates. -/
  order : ℕ
  /-- The source grows no faster than the weight. -/
  order_le : order ≤ (frame.gauge 0).degree
  /-- Equivariance of fields under dilation. -/
  field_scale : ∀ i, ∀ t ∈ Icc a b, ∀ (r : ℝ), 0 < r → ∀ z,
    V i t (frame.scale r z) = frame.scale r (V i t z)
  /-- Homogeneity of the forcing under dilation. -/
  source_scale : ∀ t ∈ Icc a b, ∀ (r : ℝ), 0 < r → ∀ z,
    F t (frame.scale r z) = r ^ order * F t z

namespace Controlled

/-- At order zero only the support and regularity assumptions of §3.1
are required. -/
def ofCompact {V : Fin 3 → ℝ → Phase → Phase} {F : ℝ → Phase → ℝ}
    (hV : ∀ i, SpatiallySmooth a b (V i)) (hF : SpatiallySmooth a b F)
    (K : Set Phase) (hK : IsCompact K)
    (hs : ∀ t ∈ Icc a b, ∀ x ∉ K, F t x = 0 ∧ ∀ i, V i t x = 0) :
    Controlled a b V F :=
  ⟨.phase, K, hK, hs, hV, hF, 0, Nat.zero_le _, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => by rw [pow_zero, one_mul]; rfl⟩

variable {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ}

/-- Support outside the compact region is unchanged by the tangent lift. -/
theorem lift_supported (c : Controlled a b V F) (t : ℝ) (ht : t ∈ Icc a b)
    (z : E × E) (hz : c.frame.lift.base z ∉ c.region) :
    liftSource F t z = 0 ∧ ∀ i, liftField (V i) t z = 0 := by
  have h : ∀ᶠ y in 𝓝 z.1, c.frame.base y ∉ c.region :=
    c.frame.base.continuous.continuousAt.eventually
      (c.compact.isClosed.isOpen_compl.eventually_mem hz)
  have hF : F t =ᶠ[𝓝 z.1] fun _ => 0 := h.mono fun y hy => (c.supported t ht y hy).1
  refine ⟨?_, fun i => ?_⟩
  · simp [liftSource, hF.fderiv_eq, fderiv_const_apply]
  · have hV : V i t =ᶠ[𝓝 z.1] fun _ => 0 :=
      h.mono fun y hy => (c.supported t ht y hy).2 i
    simp [liftField, liftSource, hV.eq_of_nhds, hV.fderiv_eq, fderiv_const_apply]

/-- The hypotheses for the linear estimate are stable under lifting. -/
def lift (c : Controlled a b V F) :
    Controlled a b (fun i => liftField (V i)) (liftSource F) := by
  refine ⟨c.frame.lift, c.region, c.compact, c.lift_supported, fun i => (c.fields i).liftField,
    c.source.liftSource, c.order + 1, ?_, ?_, ?_⟩
  · refine le_trans ?_ (c.frame.lift_degree 0)
    have := c.order_le
    have := (c.frame.gauge 0).two_le
    omega
  · intro i t ht r hr z
    have hh := fderiv_intertwine (c.frame.scale r) (c.frame.scale r)
      (((c.fields i).smooth _ ht).differentiable (by simp)) (c.field_scale i t ht r hr) z.1 z.2
    change (V i t (c.frame.scale r z.1),
      fderiv ℝ (V i t) (c.frame.scale r z.1) (r • c.frame.scale r z.2)) =
      (c.frame.scale r (V i t z.1), r • c.frame.scale r (fderiv ℝ (V i t) z.1 z.2))
    rw [map_smul, hh, c.field_scale i t ht r hr]
  · intro t ht r hr z
    have hh := fderiv_intertwine (c.frame.scale r)
      (r ^ c.order • ContinuousLinearMap.id ℝ ℝ) ((c.source.smooth _ ht).differentiable (by simp))
      (c.source_scale t ht r hr) z.1 z.2
    change fderiv ℝ (F t) (c.frame.scale r z.1) (c.frame.scale r z.2) =
      r ^ c.order * fderiv ℝ (F t) z.1 z.2 at hh
    change fderiv ℝ (F t) (c.frame.scale r z.1) (r • c.frame.scale r z.2) =
      r ^ (c.order + 1) * fderiv ℝ (F t) z.1 z.2
    rw [map_smul, hh, smul_eq_mul, pow_succ', mul_assoc]

end Controlled
end Landau.Linear
