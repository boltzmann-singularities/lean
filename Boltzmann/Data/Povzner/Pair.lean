module

public import Boltzmann.Data.Povzner.Truncation
public import Boltzmann.Geometry.IntegralBound

/-!
# Integrating the symmetric pair estimate

The collision term in `eq:mom` (5.1) is a triple integral in x,v,w. We bound the
part ordered as (v,w) by first integrating w, then recover its symmetric
counterpart by a volume-preserving permutation. This avoids any assumption of
integrability for powers at fixed x.

The principal declarations are `pairRate`, `integrable_symmetric` and
`pair_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Filter

/-- A position and two velocities. -/
abbrev Pair := Vel × Vel × Vel

/-- Exchange of the two velocities at the same position. -/
def flip : Pair ≃ᵐ Pair := (MeasurableEquiv.refl Vel).prodCongr MeasurableEquiv.prodComm

/-- The velocity exchange preserves phase-pair volume. -/
theorem preserve_flip : MeasurePreserving flip volume volume :=
  (MeasurePreserving.id (volume : Measure Vel)).prod Measure.measurePreserving_swap

/-- Pair density, including the radial kernel. -/
def pairDensity (a : ℝ → ℝ) (f : Vel → Vel → ℝ) (z : Pair) : ℝ :=
  a ‖z.2.1 - z.2.2‖ * f z.1 z.2.1 * f z.1 z.2.2

/-- The unweighted pair density is symmetric under velocity exchange. -/
theorem pairDensity_flip (a : ℝ → ℝ) (f : Vel → Vel → ℝ) (z : Pair) :
    pairDensity a f (flip z) = pairDensity a f z := by
  change a ‖z.2.2 - z.2.1‖ * f z.1 z.2.2 * f z.1 z.2.1 = _
  rw [norm_sub_rev, pairDensity, mul_right_comm]

/-- Nonnegativity of a physical pair density. -/
theorem pairDensity_nonneg {a : ℝ → ℝ} {f : Vel → Vel → ℝ}
    (ha : ∀ r, 0 ≤ r → 0 ≤ a r) (hf : ∀ x v, 0 ≤ f x v) (z : Pair) :
    0 ≤ pairDensity a f z :=
  mul_nonneg (mul_nonneg (ha _ (norm_nonneg _)) (hf _ _)) (hf _ _)

/-- Integrand on the weak side of the pair identity. -/
def pairSource (a : ℝ → ℝ) (μ : Measure ℝ) (f ψ : Vel → Vel → ℝ) (z : Pair) : ℝ :=
  pairDensity a f z * angularJump μ (ψ z.1) z.2.1 z.2.2

/-- Scalar source for the phase moment, with pair normalisation 1/2. -/
def pairRate (a : ℝ → ℝ) (μ : Measure ℝ) (f ψ : Vel → Vel → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, pairSource a μ f ψ z

/-- Integrate a symmetric upper estimate by treating just the ordered part. -/
theorem symmetric_le {g u : Pair → ℝ} (hg : Integrable g) (hu : Integrable u)
    (hle : ∀ z, g z ≤ u z + u (flip z)) :
    (1 / 2 : ℝ) * (∫ z, g z) ≤ ∫ z, u z := by
  have hu' : Integrable (fun z => u (flip z)) :=
    (preserve_flip.integrable_comp_emb flip.measurableEmbedding).mpr hu
  have h := integral_mono hg (hu.add hu') hle
  simp only [Pi.add_apply, integral_add hu hu',
    preserve_flip.integral_comp flip.measurableEmbedding u] at h
  linarith only [h]

/-- An absolute symmetric estimate supplies an integrable majorant. -/
theorem integrable_symmetric {u : Pair → ℝ} (hu : Integrable u) :
    Integrable (fun z => u z + u (flip z)) :=
  hu.add ((preserve_flip.integrable_comp_emb flip.measurableEmbedding).mpr hu)

/-- Fubini with an integrable majorant for the partner integral. -/
theorem pair_bound {g : Pair → ℝ} {b : Vel × Vel → ℝ}
    (hm : Measurable g) (hg : ∀ z, 0 ≤ g z) (hb : Integrable b)
    (h : ∀ x v : Vel, IntegralBound (fun w => g (x, v, w)) (b (x, v)) volume) :
    IntegralBound g (∫ z, b z) volume := by
  let G := fun z : (Vel × Vel) × Vel => g (z.1.1, z.1.2, z.2)
  have hm' : Measurable G := by unfold G; fun_prop
  have hsm : StronglyMeasurable (fun z : Vel × Vel => ∫ w, ‖G (z, w)‖) :=
    hm'.stronglyMeasurable.norm.integral_prod_right'
  have hi : Integrable G := by
    apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun z => (h z.1 z.2).integrable, hb.mono'
      hsm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [G, Real.norm_of_nonneg (hg _)]
    exact (h z.1 z.2).le
  have he : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (Vel × Vel) × Vel ≃ᵐ Pair) volume volume :=
    measurePreserving_prodAssoc volume volume volume
  refine ⟨(he.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hi, ?_⟩
  rw [← he.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding g]
  change (∫ z, G z) ≤ _
  apply (integral_prod _ hi).trans_le
  exact integral_mono hi.integral_prod_left hb fun z => (h z.1 z.2).le

/-- The pair density is measurable for jointly measurable phase functions. -/
theorem measurable_pairDensity {a : ℝ → ℝ} {f : Vel → Vel → ℝ}
    (ha : Measurable a) (hf : Measurable (Function.uncurry f)) :
    Measurable (pairDensity a f) :=
  ((ha.comp (measurable_snd.fst.sub measurable_snd.snd).norm).mul
    (hf.comp (measurable_fst.prodMk measurable_snd.fst))).mul
      (hf.comp (measurable_fst.prodMk measurable_snd.snd))

private theorem measurable_jump_aux {α : Type*} [MeasurableSpace α] {ψ : Vel → Vel → ℝ}
    {x v w ω : α → Vel} {ρ : α → ℝ}
    (hψ : Measurable (Function.uncurry ψ)) (hx : Measurable x) (hv : Measurable v)
    (hw : Measurable w) (hρ : Measurable ρ) (hω : Measurable ω) :
    Measurable (fun p => jump (ψ (x p)) (v p) (w p) (ρ p) (ω p)) := by
  have hs : Measurable (fun p =>
      scatter (NormedSpace.normalize (v p - w p)) (ρ p) (ω p)) := by
    unfold scatter NormedSpace.normalize
    fun_prop
  have hu : Measurable (fun p => ‖v p - w p‖ •
      scatter (NormedSpace.normalize (v p - w p)) (ρ p) (ω p)) :=
    (hv.sub hw).norm.smul hs
  have ht (u : α → Vel) (hm : Measurable u) : Measurable (fun p => ψ (x p) (u p)) :=
    hψ.comp (hx.prodMk hm)
  exact ((ht _ ((measurable_const (a := (1/2 : ℝ))).smul ((hv.add hw).add hu))).add
    (ht _ ((measurable_const (a := (1/2 : ℝ))).smul ((hv.add hw).sub hu)))).sub ((ht _ hv).add (ht _ hw))

private theorem measurable_meanJump_aux {α : Type*} [MeasurableSpace α] {ψ : Vel → Vel → ℝ}
    {x v w : α → Vel} {ρ : α → ℝ}
    (hψ : Measurable (Function.uncurry ψ)) (hψ' : ∀ x, Continuous (ψ x))
    (hx : Measurable x) (hv : Measurable v) (hw : Measurable w) (hρ : Measurable ρ) :
    Measurable (fun p => meanJump (ψ (x p)) (v p) (w p) (ρ p)) := by
  have hp : Measurable (fun p : α × Vel => (v p.1 - w p.1, p.2)) := by fun_prop
  have hm := measurable_tangentDir.comp hp
  simp only [Function.comp_def, Function.uncurry] at hm
  have hu := ((measurable_jump_aux hψ (hx.comp measurable_fst) (hv.comp measurable_fst)
    (hw.comp measurable_fst) (hρ.comp measurable_fst) hm).stronglyMeasurable.integral_prod_right'
      (ν := ballLaw)).measurable
  convert hu using 1
  funext p
  exact integral_map (measurable_tangentDir_left _).aemeasurable
    (integrable_jump (hψ' (x p)) (v p) (w p) (ρ p)).aestronglyMeasurable

private theorem measurable_angularJump_aux {α : Type*} [MeasurableSpace α]
    (μ : Measure ℝ) [SFinite μ] {ψ : Vel → Vel → ℝ} {x v w : α → Vel}
    (hψ : Measurable (Function.uncurry ψ)) (hψ' : ∀ x, Continuous (ψ x))
    (hx : Measurable x) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun p => angularJump μ (ψ (x p)) (v p) (w p)) :=
  ((measurable_meanJump_aux hψ hψ' (hx.comp measurable_fst) (hv.comp measurable_fst)
    (hw.comp measurable_fst) measurable_snd).stronglyMeasurable.integral_prod_right'
      (ν := μ)).measurable

/-- The pair source is jointly measurable, including the dependence of
the azimuthal probability measure on the axis v−w. -/
theorem measurable_pairSource {a : ℝ → ℝ} (μ : Measure ℝ) [SFinite μ]
    {f ψ : Vel → Vel → ℝ} (ha : Measurable a) (hf : Measurable (Function.uncurry f))
    (hψ : Measurable (Function.uncurry ψ)) (hψ' : ∀ x, Continuous (ψ x)) :
    Measurable (pairSource a μ f ψ) := by
  exact (measurable_pairDensity ha hf).mul
    (measurable_angularJump_aux μ hψ hψ' measurable_fst measurable_snd.fst measurable_snd.snd)

end Boltzmann.Povzner
