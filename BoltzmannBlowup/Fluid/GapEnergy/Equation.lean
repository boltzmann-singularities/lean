module

public import BoltzmannBlowup.Fluid.Energy.Restrictions
public import BoltzmannBlowup.Fluid.GapEnergy.Rate

/-!
# Exact residuals in the differentiated transport equation

The comparison profile in `sec:regular` §2.2 has defects `w = R₀` and
`r = R₁`. Only the first defect is microscopic. We keep these terms
separate when differentiating the transport equation and do not replace
the first defect by its representation as a collision.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy BoltzmannBlowup.Fluid.Regular

/-- A comparison profile with the two unscaled residuals, their
regularity estimates and the cancellation in the leading residual. -/
structure Profile (ε S B : ℝ) (a w r : Gas) : Prop where
  /-- The comparison profile. -/
  coeff : Controlled S a B
  /-- The order-one defect. -/
  leading : Controlled S w B
  /-- The coefficient of ε in the defect. -/
  next : Controlled S r B
  /-- Vanishing moments of the leading defect. -/
  zero : ∀ t ∈ Icc 0 S, ∀ i x, Spectral.P (atX (derivatives w t i) x) = 0
  /-- The unexpanded equation on a free trajectory. -/
  flow : ∀ t ∈ Icc 0 S, ∀ y v,
    let x := freeX ε t y v
    HasDerivWithinAt (fun s => a s (freeX ε s y v) v)
      (ε⁻¹ * Γ (a t x) (a t x) v + 2 * ε⁻¹ ^ 2 * Γ sqrtM (a t x) v +
        (w t x v + ε * r t x v)) (Icc 0 S) t

variable {ε S T B D t : ℝ} {a w r g e : Gas}

/-- A shorter interval uses the same profile and the same bounds. -/
theorem Profile.mono (h : Profile ε S B a w r) (hle : T ≤ S) : Profile ε T B a w r where
  coeff := h.coeff.mono hle
  leading := h.leading.mono hle
  next := h.next.mono hle
  zero t ht := h.zero t (Icc_subset_Icc le_rfl hle ht)
  flow t ht y v :=
    (h.flow t (Icc_subset_Icc le_rfl hle ht) y v).mono (Icc_subset_Icc le_rfl hle)

/-- The source at one time, with the quadratic and the mixed collisions
denoted by `q` and `p` respectively. The sign of `linear` is minus half L. -/
def drive (ε : ℝ) (u q p w r : Phase → ℝ) : Phase → ℝ := fun z =>
  2 * ε⁻¹ ^ 2 * linear u z + ε⁻¹ * (q z + 2 * p z) - (w z + ε * r z)

/-- The undifferentiated right-hand side in the error equation. -/
def source (ε : ℝ) (e a w r : Gas) : Series := fun t =>
  drive ε (jet [] e t) (collision (jet [] e t) (jet [] e t))
    (collision (jet [] a t) (jet [] e t)) (jet [] w t) (jet [] r t)

private theorem expand {f b : Series} (hf : Strip S f) (hb : Strip S b)
    (hd : Strip S (f - b)) (ht : t ∈ Icc 0 S) (z : Phase) :
    linear (f t) z - linear (b t) z = linear ((f - b) t) z ∧
    collision (f t) (f t) z - collision (b t) (b t) z =
      collision ((f - b) t) ((f - b) t) z + 2 * collision (b t) ((f - b) t) z := by
  have hm := (maxwell_step S 0).src
  unfold linear collision Γ
  rw [← integral_sub (hm.integrable hf ht _ _) (hm.integrable hb ht _ _),
    ← integral_sub (hf.integrable hf ht _ _) (hb.integrable hb ht _ _),
    ← integral_const_mul 2, ← integral_add (hd.integrable hd ht _ _)
      ((hb.integrable hd ht _ _).const_mul 2)]
  constructor
  all_goals
    refine integral_congr_ae (ae_of_all _ fun _ => ?_)
    simp only [gammaTerm, QplusTerm, atX, Pi.sub_apply]
    ring

/-- The exact error evolves with the two collision terms, the linearized
dissipation and the two printed residuals. -/
theorem Profile.difference (h : Profile ε S B a w r) (hg : Fluctuation ε S g) :
    ∃ D, Controlled S (g - a) D ∧
      Evolves ε S (jet [] (g - a)) (source ε (g - a) a w r) := by
  obtain ⟨_,hf⟩ := hg.controlled
  have he := hf.sub h.coeff
  refine ⟨_,he,?_⟩
  intro t ht z
  refine ((hg.flow t ht z.1 z.2).sub (h.flow t ht z.1 z.2)).congr_deriv ?_
  have hl : ([] : List (Fin 3)).length ≤ 6 := by decide
  let y := (freeX ε t z.1 z.2,z.2)
  obtain ⟨hu,hv⟩ := expand (hf.strip hl) (h.coeff.strip hl) (he.strip hl) ht y
  let f := jet [] g
  let b := jet [] a
  change (ε⁻¹ * collision (f t) (f t) y + 2 * ε⁻¹ ^ 2 * linear (f t) y) -
    (ε⁻¹ * collision (b t) (b t) y + 2 * ε⁻¹ ^ 2 * linear (b t) y +
      (jet [] w t y + ε * jet [] r t y)) =
    drive ε ((f - b) t) (collision ((f - b) t) ((f - b) t))
      (collision (b t) ((f - b) t)) (jet [] w t) (jet [] r t) y
  unfold drive
  rw [← hu,← hv]
  ring

/-- The differentiated source uses derivatives of each full collision
and commutes spatial derivatives through the linear operator. -/
def terms (ε : ℝ) (e w r : Gas) (q p : H2.Index → Series) (i : H2.Index) : Series :=
  fun t => drive ε (derivatives e t i) (q i t) (p i t)
    (derivatives w t i) (derivatives r t i)

variable {p q : H2.Index → Series}

private theorem order (i : H2.Index) : i.val.length ≤ 6 :=
  (mem_words.mp i.property).trans (by decide : 2 ≤ 6)

/-- All derivatives through order two are realized by the displayed terms. -/
theorem Profile.chain (h : Profile ε S B a w r) (he : Controlled S e D)
    (hq : CollisionJets S e e q) (hp : CollisionJets S a e p) (i : H2.Index) :
    Chain S i.val (source ε e a w r) (terms ε e w r q p i) :=
  (((he.chain (order i)).linearise.scale (2 * ε⁻¹ ^ 2)).add
    (((hq.chain i).add ((hp.chain i).scale 2)).scale ε⁻¹)).sub
      ((h.leading.chain (order i)).add ((h.next.chain (order i)).scale ε))

/-- All source terms are uniformly square integrable for the fixed gas
and mean free path. This qualitative bound permits time differentiation. -/
theorem Profile.square (h : Profile ε S B a w r) (he : Controlled S e D)
    (hq : CollisionJets S e e q) (hp : CollisionJets S a e p) :
    ∃ K : ℝ, ∀ i, ∀ t ∈ Icc 0 S, SquareBound phaseVolume (terms ε e w r q p i t) K := by
  obtain ⟨_,hq'⟩ := hq.square
  obtain ⟨_,hp'⟩ := hp.square
  exact ⟨_,fun i t ht =>
    ((((he.square (order i) ht).linear.scale (2 * ε⁻¹ ^ 2)).add
      (((hq' i t ht).add ((hp' i t ht).scale 2)).scale ε⁻¹)).sub
        ((h.leading.square (order i) ht).add ((h.next.square (order i) ht).scale ε)))⟩

/-- The actual error equation implies the exact spatial energy derivative. -/
theorem Profile.derivative (h : Profile ε S B a w r) (he : Controlled S e D)
    (hd : Evolves ε S (jet [] e) (source ε e a w r))
    (hq : CollisionJets S e e q) (hp : CollisionJets S a e p) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => E e s ^ 2)
      (2 * pair (derivatives e t) (snapshot (terms ε e w r q p) t)) (Icc 0 S) t := by
  obtain ⟨_,hbound⟩ := h.square he hq hp
  exact derivative_E he hd (h.chain he hq hp) hbound ht

end BoltzmannBlowup.Fluid.GapEnergy
