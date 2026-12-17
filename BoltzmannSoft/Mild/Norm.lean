module

public import BoltzmannSoft.Mild.General

/-!
# The weighted supremum estimates for the positive iteration

In §2.2, `eq:map` (2.4), `weightedDistance` is the pointwise
supremum of |f−g|/W. Its finiteness on the ball follows directly from
the envelope bounds. `positiveMap_lipschitz` gives the coefficient
before smallness is imposed. `existsUnique_mildFixedPoint` concerns
pointwise equality in the iteration ball. The larger uniqueness class
in Theorem 1 is handled separately by the positive-part comparison.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannSoft

/-- The pointwise W-weighted distance, used on pairs in a common ball.
The values used in the iteration vanish outside the chosen interval. -/
def weightedDistance (k : Kernel) (f g : Gas) : ℝ :=
  ⨆ z : ℝ × Vel × Vel, |f z.1 z.2.1 z.2.2 - g z.1 z.2.1 z.2.2| /
    envelope k z.1 z.2.1 z.2.2

variable {k : Kernel} {R d D : ℝ} {a : Vel → Vel → ℝ} {f g : Gas}

/-- Passage from the pointwise distance bound to the actual supremum. -/
theorem GasGap.distance_le (h : GasGap k D f g) : weightedDistance k f g ≤ D :=
  ciSup_le fun z => (div_le_iff₀ (envelope_pos k z.1 z.2.1 z.2.2)).mpr (h ..)

/-- Two nonnegative elements of the radius-R ball differ by at most R W. -/
theorem GasBall.gap (hf : GasBall k R f) (hg : GasBall k R g) : GasGap k R f g := by
  intro t x v
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hg.nonneg ..)).trans (hf.le ..),
    (sub_le_self _ (hf.nonneg ..)).trans (hg.le ..)⟩

/-- On a common ball, the supremum bounds every normalised evaluation. -/
theorem GasBall.distance_gap (hf : GasBall k R f) (hg : GasBall k R g) :
    GasGap k (weightedDistance k f g) f g := by
  let F := fun z : ℝ × Vel × Vel => |f z.1 z.2.1 z.2.2 - g z.1 z.2.1 z.2.2| /
    envelope k z.1 z.2.1 z.2.2
  have hb : BddAbove (range F) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (div_le_iff₀ (envelope_pos k z.1 z.2.1 z.2.2)).mpr (hf.gap hg ..)
  intro t x v
  exact (div_le_iff₀ (envelope_pos k t x v)).mp (le_ciSup hb (t,x,v))

/-- The pointwise formulation and the supremum formulation coincide. -/
theorem GasBall.gap_iff (hf : GasBall k R f) (hg : GasBall k R g) :
    GasGap k D f g ↔ weightedDistance k f g ≤ D :=
  ⟨GasGap.distance_le, fun h t x v => (hf.distance_gap hg t x v).trans
    (mul_le_mul_of_nonneg_right h (envelope_pos ..).le)⟩

/-- The weighted distance is nonnegative. -/
theorem GasBall.distance_nonneg (hf : GasBall k R f) (hg : GasBall k R g) :
    0 ≤ weightedDistance k f g :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf.distance_gap hg 0 0 0))
    (envelope_pos ..)

/-- The pointwise supremum distinguishes representatives, including on the focus slice. -/
theorem GasBall.distance_eq_zero (hf : GasBall k R f) (hg : GasBall k R g) :
    weightedDistance k f g = 0 ↔ f = g := by
  constructor
  · intro h
    funext t x v
    have hu := hf.distance_gap hg t x v
    rw [h, zero_mul] at hu
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)
  · rintro rfl
    exact le_antisymm (GasGap.distance_le (fun _ _ _ => by simp)) (hf.distance_nonneg hf)

/-- Image estimate d + 4 C d² from §2.2 in the pointwise weighted norm. -/
theorem positiveMap_norm (ha : AdmissibleDatum k d a) (hd : 0 < d) (hf : GasBall k (2*d) f) :
    weightedDistance k (positiveMap k a f) 0 ≤ d + 4 * SmallData.lineConstant k * d ^ 2 := by
  apply GasGap.distance_le
  intro t x v
  simpa only [Pi.zero_apply, sub_zero] using (positiveMap_radius ha hd f hf).abs_le t x v

/-- The uniform Lipschitz estimate for the damping factor, even across the focus. -/
theorem GasBall.attenuation_lipschitz (hf : GasBall k R f) (hg : GasBall k R g)
    {u t : ℝ} (hu : 0 ≤ u) (ht : inTime k t) (x v : Vel) :
    |attenuation k f u t x v - attenuation k g u t x v| ≤
      SmallData.lineConstant k * weightedDistance k f g :=
  attenuation_lipschitz_on t k hf.1 hg.1 (fun s _ => hf.nonneg s) (fun s _ => hg.nonneg s)
    (hf.bound_on t) (hg.bound_on t) (fun s _ => hf.distance_gap hg s)
    (hf.distance_nonneg hg) hu le_rfl x v ht

/-- Uniform Lipschitz factor 5 C d + 4 C² d² before imposing smallness. -/
theorem positiveMap_lipschitz (ha : AdmissibleDatum k d a) (hd : 0 < d)
    (hf : GasBall k (2*d) f) (hg : GasBall k (2*d) g) :
    weightedDistance k (positiveMap k a f) (positiveMap k a g) ≤
      mapFactor k d * weightedDistance k f g :=
  (positiveMap_gap ha hd f g hf hg _ (hf.distance_nonneg hg) (hf.distance_gap hg)).distance_le

/-- Equality of any two fixed points in the small positive Borel ball. -/
theorem IsPositiveSolution.eq_of_fixed (hf : IsPositiveSolution k d a f)
    (hg : IsPositiveSolution k d a g) (ha : AdmissibleDatum k d a)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) : f = g := by
  have hn := hf.1.distance_nonneg hg.1
  have hc := (positiveMap_contract ha hd hs f g hf.1 hg.1 _ hn
    (hf.1.distance_gap hg.1)).distance_le
  rw [hf.2, hg.2] at hc
  exact (hf.1.distance_eq_zero hg.1).mp (by linarith only [hn,hc])

/-- The pointwise Picard limit is the only fixed point in the stated ball. -/
theorem existsUnique_mildFixedPoint (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    ∃! f : Gas, IsMildFixedPoint k d f := by
  have hf := focused_fixedPoint k hd hs
  exact ⟨focused k d, hf, fun _ hg =>
    IsPositiveSolution.eq_of_fixed hg hf (admissible_datum k hd) hd hs⟩

end BoltzmannSoft
