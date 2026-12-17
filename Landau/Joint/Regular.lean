module

public import Landau.Construction.Estimates
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Joint derivatives with polynomial losses

The time differentiation at the end of §3 (`sec:construction`)
takes place on closed pre-focusing slabs. In this file the domain of
differentiation is fixed, including the initial face. Polynomial estimates
may depend on the upper time T of the smaller slab in each estimate.

The weight w will be P for the solution and its derivatives, and one for
the diffusion matrix. The latter need only have polynomial growth because
each term of the equation also contains a factor with weight P.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Joint

/-- Time and phase space with the product norm. -/
abbrev Space := ℝ × Phase

/-- The domain of the solution, with the initial face included. -/
def domain : Set Space := Ico 0 1 ×ˢ univ

/-- Relative derivatives are unique at every point, including time zero. -/
theorem unique : UniqueDiffOn ℝ domain :=
  (uniqueDiffOn_Ico _ _).prod uniqueDiffOn_univ

/-- Membership of the domain follows from a closed slab estimate. -/
theorem mem_domain {T : ℝ} {z : Space} (hT : T ∈ Ico (0 : ℝ) 1)
    (hz : z.1 ∈ Icc 0 T) : z ∈ domain := ⟨⟨hz.1, hz.2.trans_lt hT.2⟩, mem_univ _⟩

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {w v : Phase → ℝ} {m : ℕ}

/-- A bound up to a polynomial in phase space, uniform on each slab. -/
def Growth (w : Phase → ℝ) (f : Space → E) : Prop :=
  ∀ T ∈ Ico (0 : ℝ) 1, ∃ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ z : Space, z.1 ∈ Icc 0 T → ‖f z‖ ≤ A * (1 + ‖z.2‖) ^ k * w z.2

/-- Joint smoothness to order m and the corresponding weighted estimates. -/
structure Regular (m : ℕ) (w : Phase → ℝ) (f : Space → E) : Prop where
  /-- Differentiability in time and space. -/
  cont : ContDiffOn ℝ m f domain
  /-- Polynomial losses at each joint order. -/
  bound : ∀ k ≤ m, Growth w (iteratedFDerivWithin ℝ k f domain)

namespace Growth

section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

variable {f g : Space → E}

/-- Comparison on the domain suffices. -/
theorem dominated {h : Space → F} (hf : Growth w f)
    (he : ∀ z ∈ domain, ‖h z‖ ≤ ‖f z‖) : Growth w h := by
  intro T hT
  obtain ⟨k, A, hA, hb⟩ := hf T hT
  exact ⟨k, A, hA, fun z hz => (he z (mem_domain hT hz)).trans (hb z hz)⟩

/-- Enlarging the weight preserves the bound. -/
theorem mono (hf : Growth w f) (hw : ∀ q, w q ≤ v q) : Growth v f := by
  intro T hT
  obtain ⟨k, A, hA, hb⟩ := hf T hT
  exact ⟨k, A, hA, fun z hz => (hb z hz).trans (mul_le_mul_of_nonneg_left
    (hw z.2) (by positivity))⟩

/-- The zero function satisfies every weighted bound. -/
theorem zero : Growth w (fun _ => (0 : E)) :=
  fun _ _ => ⟨0, 0, le_rfl, fun _ _ => by simp⟩

/-- Uniform boundedness implies polynomial growth. -/
theorem of_bound {C : ℝ} (hC : 0 ≤ C) (hf : ∀ z ∈ domain, ‖f z‖ ≤ C) :
    Growth 1 f :=
  fun _ hT => ⟨0, C, hC, fun z hz => by simpa using hf z (mem_domain hT hz)⟩

private theorem increase {x y t : ℝ} {k : ℕ} (l : ℕ) (ht : 1 ≤ t) (h : 0 ≤ x)
    (b : x ≤ y * t ^ k) : x ≤ y * t ^ (k + l) := by
  rw [pow_add, ← mul_assoc]
  exact (le_mul_of_one_le_right h (one_le_pow₀ ht)).trans
    (mul_le_mul_of_nonneg_right b (pow_nonneg (zero_le_one.trans ht) _))

/-- Sums still have polynomial growth. -/
theorem add (hf : Growth w f) (hg : Growth w g) :
    Growth w (fun z => f z + g z) := by
  intro T hT
  obtain ⟨k, A, hA, h₁⟩ := hf T hT
  obtain ⟨l, B, hB, h₂⟩ := hg T hT
  refine ⟨k + l, A + B, add_nonneg hA hB, fun z hz => (norm_add_le _ _).trans ?_⟩
  rw [add_mul, add_mul]
  have he : 1 ≤ 1 + ‖z.2‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h₃ := h₁ z hz
  have h₄ := h₂ z hz
  rw [mul_right_comm] at h₃ h₄
  rw [mul_right_comm A, mul_right_comm B]
  exact add_le_add (increase l he (norm_nonneg _) h₃)
    (by rw [add_comm k l]; exact increase k he (norm_nonneg _) h₄)

end

variable {f : Space → E}

/-- A bilinear operation preserves a weight on one factor when the
other factor grows at most polynomially. -/
theorem bilinear {h : Space → F} (hf : Growth 1 f) (hh : Growth w h)
    (B : E →L[ℝ] F →L[ℝ] G) : Growth w (fun z => B (f z) (h z)) := by
  intro T hT
  obtain ⟨k, A, hA, h₁⟩ := hf T hT
  obtain ⟨l, C, hC, h₂⟩ := hh T hT
  refine ⟨k + l, ‖B‖ * A * C, by positivity, fun z hz => ?_⟩
  refine (B.le_opNorm₂ _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ z hz) (norm_nonneg B))
    (h₂ z hz) (norm_nonneg _) (by simp only [Pi.one_apply]; positivity)).trans_eq ?_
  simp only [Pi.one_apply, pow_add]
  ring

end Growth

namespace Regular

variable {f g : Space → E}

/-- Weighted estimate on the function itself. -/
theorem growth (hf : Regular m w f) : Growth w f :=
  (hf.bound 0 (Nat.zero_le _)).dominated (fun _ _ => by rw [norm_iteratedFDerivWithin_zero])

/-- Joint regularity at order zero. -/
theorem base (hc : ContinuousOn f domain) (hb : Growth w f) : Regular 0 w f := by
  refine ⟨by simpa using hc, fun k hk => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hk
  exact hb.dominated (fun _ _ => by rw [norm_iteratedFDerivWithin_zero])

/-- Restrict the number of derivatives considered. -/
theorem lower (hf : Regular (m + 1) w f) : Regular m w f :=
  ⟨hf.cont.of_le (by simp), fun k hk => hf.bound k (hk.trans (Nat.le_succ _))⟩

/-- A larger weight is allowed at each derivative order. -/
theorem mono (hf : Regular m w f) (hw : ∀ q, w q ≤ v q) : Regular m v f :=
  ⟨hf.cont, fun k hk => (hf.bound k hk).mono hw⟩

/-- Only values on the domain matter. -/
theorem congr (hf : Regular m w f) (he : ∀ z ∈ domain, g z = f z) : Regular m w g :=
  ⟨hf.cont.congr he, fun k hk => (hf.bound k hk).dominated fun _ hz =>
    le_of_eq (congrArg norm (iteratedFDerivWithin_congr (fun _ => he _) hz k))⟩

/-- The first derivative has one less order of joint regularity. -/
theorem deriv (hf : Regular (m + 1) w f) :
    Regular m w (fderivWithin ℝ f domain) := by
  refine ⟨hf.cont.fderivWithin unique (by simp), fun k hk => ?_⟩
  exact (hf.bound (k + 1) (Nat.succ_le_succ hk)).dominated fun _ hz =>
    le_of_eq (norm_iteratedFDerivWithin_fderivWithin unique hz)

/-- Derivative at points of the closed initial face or the open interior. -/
theorem hasDeriv (hf : Regular (m + 1) w f) (z : Space) (hz : z ∈ domain) :
    HasFDerivWithinAt f (fderivWithin ℝ f domain z) domain z :=
  (hf.cont.differentiableOn (by simp) z hz).hasFDerivWithinAt

/-- Upgrade by one derivative using any family of relative derivatives
with the required regularity and estimates. -/
theorem step {D : Space → Space →L[ℝ] E} (hb : Growth w f)
    (hd : ∀ z ∈ domain, HasFDerivWithinAt f (D z) domain z)
    (hD : Regular m w D) : Regular (m + 1) w f := by
  have h' : Regular m w (fderivWithin ℝ f domain) :=
    hD.congr (fun z hz => (hd z hz).fderivWithin (unique z hz))
  constructor
  · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin unique]
    exact ⟨fun z hz => (hd z hz).differentiableWithinAt, by simp, h'.cont⟩
  · rintro (_ | k) hk
    · exact hb.dominated (fun _ _ => by rw [norm_iteratedFDerivWithin_zero])
    · exact (h'.bound k (Nat.le_of_succ_le_succ hk)).dominated fun _ hz =>
        le_of_eq (norm_iteratedFDerivWithin_fderivWithin unique hz).symm

end Regular
end Landau.Joint
