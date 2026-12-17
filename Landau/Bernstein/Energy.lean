module

public import Landau.Bernstein.Diffusion
public import Landau.Bernstein.Words
public import Landau.Data.Analytic
public import Landau.Construction.Estimates

/-!
# Normalised derivatives and Bernstein energy

Definitions of F, Sₖ and Gₖ² in §3.2 and the energy identity following
`eq:comm`. Every ordered word is included, so a replacement of one
derivative by a coordinate of Y is already measured by the same energy.
`energy_identity` separates the damping and the sum of gradient squares
from all lower order terms. `normBound_of_energy` converts the scalar
estimate back to `eq:norm`.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff
namespace Landau.Bernstein

/-- The words of orders zero through k, indexed by length and positions. -/
abbrev Index (k : ℕ) := Σ m : Fin (k + 1), Word m.val

/-- Index a word by a known upper bound on its order. -/
def indexOf {n k : ℕ} (hn : n ≤ k) (I : Word n) : Index k :=
  ⟨⟨n, Nat.lt_succ_of_le hn⟩, I⟩

/-- Recover the order constraint from the finite index. -/
theorem index_le {k : ℕ} (i : Index k) : i.1.val ≤ k := Nat.le_of_lt_succ i.1.isLt

/-- The weight pⱼ, as a function of the phase point. -/
def pWeight (j : ℕ) (s : ℝ) (q : Phase) : ℝ := weight j s q.1 q.2

/-- The denominator of a normalised derivative never vanishes. -/
theorem pWeight_pos (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (q : Phase) : 0 < pWeight j s q :=
  weight_pos j hs q.1 q.2

/-- The phase weight is smooth for every fixed time. -/
theorem pWeight_smooth (j : ℕ) (s : ℝ) : ContDiff ℝ ∞ (pWeight j s) :=
  (weight_contDiff j s).of_le (by simp)

/-- The initial profile is smooth as a phase-space function. -/
theorem initial_smooth : ContDiff ℝ ∞ initial := P_contDiff.of_le (by simp)

/-- The normalised derivative Fᵢ = 𝒟ᴵH/pⱼ. The input H denotes the perturbation. -/
def component {n : ℕ} (I : Word n) (s : ℝ) (H : Phase → ℝ) (q : Phase) : ℝ :=
  mixed I s H q / pWeight (wCount I) s q

/-- Sₖ, a sum of squares of normalised derivatives. -/
def energy (k : ℕ) (s : ℝ) (H : Phase → ℝ) (q : Phase) : ℝ :=
  ∑ i : Index k, component i.2 s H q ^ 2

/-- Gₖ², the sum of the gradient squares in the diffusion matrix. -/
def dissipation (k : ℕ) (s : ℝ) (A : Mat) (H : Phase → ℝ) (q : Phase) : ℝ :=
  ∑ i : Index k, form A (yGrad s (component i.2 s H) q) (yGrad s (component i.2 s H) q)

/-- Damping rate j/(sλ) on the left of (3.4). -/
def damping (j : ℕ) (s : ℝ) (q : Phase) : ℝ := (j : ℝ) / (s * lam s q.1 q.2)

/-- Time derivative of a component when ∂ₜH = V. The sign of `damping` results
from differentiating both the word and its weight. -/
def componentDt {n : ℕ} (I : Word n) (s : ℝ) (H V : Phase → ℝ) (q : Phase) : ℝ :=
  mixed I s V q / pWeight (wCount I) s q - damping (wCount I) s q * component I s H q

/-- Time derivative of the energy when ∂ₜH = V. -/
def energyDt (k : ℕ) (s : ℝ) (H V : Phase → ℝ) (q : Phase) : ℝ :=
  ∑ i : Index k, 2 * component i.2 s H q * componentDt i.2 s H V q

/-- The terms of the commuted equation after removing the principal part and damping. -/
def residual {n : ℕ} (I : Word n) (ε s : ℝ) (A : Mat) (H V : Phase → ℝ) (q : Phase) : ℝ :=
  mixed I s V q / pWeight (wCount I) s q - ε * diffuse s A (component I s H) q

variable {k n : ℕ} {s a ε : ℝ} {A : Mat} {q : Phase} {H V : Phase → ℝ}

/-- Recover the full weighted derivative. -/
theorem mixed_eq_weight_mul (I : Word n) (hs : 0 ≤ s) (H : Phase → ℝ) :
    mixed I s H = fun q => pWeight (wCount I) s q * component I s H q := by
  funext q
  exact (mul_div_cancel₀ _ (pWeight_pos (wCount I) hs q).ne').symm

/-- Smoothness of a normalised derivative. -/
theorem component_smooth (I : Word n) (hs : 0 ≤ s) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (component I s H) :=
  (mixed_smooth I s hH).div (pWeight_smooth _ s) (fun q => (pWeight_pos _ hs q).ne')

/-- Smoothness of the sum of squares. -/
theorem energy_smooth (k : ℕ) (hs : 0 ≤ s) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (energy k s H) :=
  ContDiff.sum fun i _ => (component_smooth i.2 hs hH).pow 2

/-- The damping is favourable. -/
theorem damping_nonneg (j : ℕ) (hs : 0 ≤ s) (q : Phase) : 0 ≤ damping j s q :=
  div_nonneg (Nat.cast_nonneg j) (mul_nonneg hs (zero_le_one.trans (one_le_lam hs _ _)))

/-- Each component square is bounded by the energy, with the prescribed order. -/
theorem component_sq_le_energy (hn : n ≤ k) (I : Word n) (s : ℝ) (H : Phase → ℝ) (q : Phase) :
    component I s H q ^ 2 ≤ energy k s H q := by
  exact Finset.single_le_sum (f := fun i : Index k => component i.2 s H q ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (indexOf hn I))

/-- A bound on the sum of squares bounds every normalised derivative at that point. -/
theorem abs_component_le (hn : n ≤ k) (I : Word n) (ha : 0 ≤ a)
    (h : energy k s H q ≤ a ^ 2) : |component I s H q| ≤ a :=
  abs_le_of_sq_le_sq (le_trans (component_sq_le_energy hn I s H q) h) ha

/-- Extract a bound on the original mixed derivative at one point. -/
theorem abs_mixed_le_of_energy (hn : n ≤ k) (I : Word n) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (h : energy k s H q ≤ a ^ 2) :
    |mixed I s H q| ≤ a * weight (wCount I) s q.1 q.2 := by
  have hh := abs_component_le hn I ha h
  rw [component, abs_div, abs_of_pos (pWeight_pos _ hs q)] at hh
  exact (div_le_iff₀ (pWeight_pos _ hs q)).mp hh

/-- The uniform energy estimate implies the exact weighted seminorm bound of §2. -/
theorem normBound_of_energy (hs : 0 ≤ s) (ha : 0 ≤ a)
    (h : ∀ q, energy k s H q ≤ a ^ 2) : NormBound k s a H :=
  fun _ hn I q => abs_mixed_le_of_energy hn I hs ha (h q)

/-- A low order bound by one half gives the lower bound used in (2.6). -/
theorem lower_of_energy (hs : 0 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    {g : Phase → ℝ} (h : energy k s (g - initial) q ≤ a ^ 2) :
    P q.1 q.2 / 2 ≤ g q := by
  have hh := abs_mixed_le_of_energy (Nat.zero_le k) ![] hs ha h
  simp only [mixed_zero, Pi.sub_apply, initial, weight, wCount_empty, pow_zero, mul_one] at hh
  linarith only [(abs_le.mp hh).1, mul_le_mul_of_nonneg_right ha' (P_pos q.1 q.2).le]

/-- Nonnegativity of Gₖ². -/
theorem dissipation_nonneg (hA : A.PosSemidef) (k : ℕ) (s : ℝ) (H : Phase → ℝ) (q : Phase) :
    0 ≤ dissipation k s A H q := Finset.sum_nonneg fun _ _ => form_nonneg hA _

/-- Each measured gradient square is bounded by Gₖ². -/
theorem form_component_le_dissipation (hn : n ≤ k) (I : Word n) (hA : A.PosSemidef)
    (s : ℝ) (H : Phase → ℝ) (q : Phase) :
    form A (yGrad s (component I s H) q) (yGrad s (component I s H) q) ≤ dissipation k s A H q :=
  by
    have he (i : Index k) :
        form A (yGrad s (component i.2 s H) q) (yGrad s (component i.2 s H) q) ≤
          dissipation k s A H q :=
      Finset.single_le_sum
        (f := fun z : Index k =>
          form A (yGrad s (component z.2 s H) q) (yGrad s (component z.2 s H) q))
        (fun z _ => form_nonneg hA (yGrad s (component z.2 s H) q)) (Finset.mem_univ i)
    simpa only [indexOf] using he (indexOf hn I)

/-- The exact parabolic sum-of-squares identity for the perturbation. -/
theorem energy_identity (k : ℕ) (hs : 0 ≤ s) (hA : A.PosSemidef)
    (hH : ContDiff ℝ ∞ H) (V : Phase → ℝ) (ε : ℝ) (q : Phase) :
    energyDt k s H V q - ε * diffuse s A (energy k s H) q =
      (∑ i : Index k, (2 * component i.2 s H q * residual i.2 ε s A H V q -
        2 * damping (wCount i.2) s q * component i.2 s H q ^ 2)) -
      2 * ε * dissipation k s A H q := by
  have hd (i : Index k) : ContDiff ℝ 2 (component i.2 s H) :=
    (component_smooth _ hs hH).of_le (by simp)
  unfold energy
  rw [diffuse_sum s A (fun i : Index k => fun p => component i.2 s H p ^ 2) _
    (fun i _ => (hd i).pow 2)]
  simp only [energyDt, dissipation, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diffuse_sq hA s (hd i)]
  unfold componentDt residual
  ring

end Landau.Bernstein
