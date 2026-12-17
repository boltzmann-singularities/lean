module

public import Boltzmann.Fast.Commute
public import Boltzmann.Construction.Bilinear
public import Boltzmann.Geometry.Envelope

/-!
# The commuted collision estimate at integrable time orders

In the induction for `eq:approx` (1.3) in §5, the bilinear estimate
`eq:bilin` from §4 combines with `eq:commute` and E ≤ C V. This
yields the full family of bounds after an arbitrary transport word.

See `Fast.pair_envelope` and `Fast.pair_control`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {α : Type*} {ε : α → ℝ} {F G : α → Gas} {i j : ℕ}
  {p γ s : ℝ} {N : Bool}

/-- Identification of the geometric envelope in the operator estimate. -/
theorem collisionWeight_eq_envelope (p γ : ℝ) (L : AngularLaw s N) :
    collisionWeight p γ s L = Geometry.envelope p γ L := by
  cases N
  · rfl
  · rw [collisionWeight_noncutoff, Geometry.envelope_noncutoff]

/-- One pair has the quadratic amplitude bound after allowing one extra
power of the bracket for E. -/
theorem pair_envelope (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hij : i + j < k p γ s) (hε : ∀ a, 0 ≤ ε a)
    (hf : Control (timeWeight p i ε) F) (hg : Control (timeWeight p j ε) G) :
    Envelope (timeWeight p (i + j + 1) (fun a => ε a ^ 2))
      (fun a => pair γ L.μ (F a) (G a)) := by
  have hk : 1 ≤ k p γ s := by omega
  have hi : i + j ≤ ell p γ s := by unfold ell; omega
  obtain ⟨B, hB, hE⟩ := Geometry.envelope_le hp L hk
  obtain ⟨C, hC, hb⟩ := bilinear_bound hp L j
  obtain ⟨D, hD, hF⟩ := hf.words []
  obtain ⟨A, hA, hG⟩ := hg.uniform (timeWeight_nonneg hε p j) 2
  refine ⟨C * D * A * B, by positivity, fun a t ht x v => ?_⟩
  have hav := hε a
  have hV := bracket_pos v
  have hW := W_pos p t x v
  have h₁ (z : Vel) : |F a t x z| ≤ D * ε a * bracket z ^ i * W p t x z := by
    simpa only [word_nil, timeWeight, mul_assoc] using hF a t ht x z
  have h₂ (I : List TransportField) (hn : I.length ≤ if N then 2 else 0) (w : Vel) :
      |word I (G a) t x w| ≤ A * ε a * bracket w ^ j * W p t x w := by
    have hl : I.length ≤ 2 := by split at hn <;> omega
    simpa only [timeWeight, mul_assoc] using hG a t ht I hl x w
  have h := hb (μ := L.μ) (h := G a) (v := v) le_rfl ht (fun h => by omega)
    (mul_nonneg hD hav) (mul_nonneg hA hav) h₁ (hg.smooth a t ht) h₂ hi
  rw [carleman_power, collisionWeight_eq_envelope] at h
  refine h.trans ?_
  calc
    _ ≤ C * (D * ε a) * (A * ε a) * (B * bracket v) *
        bracket v ^ (i + j) * W p t x v := by
      gcongr
      exact hE t ht x v
    _ = _ := by rw [timeWeight, pow_succ]; ring

/-- Apply an arbitrary word by repeatedly replacing the innermost field
with the two input derivatives and the homogeneous-kernel correction. -/
theorem pair_control (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hij : i + j < k p γ s) (hε : ∀ a, 0 ≤ ε a)
    (hf : Control (timeWeight p i ε) F) (hg : Control (timeWeight p j ε) G) :
    Control (timeWeight p (i + j + 1) (fun a => ε a ^ 2))
      (fun a => pair γ L.μ (F a) (G a)) := by
  have hi : i < k p γ s := by omega
  have hj : j < k p γ s := by omega
  have hS := fun {F G : α → Gas} (h : Control (timeWeight p i ε) F)
    (k : Control (timeWeight p j ε) G) => pair_smooth hp L hi hj hε h k
  refine ⟨hS hf hg, fun I => ?_⟩
  induction I using List.reverseRecOn generalizing F G with
  | nil => exact pair_envelope hp L hij hε hf hg
  | append_singleton I Z ih =>
    let d := (3 + γ) * degree Z
    refine envelope_congr (envelope_add
      (envelope_add (ih (hf.act Z) hg) (ih hf (hg.act Z))) (envelope_smul (ih hf hg) d)) ?_
    intro a t ht
    let A := pair γ L.μ (Z.act (F a)) (G a)
    let B := pair γ L.μ (F a) (Z.act (G a))
    let D := pair γ L.μ (F a) (G a)
    have hA : ContDiff ℝ ∞ (atTime A t) := hS (hf.act Z) hg a t ht
    have hB : ContDiff ℝ ∞ (atTime B t) := hS hf (hg.act Z) a t ht
    have hD : ContDiff ℝ ∞ (atTime D t) := hS hf hg a t ht
    have hAB : ContDiff ℝ ∞ (atTime (A + B) t) := hA.add hB
    have hd : ContDiff ℝ ∞ (atTime (d • D) t) := (contDiff_const (c := d)).mul hD
    rw [word_last]
    symm
    refine (word_congr (pair_commutes hp L hi hj hε hf hg a ht Z) I).trans ?_
    change word I (A + B + d • D) t = _
    rw [word_add hAB hd I]
    simp only [Pi.add_apply, word_add hA hB I, word_smul hD I d]
    rfl

end Boltzmann.Fast
