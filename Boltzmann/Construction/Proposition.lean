module

public import Boltzmann.Construction.All
public import Boltzmann.Limit.Weight
public import Boltzmann.Limit.InitialData

/-!
# Proposition 3 (`prop:uniform`), estimates uniform in the regularisation

This gives all three inequalities of (4.6) `eq:uniform` for the analytic initial
datum. The middle one uses the derivative within the time slab, so it includes
the one-sided derivatives at times zero and two. The estimates extend to every
positive regularisation index.

Main declaration
* `proposition_uniform`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Geometry

variable {p γ s ε₀ : ℝ} {N : Bool} {A : AngularLaw s N} {U : WordConstants}

/-- Uniform source estimate for the exact commuted equation, also at
the endpoints of the slab. -/
theorem UniformEstimates.source (hu : UniformEstimates p γ s A U ε₀)
    (hp : Parameters p γ s N) (I : List TransportField) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {f : Gas},
      Development p γ s A U ε n T f → ε ≤ ε₀ → ∀ t ∈ Icc (0 : ℝ) T, t ≠ 1 →
      SourceBound p (collisionWeight p γ s A) t (C * ε^2) (commutedSource γ A n I f) := by
  let P := KernelExpr.expand 0 I
  obtain ⟨K,hK,hk⟩ := P.source_bound hp A
  obtain ⟨D,hD,hd⟩ := uniformWord_through (m := P.depth + if N then 2 else 0)
    (fun J _ => hu J)
  refine ⟨K * D ^ 2, by positivity, ?_⟩
  intro ε n T f h hs t ht ht'
  rw [mul_assoc K, ← mul_pow]
  exact hk h ht ht' (mul_pos hD h.amplitude).le (hd h hs t ht)

/-- Proposition 3. There is one small-amplitude threshold, and the
constants for each ordered word are uniform in the amplitude and n.
Here `F ε n` is a nonnegative solution with the precise regularised
collision law and the specified initial data on the full slab. -/
theorem proposition_uniform (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ F : Ioc (0 : ℝ) ε₀ → {n : ℕ // 0 < n} → Gas,
    (∀ ε n, Regularized p (radialApprox γ (n.val : ℝ)) (A.μn n.val)
      (datum p ε.val) 2 (F ε n)) ∧
    (∀ I : List TransportField, ∃ C : ℝ, 0 < C ∧
      ∀ ε n, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
        |word I (F ε n) t x v| ≤ C * ε.val * W p t x v ∧
        (t ≠ 1 → ∃ r : ℝ,
          HasDerivWithinAt (fun b => word I (F ε n) b (x + (b-t) • v) v)
            r (Icc 0 2) t ∧
          |r| ≤ C * ε.val^2 * collisionWeight p γ s A t x v * W p t x v) ∧
        |word I (F ε n - free p ε.val) t x v| ≤ C * ε.val^2 * W p t x v) := by
  obtain ⟨U,_,hg⟩ := weightedData_exists hp.p_gt
  obtain ⟨e,he,hu⟩ := uniform_estimates hp A U
  let B := Ioc (0 : ℝ) e
  let P := {n : ℕ // 0 < n}
  have hdata (ε : B) := (hg ε.val ε.property.1).1
  choose F hF using fun (ε : B) (n : P) =>
    hu.regularized hp ε.property.1 ε.property.2 (hdata ε) n.property
  have hw := hu.family hp (e := fun a : B × P => a.1.val) (n := fun a => a.2.val)
    (g := fun a => datum p a.1.val) (F := fun a => F a.1 a.2)
    (fun a => a.1.property.1) (fun a => a.1.property.2) (fun a => hdata a.1)
    (fun a => a.2.property) (fun a => hF a.1 a.2)
  have herror := hw.error_of_weight (G := fun a : B × P => free p a.1.val)
    (transportWeight_collisionWeight hp A) (fun a : B × P => free_phase_smooth p a.1.val)
    (fun a : B × P => free_line_eq p a.1.val)
    (fun a => funext fun x => funext fun v => (hF a.1 a.2).initial x v)
  refine ⟨e,he,F,hF,fun I => ?_⟩
  obtain ⟨C,hC,h₁⟩ := hu I
  obtain ⟨D,hD,h₂⟩ := hu.source hp I
  obtain ⟨J,hJ,h₃⟩ := herror I
  refine ⟨C+D+J,by positivity,fun ε n t ht x v => ?_⟩
  have hε := ε.property.1
  have H := (hF ε n).development hp n.property hε (by norm_num) (hdata ε)
  have hW := W_pos p t x v
  have hE := zero_le_one.trans (one_le_collisionWeight p γ s A t x v)
  refine ⟨((h₁ H ε.property.2 t ht).mono
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+D+J) hε.le)) x v, ?_, ?_⟩
  · intro ht'
    refine ⟨commutedSource γ A n.val I (F ε n) t x v, ?_, ?_⟩
    · have hh := H.derivative I t ht (x - t • v) v
      rw [sub_add_cancel] at hh
      convert hh using 1
      funext b
      rw [sub_smul, sub_add_eq_add_sub, add_sub_assoc]
    · exact (h₂ H ε.property.2 t ht ht' x v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : D ≤ C+D+J) (sq_nonneg _)) hE) hW.le)
  · refine (h₃ (ε,n) t ht x v).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : J ≤ C+D+J) (sq_nonneg _)) hW.le

end Boltzmann
