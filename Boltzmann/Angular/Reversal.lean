module

public import Boltzmann.Fast.Vector
public import Boltzmann.Construction.Orders

/-!
# The term with all derivatives in the first slot

Section 4, choice of constants after `eq:cross`. The two leading
terms in the commutator must have constants independent of the number
of components. For the reversed term the first factor is estimated
as a vector. We pair with the resulting collision vector and apply
the scalar inequality to its projection.

Equation (4.8) (`eq:cross`). See `bilinear_vector` and `noncutoff_reversed`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set MeasureTheory Geometry
open scoped ContDiff

variable {p γ s : ℝ} {N : Bool}

/-- The vector-valued first slot in `eq:bilin` with arbitrary velocity
powers and any radial coefficient obeying `eq:coeff`. -/
theorem bilinear_vector (hp : Parameters p γ s N) (A : AngularLaw s N) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
    ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {ι : Type*} [Fintype ι] {x v : Vel} {i : ℕ} {Cg Ch : ℝ} {G : ι → Vel → ℝ} {h : Gas},
    0 ≤ Cg → 0 ≤ Ch → (∀ z, ‖pack G z‖ ≤ Cg * bracket z ^ i * W p t x z) →
    ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) →
    (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) → ∀ w : Vel,
      |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
    i + j ≤ ell p γ s →
    ‖pack (fun k => carleman a μ (G k) (h t x)) v‖ ≤
      C * K * Cg * Ch * collisionWeight p γ s A t x v *
        bracket v ^ (i+j) * W p t x v := by
  obtain ⟨C, hC, hb⟩ := bilinear_radial hp A j
  refine ⟨C, hC, ?_⟩
  intro μ hμ a K ha t ht ht' ι _ x v i Cg Ch G f hCg hCh hg hf hZ hij
  let Q := fun k => carleman a μ (G k) (f t x)
  have hK := ha.nonneg
  have hW := W_pos p t x v
  have hV := bracket_pos v
  have hE := zero_lt_one.trans_le (one_le_collisionWeight p γ s A t x v)
  change ‖pack Q v‖ ≤ _
  rcases (norm_nonneg (pack Q v)).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  have hpair (z : Vel) :
      |∑ k, Q k v * G k z| ≤ ‖pack Q v‖ * Cg * bracket z ^ i * W p t x z := by
    have h := abs_real_inner_le_norm (pack Q v) (pack G z)
    rw [pack_inner] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _))).trans_eq (by ring)
  apply (mul_le_mul_iff_right₀ hz).mp
  have he : ‖pack Q v‖ ^ 2 = carleman a μ (fun z => ∑ k, Q k v * G k z) (f t x) v :=
    carleman_pack_sq _ _ _ _ _
  rw [← sq, he]
  apply (le_abs_self _).trans
  exact (hb hμ ha ht ht' (by positivity) hCh hpair hf hZ hij).trans_eq (by ring)

/-- The leading term Q(G,f) paired with twice the vector G, uniformly
in its number of components and the regularisation. -/
theorem noncutoff_reversed (hp : Parameters p γ s true) (A : AngularLaw s true) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {n : ℕ}, 0 < n →
    ∀ {t M K ε Cf : ℝ} {x v : Vel} {f : Gas} {G : ι → Vel → ℝ},
    t ∈ Icc (0:ℝ) 2 → t ≠ 1 → 0 < M → 0 < K → 0 < ε → K * ε ≤ 1 → 0 ≤ Cf →
    ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) → SliceThrough p t Cf 2 f →
    (∀ i, Continuous (G i)) →
    (∀ w, ‖pack G w‖ ≤ barrier p (eta p γ s) M K ε t x w) →
    let B := barrier p (eta p γ s) M K ε t x v
    (∑ i, 2 * G i v * carleman (radialApprox γ n) (A.μn n) (G i) (f t x) v) ≤
    C * Cf * E (eta p γ s) t x v * B ^ 2 := by
  obtain ⟨C, hC, hb⟩ := bilinear_vector hp A 0
  obtain ⟨R, hR, hr⟩ := radialWord_control hp.γ_gt hp.γ_le 0
  refine ⟨2 * C * R * Real.exp 9, by positivity, ?_⟩
  intro ι _ n hn t M K ε Cf x v f G ht ht' hM hK hε hKε hCf hf hZ _ hG B
  let Q := fun i => carleman (radialApprox γ n) (A.μn n) (G i) (f t x)
  have hw := barrier_bounds hp.eta_lt_one hM.le hε.le hK.le hKε ht p x
  have hg (z : Vel) : ‖pack G z‖ ≤ M * Real.exp 9 * ε * bracket z ^ (0 : ℕ) * W p t x z := by
    simpa only [pow_zero, mul_one] using (hG z).trans (hw z).2
  have hz (I : List TransportField) (hI : I.length ≤ (if true then 2 else 0)) (w : Vel) :
      |word I f t x w| ≤ Cf * bracket w ^ (0 : ℕ) * W p t x w := by
    simpa only [pow_zero, mul_one] using hZ I hI x w
  have hq : ‖pack Q v‖ ≤
      C * R * (M * Real.exp 9 * ε) * Cf * E (eta p γ s) t x v * W p t x v := by
    simpa only [Nat.add_zero, pow_zero, mul_one, collisionWeight_noncutoff, Q,
      show radialWord γ n 0 = radialApprox γ n from rfl] using
      hb (A.μn_le n) (hr _ (Nat.cast_pos.mpr hn)) ht (fun _ => ht') (v := v)
        (by positivity) hCf hg hf hz (Nat.zero_le (ell p γ s))
  have hB : 0 < B := barrier_pos hM hε _ _ _ _ _ _
  have hE : 0 < E (eta p γ s) t x v := zero_lt_one.trans_le (one_le_E _ _ _ _)
  apply (pack_pair_le G Q v).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (hG v) (by norm_num)) hq
    (norm_nonneg _) (by positivity)).trans
  have hl : M * ε * W p t x v ≤ B := (hw v).1
  linarith only [mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 2 * C * R * Real.exp 9 * Cf * E (eta p γ s) t x v * B by positivity)]

end Boltzmann
