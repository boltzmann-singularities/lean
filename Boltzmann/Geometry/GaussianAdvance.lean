module

public import Boltzmann.Geometry.GaussianCost
public import Boltzmann.Geometry.GaussianInitial
public import Boltzmann.Construction.Cutoff

/-!
# Integrating the comparison with a polynomial error

Section 4, cutoff alternative in Proposition 3. An estimate with an
arbitrarily large polynomial error is free at fixed regularisation. If
integration halves that error without increasing the Gaussian coefficient,
iteration removes it throughout the closed slab.

Section 4 (`sec:construction`). See `Geometry.Gaussian.Source` and
`Geometry.Gaussian.remove_error`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open MeasureTheory Set Uniqueness Filter Topology

variable {p γ s t T ε B D C R M : ℝ} {n : ℕ} {A : AngularLaw s false}
  {f g : Gas} {U : WordConstants} {I : List TransportField}

/-- Gaussian and polynomial control on the whole time slab. -/
def Slab (p T B D : ℝ) (f : Gas) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ x, Mixed p t x B D (f t x)

/-- Absolute estimate on a source with the common collision rate. -/
def Source (p γ : ℝ) {s : ℝ} (A : AngularLaw s false) (T B D : ℝ) (g : Gas) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, |g t x v| ≤
    rate p γ A t x v * (B * gaussianWeight p t x v + D * W p t x v)

/-- Addition of absolute source estimates. -/
theorem Source.add (hf : Source p γ A T B D f) (hg : Source p γ A T C R g) :
    Source p γ A T (B+C) (D+R) (f+g) := by
  intro t ht x v
  exact (abs_add_le _ _).trans ((add_le_add (hf t ht x v) (hg t ht x v)).trans_eq (by ring))

/-- Multiplying a source by a scalar commutator coefficient. -/
theorem Source.smul (hf : Source p γ A T B D f) (c : ℝ) :
    Source p γ A T (|c| * B) (|c| * D) (c • f) := by
  intro t ht x v
  change |c * f t x v| ≤ _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf t ht x v) (abs_nonneg _)).trans_eq (by ring)

/-- Integration along a characteristic yields an error bound against
the free transport of the initial value. -/
theorem Source.increment (hs : Source p γ A T B D (commutedSource γ A n I f))
    (hf : Development p γ s A U ε n T f) (hr : LineBound (rate p γ A) R)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (ht : t ∈ Icc (0 : ℝ) T) (y v : Vel) :
    |word I f t (y + t • v) v - word I f 0 y v| ≤
      R * (B * gaussianWeight p 0 y v + D * W p 0 y v) := by
  let J := B * gaussianWeight p 0 y v + D * W p 0 y v
  have hJ : 0 ≤ J := add_nonneg (mul_nonneg hB (gaussianWeight_pos _ _ _ _).le)
    (mul_nonneg hD (W_pos _ _ _ _).le)
  let P := fun u : ℝ => rate p γ A u (y + u • v) v
  have hP : ∀ u, 0 ≤ P u := fun u => rate_nonneg _ _ _ _ _ _
  obtain ⟨hi,hb⟩ := hr y v
  have h₂ := ht.2.trans hf.endpoint.2
  have hi' : IntegrableOn (fun u => P u * J) (Icc 0 t) :=
    (hi.mono_set (Icc_subset_Icc le_rfl h₂)).mul_const J
  apply abs_le_of_signed
  intro c hc
  let F := fun u => c * word I f u (y + u • v) v
  let G := fun u => c * commutedSource γ A n I f u (y + u • v) v
  have hcont : ContinuousOn F (Icc 0 t) :=
    continuousOn_const.mul (((hf.smooth.words I).line y v).mono (Icc_subset_Icc le_rfl ht.2))
  have hd : ∀ u ∈ Ioo (0 : ℝ) t, u ≠ 1 → HasDerivAt F (G u) u :=
    fun _ hu _ => (hf.hasDerivAt I ⟨hu.1,hu.2.trans_le ht.2⟩ y v).const_mul c

  have hu : ∀ u ∈ Ioo (0 : ℝ) t, u ≠ 1 → G u ≤ P u * J := by
    intro u hu _
    have h := hs u ⟨hu.1.le,hu.2.le.trans ht.2⟩ (y + u • v) v
    rw [on_line, W_on_characteristic] at h
    unfold G
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h
  have h := sub_le_integral_across_one ht.1 hcont hd hi' hu
  rw [intervalIntegral.integral_of_le ht.1, integral_mul_const] at h
  have hsub : Ioc (0 : ℝ) t ⊆ Icc 0 2 := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl h₂)
  have he := (setIntegral_mono_set hi (Eventually.of_forall hP) (Eventually.of_forall hsub)).trans hb
  rw [mul_sub]
  simpa only [F, zero_smul, add_zero] using h.trans (mul_le_mul_of_nonneg_right he hJ)

/-- Integration of a source estimate and addition of the initial bound. -/
theorem Source.advance (hs : Source p γ A T B D (commutedSource γ A n I f))
    (hf : Development p γ s A U ε n T f) (hr : LineBound (rate p γ A) R)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hi : ∀ y v, |word I f 0 y v| ≤ M * gaussianWeight p 0 y v) :
    Slab p T (M + R * B) (R * D) (word I f) := by
  intro t ht x v
  let y := x - t • v
  have he : y + t • v = x := sub_add_cancel _ _
  rw [← he, on_line, W_on_characteristic]
  have h := abs_sub_abs_le_abs_sub (word I f t (y + t • v) v) (word I f 0 y v)
  linarith only [h, hs.increment hf hr hB hD ht y v, hi y v]

/-- Coefficient enlargement for a mixed comparison. -/
theorem Slab.mono (hf : Slab p T B D f) (hb : B ≤ C) (hd : D ≤ R) : Slab p T C R f := by
  intro t ht x v
  exact (hf t ht x v).trans (add_le_add (mul_le_mul_of_nonneg_right hb
    (gaussianWeight_pos _ _ _ _).le) (mul_le_mul_of_nonneg_right hd (W_pos _ _ _ _).le))

/-- Starting from the known polynomial bound, contract the error without
assuming a finite supremum of the Gaussian quotient. -/
theorem remove_error (hf : Development p γ s A U ε n T f) (hB : 0 ≤ B)
    (step : ∀ D : ℝ, 0 ≤ D → Slab p T B D (word I f) → Slab p T B (D/2) (word I f)) :
    Slab p T B 0 (word I f) := by
  obtain ⟨C,hC,hc⟩ := (hf.smooth.words I).bound
  have hiter (j : ℕ) : Slab p T B (C * (1/2 : ℝ) ^ j) (word I f) := by
    induction j with
    | zero =>
      rw [pow_zero, mul_one]
      intro t ht x v
      exact (hc t ht x v).trans
        (le_add_of_nonneg_left (mul_nonneg hB (gaussianWeight_pos p t x v).le))
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, mul_one_div]
      exact step _ (by positivity) ih
  intro t ht x v
  have hzero := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2 < 1)
  have hlim := ((hzero.const_mul C).mul_const (W p t x v)).const_add
    (B * gaussianWeight p t x v)
  rw [mul_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun j => hiter j t ht x v)

end Boltzmann.Geometry.Gaussian
