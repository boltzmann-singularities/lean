module

public import Boltzmann.Construction.Development
public import Boltzmann.Uniqueness.Line

/-!
# Advancing an integral bootstrap uniformly in phase

Section 4, cutoff proof of Proposition 3 (`prop:uniform`). A fixed-regularisation
bound controls increments uniformly over phase, giving an extension step. A
separate, uniform bound on each characteristic closes the estimate. This argument
avoids assuming attainment of a weighted supremum.

Main declarations
* `Development.bootstrap`
* `Development.advance`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Geometry Uniqueness Filter

variable {p γ s ε T t r B C D : ℝ} {N : Bool} {A : AngularLaw s N} {n : ℕ}
variable {U : WordConstants} {f : Gas}

/-- Uniform line integral of the weight in `eq:bilin`. -/
theorem line_collisionWeight (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ B : ℝ, 0 < B ∧ LineBound (collisionWeight p γ s A) B := by
  have h : 0 < 16 / (1 - eta p γ s) := div_pos (by norm_num) (sub_pos.mpr hp.eta_lt_one)
  cases N with
  | true =>
    rw [collisionWeight_noncutoff]
    exact ⟨_,h,line_E hp.eta_nonneg hp.eta_lt_one⟩
  | false =>
    obtain ⟨C,hC,hb⟩ := large_cutoff_line hp A
    exact ⟨_,add_pos h hC,line_cutoff hp A hC hb⟩

/-- A bound on both signed values implies the absolute bound. -/
theorem abs_le_of_signed {a : ℝ} (h : ∀ c : ℝ, |c| ≤ 1 → c * a ≤ B) : |a| ≤ B := by
  rcases le_total 0 a with ha | ha
  · simpa only [one_mul, abs_of_nonneg ha] using h 1 (by norm_num)
  · simpa only [neg_one_mul, abs_of_nonpos ha] using h (-1) (by norm_num)

/-- A fixed-cutoff estimate on the source controls weighted increments
uniformly in the initial phase point. -/
theorem Development.step (h : Development p γ s A U ε n T f) (I : List TransportField)
    (hD : ∀ u ∈ Icc (0 : ℝ) T, SliceBound p u D (commutedSource γ A n I f))
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) (hB : SliceBound p r B (word I f)) :
    SliceBound p t (B + D * (t-r)) (word I f) := by
  intro x v
  let y := x - t • v
  have he : y + t • v = x := sub_add_cancel _ _
  rw [← he, W_on_characteristic, add_mul]
  apply abs_le_of_signed
  intro c hc
  have h₀ : c * word I f r (y + r • v) v ≤ B * W p 0 y v := by
    have hb := hB (y + r • v) v
    rw [W_on_characteristic] at hb
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hb
  have h₁ := derivative_upper_across_one (D := D * W p 0 y v) hrt
    (show ContinuousOn (fun u => c * word I f u (y + u • v) v) (Icc r t) from
      continuousOn_const.mul (((h.smooth.words I).line y v).mono (Icc_subset_Icc hr ht)))
  have hd : c * word I f t (y+t • v) v - c * word I f r (y+r • v) v ≤
      D * W p 0 y v * (t-r) := by
    apply h₁
    intro u hu _
    have hu' : u ∈ Ioo (0 : ℝ) T := ⟨hr.trans_lt hu.1, hu.2.trans_le ht⟩
    have hd := (h.hasDerivAt I hu' y v).const_mul c
    refine ⟨hd.differentiableAt, hd.deriv.trans_le ?_⟩
    have hb := hD u (Ioo_subset_Icc_self hu') (y+u • v) v
    rw [W_on_characteristic] at hb
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hb
  linarith only [h₀,hd]

/-- Uniform continuation of a strict improvement on a closed time strip.
The extension step may shrink as the fixed-cutoff bound grows. -/
theorem Development.bootstrap (h : Development p γ s A U ε n T f)
    (I : List TransportField) (hB : 0 < B)
    (hi : SliceBound p 0 (B/2) (word I f))
    (himprove : ∀ t ∈ Icc (0 : ℝ) T,
      (∀ u ∈ Icc (0 : ℝ) t, SliceBound p u B (word I f)) →
        SliceBound p t (B/2) (word I f)) :
    ∀ t ∈ Icc (0 : ℝ) T, SliceBound p t (B/2) (word I f) := by
  obtain ⟨D, hD, hd⟩ := (h.source I).bound
  let δ := (B/2)/(D+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : D*δ ≤ B/2 := by
    have he : (D+1)*δ = B/2 := mul_div_cancel₀ _ (by positivity : D+1 ≠ 0)
    linarith
  have haux : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, t ≤ k * δ → SliceBound p t (B/2) (word I f) := by
    intro k
    induction k with
    | zero =>
      intro t ht hle
      have he : t = 0 := le_antisymm (by simpa using hle) ht.1
      exact he.symm ▸ hi
    | succ k ih =>
      intro t ht hle
      rw [Nat.cast_succ, add_mul, one_mul] at hle
      apply himprove t ht
      intro u hu
      have hu' := hu.2.trans ht.2
      by_cases h₀ : u ≤ k * δ
      · exact (ih u ⟨hu.1,hu'⟩ h₀).mono (by linarith)
      have h₁ : k * δ ≤ u := (lt_of_not_ge h₀).le
      have h₂ : 0 ≤ k * δ := by positivity
      have hb := ih _ ⟨h₂,h₁.trans hu'⟩ le_rfl
      exact (h.step I hd h₂ h₁ hu' hb).mono
        (by linarith [mul_le_mul_of_nonneg_left (show u-k*δ ≤ δ by linarith [hu.2]) hD])
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  exact fun t ht => haux k t ht (ht.2.trans ((div_le_iff₀ hδ).mp hk))

/-- Weighted integration of a commuted equation. An integrable bound is
only needed at times other than one. -/
theorem Development.advance (h : Development p γ s A U ε n T f)
    (I : List TransportField) (ht : t ∈ Icc (0 : ℝ) T)
    (hB : LineBound (collisionWeight p γ s A) B) (hC : 0 ≤ C)
    (hd : ∀ u ∈ Ioo (0 : ℝ) t, u ≠ 1 → ∀ x v,
      |commutedSource γ A n I f u x v| ≤ C * collisionWeight p γ s A u x v * W p u x v) :
    SliceBound p t (U I * ε + C * B) (word I f) := by
  intro x v
  let y := x - t • v
  have he : y + t • v = x := sub_add_cancel _ _
  rw [← he, W_on_characteristic, add_mul]
  apply abs_le_of_signed
  intro c hc
  let H := fun u => c * word I f u (y + u • v) v
  let S := fun u => c * commutedSource γ A n I f u (y + u • v) v
  let P := fun u => collisionWeight p γ s A u (y + u • v) v
  have hi : H 0 ≤ U I * ε * W p 0 y v := by
    unfold H
    rw [zero_smul, add_zero]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h.initial I y v)
  have hcont : ContinuousOn H (Icc 0 t) :=
    continuousOn_const.mul (((h.smooth.words I).line y v).mono (Icc_subset_Icc le_rfl ht.2))
  have hder : ∀ u ∈ Ioo (0 : ℝ) t, u ≠ 1 → HasDerivAt H (S u) u :=
    fun _ hu _ => (h.hasDerivAt I ⟨hu.1,hu.2.trans_le ht.2⟩ y v).const_mul c
  have h₀ := ht.2.trans h.endpoint.2
  obtain ⟨hP,hb⟩ := hB y v
  have hW := W_pos p 0 y v
  have hm : IntegrableOn (fun u => C * W p 0 y v * P u) (Icc 0 t) :=
    (hP.mono_set (Icc_subset_Icc le_rfl h₀)).const_mul _
  have hs : ∀ u ∈ Ioo (0 : ℝ) t, u ≠ 1 → S u ≤ C * W p 0 y v * P u := by
    intro u hu hu1
    unfold S
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine ((mul_le_of_le_one_left (abs_nonneg _) hc).trans (hd u hu hu1 _ _)).trans_eq ?_
    rw [W_on_characteristic]
    unfold P
    ring
  have hub := sub_le_integral_across_one ht.1 hcont hder hm hs
  rw [intervalIntegral.integral_of_le ht.1, integral_const_mul] at hub
  have hsub : Ioc (0 : ℝ) t ⊆ Icc 0 2 := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl h₀)
  have hh : ∀ u, 0 ≤ P u := fun _ => zero_le_one.trans (one_le_collisionWeight _ _ _ _ _ _ _)
  have hv := (setIntegral_mono_set hP (Eventually.of_forall hh) (Eventually.of_forall hsub)).trans hb
  have hb' : H t - H 0 ≤ C * W p 0 y v * B :=
    hub.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg hC hW.le))
  change H t ≤ _
  linarith only [hi,hb']

end Boltzmann
