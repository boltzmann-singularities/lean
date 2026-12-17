module

public import Boltzmann.Uniqueness.Transport
public import Boltzmann.Parameters

/-!
# Excluding first contacts for both angular laws

Section 6, uniqueness. In the cutoff case, the line integral bounds
the earlier increments by a strict fraction of the attained value.
For a noncutoff kernel, the explicit primitive yields a barrier whose
transport derivative strictly dominates the signed source difference.

Section 6 (`sec:consequences`). See `Uniqueness.exclude_noncutoff` and
`Uniqueness.exclude_cutoff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open Geometry Set

variable {p q γ s η M K A B C T ε t ι : ℝ} {x v y : Vel}
    {f g : Gas} {d : Vel → Vel → ℝ}

/-- A strictly positive buffer in the comparison derivative when the
exponential strength is chosen from the source constant. -/
theorem barrier_dominates (hC : 0 ≤ C) (hη₀ : 0 ≤ η) (hη : η < 1)
    (hM : 0 < M) (hε : 0 < ε) (hsmall : comparisonStrength C η * ε ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : t ≠ 1) (q : ℝ) (y v : Vel) :
    let K := comparisonStrength C η
    C * ε * E η t (y + t • v) v * (M * ε * W q t (y + t • v) v) <
      K * ε * deriv (fun u => phi η u (y + u • v) v) t *
        barrier q η M K ε t (y + t • v) v := by
  let K := comparisonStrength C η
  let dφ := deriv (fun u => phi η u (y + u • v) v) t
  let x := y + t • v
  have hk : 0 < K := comparisonStrength_pos hC hη
  have hE : 0 < E η t x v := zero_lt_one.trans_le (one_le_E _ _ _ _)
  have hW := W_pos q t x v
  have hB := (barrier_bounds hη hM.le hε.le hk.le hsmall ht q x v).1
  have hd : (1 - η) / 2 * E η t x v ≤ dφ := phi_transport hη₀ hη ht' y v
  have hd' : 0 < dφ := lt_of_lt_of_le
    (mul_pos (div_pos (sub_pos.mpr hη) (by norm_num)) hE) hd
  dsimp only
  calc
    _ < (C + 1) * ε * E η t x v * (M * ε * W q t x v) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hε) hE) (by positivity)
    _ = K * ε * ((1 - η) / 2 * E η t x v) * (M * ε * W q t x v) := by
      unfold K comparisonStrength
      have := sub_pos.mpr hη
      field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hd (mul_pos hk hε).le) hB
      (by positivity) (mul_pos (mul_pos hk hε) hd').le

/-- A first contact is impossible under the smallness condition for (N).
Only the bound on the distinguished solution enters the threshold. -/
theorem exclude_noncutoff {L : AngularLaw s true} (hp : Parameters q γ s true)
    (hC : 0 < C) (hbil : Bilinear q γ s L C) (hA : 0 ≤ A)
    (hε : 0 < ε) (hT : T ≤ 2) (hf : Solves γ L.μ d f)
    (hg : Competitor p γ L.μ true d T g)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 2, ∀ y w, RegularProfile true q u y w (A * ε) (f u y))
    (hsmall : comparisonStrength (comparisonConstant q A C) (eta q γ s) * ε ≤ 1)
    (hc : Contact (g - f) q (eta q γ s)
      (comparisonStrength (comparisonConstant q A C) (eta q γ s)) ε T M t x v ι) : False := by
  let y := x - t • v
  have he : y + t • v = x := sub_add_cancel _ _
  rw [← he] at hc
  have hb := comparisonConstant_pos q hA hC
  have hK := comparisonStrength_pos hb.le hp.eta_lt_one
  have ht := Icc_subset_Icc le_rfl hT (Ioo_subset_Icc_self hc.interior)
  have hu := hc.source_le hp hbil hp.eta_nonneg hp.eta_lt_one hK.le hε hsmall hT hf hg
    ⟨hc.interior.1, le_rfl⟩ hc.ordinary (fun _ => ⟨rfl, rfl⟩) hA (hreg t ht _ _)
  rw [collisionWeight_noncutoff] at hu
  have hlo := hc.derivative_le hT hf hg
  exact (barrier_dominates hb.le hp.eta_nonneg hp.eta_lt_one hc.amplitude.1
    hε hsmall ht hc.ordinary q y v).not_ge (hlo.trans hu)

/-- A cutoff comparison uses zero exponential strength and integrates
along the characteristic through the contact point. -/
theorem exclude_cutoff {L : AngularLaw s false} (hp : Parameters q γ s false)
    (hC : 0 < C) (hbil : Bilinear q γ s L C)
    (hline : LineBound (collisionWeight q γ s L) B) (hA : 0 ≤ A)
    (hε : 0 < ε) (hT : T ≤ 2) (hf : Solves γ L.μ d f)
    (hg : Competitor p γ L.μ false d T g)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 2, ∀ y w, RegularProfile false q u y w (A * ε) (f u y))
    (hsmall : comparisonConstant q A C * ε * B < 1)
    (hc : Contact (g - f) q (eta q γ s) 0 ε T M t x v ι) : False := by
  let y := x - t • v
  have he : y + t • v = x := sub_add_cancel _ _
  let b := M * ε * W q 0 y v
  have hb : 0 < b := mul_pos (mul_pos hc.amplitude.1 hε) (W_pos _ _ _ _)
  let R := comparisonConstant q A C
  have hR : 0 < R := comparisonConstant_pos q hA hC
  have hbound (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) t) (hu' : u ≠ 1) :
      ι * (source γ L.μ g u (y + u • v) v - source γ L.μ f u (y + u • v) v) ≤
        R * ε * b * collisionWeight q γ s L u (y + u • v) v := by
    have hu₂ : u ∈ Icc (0 : ℝ) 2 :=
      ⟨hu.1.le, (hu.2.trans hc.interior.2).le.trans hT⟩
    have h := hc.source_le hp hbil hp.eta_nonneg hp.eta_lt_one le_rfl hε (by simp) hT hf hg
      (Ioo_subset_Ioc_self hu) hu' (fun h => False.elim (Bool.false_ne_true h)) hA
      (hreg u hu₂ (y + u • v) v)
    rw [W_on_characteristic] at h
    exact h.trans_eq (mul_right_comm _ _ _)
  have h := signed_increment hT hf hg (Ioo_subset_Icc_self hc.interior) hline
    (fun u => zero_le_one.trans (one_le_collisionWeight _ _ _ _ _ _ _))
    (mul_pos (mul_pos hR hε) hb).le hbound
  have heq : ι * (g - f) t (y + t • v) v = b := by
    rw [he, hc.eq, ← he, barrier, zero_mul, zero_mul, Real.exp_zero, mul_one,
      W_on_characteristic]
  rw [heq, mul_right_comm] at h
  exact (mul_lt_of_lt_one_left hb hsmall).not_ge h

end Boltzmann.Uniqueness
