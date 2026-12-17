module

public import Boltzmann.Geometry.CrossProduct
public import Boltzmann.Limit.CrossOrder
public import Boltzmann.Fast.Absorb

/-!
# Absorbing the highest cross terms

The second factor in (4.8) `eq:cross` may have one derivative fewer than the
highest order. Here we first choose the coefficient of dissipation, then shrink
the velocity ball, and only then fix the constant multiplying the lower orders.
This order of choices is necessary to keep one amplitude threshold for all
derivatives.

Main declarations
* `KernelExpr.Absorbed.cross`
* `noncutoff_remainder`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Geometry
open scoped ContDiff

universe u

private theorem cross_pair {K D C ζ R r L M ε E W S Q b : ℝ} (hK : 0 < K)
    (hC : 1 ≤ C) (hε : 0 < ε) (hM : 0 < M) (hE : 0 ≤ E) (hW : 0 < W)
    (hr : 2*K*R*r ≤ ζ) (hb : |b| ≤ M * ε * W)
    (hq : C*M*ε*W*|Q| ≤ K * (ζ/(2*K)*S + R*r*M^2*ε^3*E*W^2) +
      D * (C*M*ε*W) * (L*ε)^2 * E * W) :
    |2*b*Q| ≤ ζ*S + (2*D*C*L^2 + ζ*M) * M * ε^3 * E * W^2 := by
  have hb' : |b| ≤ C*M*ε*W := hb.trans ((le_mul_of_one_le_left
    (show 0 ≤ M*ε*W by positivity) hC).trans_eq (by ring))
  have hz := mul_le_mul_of_nonneg_right hr (show 0 ≤ M^2*ε^3*E*W^2 by positivity)
  rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ 2 * (C*M*ε*W*|Q|) := by rw [← mul_assoc]; gcongr
    _ ≤ 2 * (K * (ζ/(2*K)*S + R*r*M^2*ε^3*E*W^2) +
        D * (C*M*ε*W) * (L*ε)^2 * E * W) := by gcongr
    _ = ζ*S + 2*D*C*L^2*M*ε^3*E*W^2 + (2*K*R*r)*(M^2*ε^3*E*W^2) := by
      field_simp
      ring
    _ ≤ _ := (add_le_add le_rfl hz).trans_eq (by ring)

/-- With m−1 derivatives on the second factor and at most one on
the first, the paired collision is absorbable at arbitrary cost ζ. -/
theorem KernelExpr.Absorbed.cross {p γ s L : ℝ} {m : ℕ}
    (hp : Parameters p γ s true) (A : AngularLaw s true) (hm : 2 ≤ m) (hL : 0 < L)
    (j : ℕ) (I J : List TransportField) (hI : j + I.length ≤ 1) (hJ : J.length + 1 = m) :
    KernelExpr.Absorbed.{u} p γ A m L (KernelExpr.term j I J) := by
  intro ζ hζ
  obtain ⟨d,K₀,hc⟩ := exists_compression A
  obtain ⟨K,hK,hk⟩ := cross_split hp A j hc.angle.1
  obtain ⟨C,hC,R,hR,hr⟩ := crossProduct_bound.{u} hp hc hL (show 0 < ζ / (2*K) by positivity)
  obtain ⟨δ,hδ,hδ',hs⟩ := exists_small_radius hp.sigma_lt_one hζ (show 0 < 2*K*R by positivity)
  obtain ⟨D,hD,hd⟩ := hk hδ hδ'
  have hc' : 0 < C := zero_lt_one.trans_le hC
  refine ⟨2*D*C*L^2, by positivity, ?_⟩
  intro ι _ G n M ε t f x v b hn hM hε ht ht' hf h₀ hl _ hG hG' hi hb
  have hw := W_pos p t x v
  have hl' : SliceThrough p t (L * ε) 2 f := fun P hP => hl P (hP.trans (le_max_left _ _))
  have hu := hr hδ hδ' (I := I) (v := v) (by omega) hJ hn hM hε ht ht' hf h₀ hl' hG hG' hi
  have h₁ := hl I (by omega)
  have h₂ := hl J (by omega)
  have hi' : KernelSlice p t (word I f) :=
    ⟨(word_contDiff hf I).continuous, L * ε, by positivity, h₁⟩
  have hj' : KernelSlice p t (word J f) :=
    ⟨(word_contDiff hf J).continuous, L * ε, by positivity, h₂⟩
  have hq := hd (by positivity) (by positivity) hn ht ht' hi' hj' h₁ h₂ hu
  exact cross_pair hK hC hε hM (zero_le_one.trans (one_le_E _ _ _ _)) hw hs hb hq

/-- All commuted remainders admit the absorption required by the
noncutoff comparison in `eq:bootstrap`. -/
theorem noncutoff_remainder {p γ s : ℝ} (hp : Parameters p γ s true)
    (A : AngularLaw s true) : Noncutoff.Remainder p γ s A := by
  intro m hm L ζ hL hζ K hK hKm
  exact KernelExpr.Absorbed.remainder_bound.{0} hp hL
    (KernelExpr.Absorbed.cross hp A hm hL) K hK hKm hζ

end Boltzmann
