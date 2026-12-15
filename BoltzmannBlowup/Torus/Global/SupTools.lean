module

public import BoltzmannBlowup.Torus.Global.ZeroMode
public import BoltzmannBlowup.Torus.Conservation.SlabMapContinuity
public import BoltzmannBlowup.Torus.Global.DensityMass
public import BoltzmannBlowup.Torus.Global.SupGain

/-!
# The uniform supremum bound of §5.3: tools

Tools for `apriori_sup` at the end of §5.3 (`sec:global`).

* `bobylev_density_lower`: Fourier inversion for the density, which is close
  to the mass for large times by the Fourier bound at `η = 0`.
* `bobylev_gain_bound`: the gain is bounded by `ε²(C + H(t))` with `H`
  integrable in time, by Fourier inversion of the gain.
* `bobylev_duhamel_real`: the real form of Duhamel's formula with damping.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Density and gain bounds -/

/-- Fourier inversion for the density (§5.3). For a solution on `[a,b]`,
`a ≥ 2`, with the Fourier bound (4.3) with constant `M`, the density is at least
`m - C|M|ε/(t-1)⁶`. Indeed `x ↦ ρ(t,x)` is continuous and periodic, its
Fourier coefficients are `φ_k(t,0)`, with `φ_0(t,0) = m` (conservation of mass)
and `|φ_k(t,0)| ≤ Mε b_k ⟨τ(t)K_k⟩^{-6} ≤ Mε b_k (2π|k|(t-1))^{-6}` for `k ≠ 0`,
which are summable; so the Fourier series converges uniformly to `ρ(t,·)`
and `C = (2π)^{-6} ∑_{k≠0} b_k |k|^{-6}`. -/
theorem bobylev_density_lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d a b E M : ℝ) (f₀ : Vel → Vel → ℝ) (G : Gas),
    0 < d → 2 ≤ a → SolBetween d a b E f₀ G → (∀ t ∈ Icc a b, FourierBound (M * d) (G t) t) →
    ∀ t ∈ Icc a b, ∀ x, aprioriMass d - C * |M| * d / (t - 1) ^ 6 ≤ ρ G t x := by
  refine ⟨4 * 64 * 216 * 8 * gronwallCρ, by have := gronwall_Cρ_nonneg; positivity,
    fun d a b E M f₀ G hd ha hG hF t ht x => ?_⟩
  have ht2 : 2 ≤ t := ha.trans ht.1
  obtain ⟨C', hC'⟩ := hG.profile
  obtain ⟨Mρ, hMρ⟩ := hG.density
  have hslice : BobylevSupSlice (G t) := by
    refine ⟨hG.continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨ht, mem_univ _⟩), fun x v => (hG.pos t ht x v).le,
      ⟨Mρ, fun x => (hMρ t ht x).2⟩, ⟨|C' * d|, fun x v => ?_⟩⟩
    have hB1 : B v ≤ 1 := (gronwall_B_le_br v).trans
      (div_le_one_of_le₀ (one_le_pow₀ (gronwall_one_le_br _)) (pow_pos (gronwall_br_pos _) 3).le)
    calc G t x v ≤ C' * d * B v := hC' t ht x v
      _ ≤ |C' * d| * B v := mul_le_mul_of_nonneg_right (le_abs_self _) (B_pos v).le
      _ ≤ |C' * d| * 1 := mul_le_mul_of_nonneg_left hB1 (abs_nonneg _)
      _ = |C' * d| := mul_one _
  have h := bobylevSup_density_slice hslice (fun x v k => hG.periodic t x v k) ht2 (hF t ht) x
  have hmass : (∫ z, G t z.1 z.2 ∂phase) = aprioriMass d := by
    have h1 := (hG.conserved t ht).1.2
    simp only [one_mul] at h1
    rw [h1]; rfl
  rw [hmass] at h
  have ht1 : 0 < (t - 1) ^ 6 := by have : 0 < t - 1 := by linarith
                                   positivity
  have hMd : M * d ≤ |M| * d := mul_le_mul_of_nonneg_right (le_abs_self M) hd.le
  have hC0 : 0 ≤ 4 * 64 * 216 * 8 * gronwallCρ := by have := gronwall_Cρ_nonneg; positivity
  have : 4 * 64 * 216 * 8 * gronwallCρ * (M * d) / (t - 1) ^ 6 ≤
      4 * 64 * 216 * 8 * gronwallCρ * |M| * d / (t - 1) ^ 6 := by
    rw [mul_assoc _ |M| d]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMd hC0) ht1.le
  show _ ≤ ∫ w, G t x w
  linarith

/-- The gain bound of §5.3 by Fourier inversion. For a solution on `[2,T]`
with the Fourier bound (4.3) with constant `M`, `Q⁺(f,f)(t) ≤ ε²(C + H(t))` with
`∫_2^T H ≤ C`, `C` depending only on `M`. The Fourier transform of the gain at
mode `k` is at most `C M² ε² (b*b)_k ⟨η⟩^{-2} ⟨ζ⟩^{-6}` (Bobylev's formula and
the spherical average of §4.2), so the zero mode is bounded in `L¹_η` and
`H(t) = ε^{-2} ∑_{k≠0} ‖Q̂⁺_k(t)‖_{L¹_η} ≲ ∑_{k≠0} (b*b)_k ⟨τ(t)K_k⟩^{-2}` has
`∫ H ≲ ∑_{k ≠ 0} (b*b)_k/|k| < ∞` by (4.5); Fourier inversion of the continuous
function `Q⁺(f,f)(t)` concludes. -/
theorem bobylev_gain_bound (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d T E : ℝ) (f₀ : Vel → Vel → ℝ) (G : Gas),
    0 < d → SolBetween d 2 T E f₀ G → (∀ t ∈ Icc 2 T, FourierBound (M * d) (G t) t) →
    ∃ Hf : ℝ → ℝ, (∀ t, 0 ≤ Hf t) ∧ IntegrableOn Hf (Icc 2 T) ∧ (∫ t in Icc 2 T, Hf t) ≤ C ∧
      ∀ t ∈ Icc 2 T, ∀ x v, gain κ G G t x v ≤ d ^ 2 * (C + Hf t) :=
  bobylevSup_gain_bound M

/-! ### Real Duhamel formula -/

/-- The real form of `bobylev_duhamel`, with the integrability of the integrand. -/
theorem bobylev_duhamel_real {ψ R : ℝ → ℝ} {a b m : ℝ} (hR : IntegrableOn R (Icc a b))
    (hψ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ψ t - ψ s = ∫ u in Icc s t, R u)
    {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    IntegrableOn (fun u => Real.exp (-(m * (t - u))) * (R u + m * ψ u)) (Icc a t) ∧
    ψ t = Real.exp (-(m * (t - a))) * ψ a +
      ∫ u in Icc a t, Real.exp (-(m * (t - u))) * (R u + m * ψ u) := by
  have hRt : IntegrableOn R (Icc a t) := hR.mono_set (Icc_subset_Icc le_rfl htb)
  have hψu : ∀ u ∈ Icc a t, ψ u = ψ a + ∫ r in Icc a u, R r := fun u hu => by
    rw [← hψ a u le_rfl hu.1 (hu.2.trans htb)]; ring
  have hΦc : ContinuousOn (fun u => ∫ r in Icc a u, R r) (Icc a t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := R) (a := a)
      (b := t) (by rwa [uIcc_of_le hat])
    rw [uIcc_of_le hat] at this
    refine this.congr fun u hu => ?_
    simp only
    rw [intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]
  have hψc : ContinuousOn ψ (Icc a t) :=
    (continuousOn_const.add hΦc).congr fun u hu => hψu u hu
  have hint : IntegrableOn (fun u => Real.exp (-(m * (t - u))) * (R u + m * ψ u)) (Icc a t) := by
    have h1 : IntegrableOn (fun u => Real.exp (-(m * (t - u))) * R u) (Icc a t) :=
      hRt.continuousOn_mul (by fun_prop) isCompact_Icc
    have h2 : IntegrableOn (fun u => Real.exp (-(m * (t - u))) * (m * ψ u)) (Icc a t) :=
      ((by fun_prop : Continuous fun u => Real.exp (-(m * (t - u)))).continuousOn.mul
        (continuousOn_const.mul hψc)).integrableOn_Icc
    refine (h1.add h2).congr_fun (fun u _ => ?_) measurableSet_Icc
    rw [Pi.add_apply]; ring
  refine ⟨hint, ?_⟩
  have hc := bobylev_duhamel (ψ := fun u => (ψ u : ℂ)) (R := fun u => (R u : ℂ)) (m := m) hR.ofReal
    (fun s t h1 h2 h3 => by
      rw [← Complex.ofReal_sub, hψ s t h1 h2 h3, integral_complex_ofReal]) hat htb
  have hc2 : ∫ u in Icc a t, ((Real.exp (-(m * (t - u))) : ℝ) : ℂ) * ((R u : ℂ) + (m : ℂ) * ψ u) =
      ((∫ u in Icc a t, Real.exp (-(m * (t - u))) * (R u + m * ψ u) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; funext u; push_cast; ring
  rw [hc2] at hc
  exact_mod_cast hc


/-- Additivity of set integrals over adjacent closed intervals. -/
theorem bobylev_Icc_split {R : ℝ → ℝ} {a b s t : ℝ} (hR : IntegrableOn R (Icc a b)) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) :
    ∫ u in Icc a t, R u = (∫ u in Icc a s, R u) + ∫ u in Icc s t, R u := by
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (has.trans hst), ← intervalIntegral.integral_of_le has,
    ← intervalIntegral.integral_of_le hst]
  have h1 : IntervalIntegrable R volume a s := (intervalIntegrable_iff_integrableOn_Icc_of_le has).mpr
    (hR.mono_set (Icc_subset_Icc le_rfl (hst.trans htb)))
  have h2 : IntervalIntegrable R volume s t := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    (hR.mono_set (Icc_subset_Icc has htb))
  rw [intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- The loss of the constant kernel is the density. -/
theorem bobylev_loss_eq (G : Gas) (t : ℝ) (x v : Vel) : loss κ G t x v = ρ G t x := by
  simp [loss, κ, Kernel.constant, density]

end BoltzmannBlowup.Torus
