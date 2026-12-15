module

public import BoltzmannBlowup.Torus.Global.SupTools

/-!
# The uniform supremum bound

The estimate `apriori_sup` at the end of §5.3 (`sec:global`). With the
uniform Fourier bound the density is close to the mass, the gain is bounded by
`ε²(C + H(t))` with `H` integrable in time, and the mild form with damping
`e^{-εm(t-s)}` gives `‖g(t)‖_∞ ≲ 1`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- (§5.3, uniform supremum bound). With the uniform Fourier bound,
`∫ ‖ρ_g - m‖_∞ dt ≲ 1` by `∑_{k≠0} b_k/|k| < ∞`; the Fourier transform of the
gain at mode `k` is at most `C (b*b)_k ⟨η⟩^{-2} ⟨ζ⟩^{-6}`, so
`H₁(t) = ∑_{k≠0} ‖Q̂⁺_k(t)‖_{L¹_η}` is integrable in time and the zero mode is
bounded in `L¹_η`; Fourier inversion gives `‖Q⁺(g,g)(t)‖_∞ ≲ 1 + H₁(t)`, the
density bounds the attenuation by `C e^{-εm(t-s)}`, and the mild form gives
`‖g(t)‖_∞ ≲ ‖g(2)‖_∞ + ε∫ e^{-εm(t-s)}(1 + H₁(s)) ds ≲ 1`, with
`g(2) ≤ 2W(2) ≲ 1`. -/
theorem apriori_sup (M₀ M : ℝ) : ∃ C : ℝ, ∀ d : ℝ, 0 < d → d ≤ 1 →
    ∀ f₂ : Vel → Vel → ℝ, StartData d M₀ f₂ → ∀ (T : ℝ) (G : Gas),
      SolBetween d 2 T (datumEntropy d) f₂ G →
      (∀ t ∈ Icc 2 T, FourierBound (M * d) (G t) t) →
      ∀ t ∈ Icc 2 T, ∀ x v, G t x v ≤ C * d := by
  obtain ⟨Cρ, hCρ, hρ⟩ := bobylev_density_lower
  obtain ⟨Cg, hCg, hgain⟩ := bobylev_gain_bound M
  obtain ⟨CW, hCW, hW⟩ := W_bounded
  set c₀ := aprioriMass 1 with hc₀def
  have hc₀ : 0 < c₀ := bobylev_mass_one_pos
  set u₀ : ℝ := 2 + 2 * Cρ * |M| / c₀ with hu₀
  have hu₀2 : 2 ≤ u₀ := by
    have : 0 ≤ 2 * Cρ * |M| / c₀ := by positivity
    linarith
  refine ⟨2 * CW + Cg * (u₀ - 2) + Cg + 2 * Cg / c₀ + Cg,
    fun d hd hd1 f₂ hf₂ T G hG hF t ht x v => ?_⟩
  obtain ⟨Hf, hH0, hHi, hHint, hHg⟩ := hgain d T _ f₂ G hd hG hF
  have hm : aprioriMass d = d * c₀ := bobylev_mass_eq d
  have hdd : d ^ 2 ≤ d := by nlinarith
  -- the free line through `(t, x, v)`
  set y : Vel := x - t • v with hy
  have hline := hG.lines (y, v)
  set ψ : ℝ → ℝ := fun u => G u (y + u • v) v with hψdef
  set R : ℝ → ℝ := fun u => collisionRhs κ G u (y + u • v) v with hRdef
  have hRi : IntegrableOn R (Icc 2 T) := hline.gain_time.sub hline.loss_time
  have heq : ∀ u ∈ Icc 2 T, ψ u = ψ 2 + ∫ r in Icc 2 u, R r := hline.equation
  have hψ : ∀ s t', 2 ≤ s → s ≤ t' → t' ≤ T → ψ t' - ψ s = ∫ u in Icc s t', R u :=
    fun s t' h1 h2 h3 => by
      rw [heq t' ⟨h1.trans h2, h3⟩, heq s ⟨h1, h2.trans h3⟩, bobylev_Icc_split hRi h1 h2 h3]
      ring
  have hpos : ∀ u ∈ Icc 2 T, 0 < ψ u := fun u hu => hG.pos u hu _ _
  have hL0 : ∀ u ∈ Icc 2 T, 0 ≤ loss κ G u (y + u • v) v := fun u hu => by
    rw [bobylev_loss_eq]
    exact integral_nonneg fun w => (hG.pos u hu _ _).le
  -- `R ≤ gain ≤ ε²(C + H)`
  have hRg : ∀ u ∈ Icc 2 T, R u ≤ d ^ 2 * (Cg + Hf u) := fun u hu => by
    have h1 := hHg u hu (y + u • v) v
    have h2 : 0 ≤ ψ u * loss κ G u (y + u • v) v := mul_nonneg (hpos u hu).le (hL0 u hu)
    show gain κ G G u (y + u • v) v - ψ u * loss κ G u (y + u • v) v ≤ _
    linarith
  have hHm : ∀ t₁ ∈ Icc 2 T, ∫ u in Icc 2 t₁, Hf u ≤ Cg := fun t₁ ht₁ =>
    (setIntegral_mono_set hHi (ae_of_all _ hH0)
      (Eventually.of_forall (Icc_subset_Icc le_rfl ht₁.2))).trans hHint
  -- step A: up to any time, without damping
  have hA : ∀ t₁ ∈ Icc 2 T, ψ t₁ ≤ ψ 2 + d ^ 2 * (Cg * (t₁ - 2) + Cg) := fun t₁ ht₁ => by
    rw [heq t₁ ht₁]
    have hsub : Icc 2 t₁ ⊆ Icc 2 T := Icc_subset_Icc le_rfl ht₁.2
    have hi2 : IntegrableOn (fun u => d ^ 2 * (Cg + Hf u)) (Icc 2 t₁) :=
      ((integrableOn_const (by simp [Real.volume_Icc])).add (hHi.mono_set hsub)).const_mul _
    have h1 : ∫ r in Icc 2 t₁, R r ≤ ∫ u in Icc 2 t₁, d ^ 2 * (Cg + Hf u) :=
      setIntegral_mono_on (hRi.mono_set hsub) hi2 measurableSet_Icc
        fun u hu => hRg u (hsub hu)
    have h2 : ∫ u in Icc 2 t₁, d ^ 2 * (Cg + Hf u) =
        d ^ 2 * (Cg * (t₁ - 2) + ∫ u in Icc 2 t₁, Hf u) := by
      rw [integral_const_mul, integral_add (integrableOn_const (by simp [Real.volume_Icc]))
        (hHi.mono_set hsub), setIntegral_const, Real.volume_real_Icc_of_le ht₁.1]
      simp only [smul_eq_mul]; ring
    have h3 := hHm t₁ ht₁
    have : 0 ≤ d ^ 2 := by positivity
    nlinarith
  have hψ2 : ψ 2 ≤ 2 * d * CW := by
    show G 2 (y + (2 : ℝ) • v) v ≤ _
    rw [hG.init]
    refine (hf₂.le_W _ _).trans ?_
    have := hW 2 (y + (2 : ℝ) • v) v
    have : 0 ≤ 2 * d := by positivity
    nlinarith
  have hxt : ψ t = G t x v := by
    show G t (y + t • v) v = G t x v
    rw [hy, sub_add_cancel]
  rw [← hxt]
  have hC0 : 0 ≤ 2 * Cg / c₀ + Cg := by positivity
  rcases le_or_gt t u₀ with htu | htu
  · -- before `u₀`
    refine (hA t ht).trans ?_
    have h1 : d ^ 2 * (Cg * (t - 2) + Cg) ≤ d * (Cg * (u₀ - 2) + Cg) := by
      have h0 : 0 ≤ Cg * (t - 2) + Cg := by nlinarith [ht.1]
      calc d ^ 2 * (Cg * (t - 2) + Cg) ≤ d * (Cg * (t - 2) + Cg) :=
            mul_le_mul_of_nonneg_right hdd h0
        _ ≤ d * (Cg * (u₀ - 2) + Cg) := by gcongr
    nlinarith
  · -- after `u₀`: damping `λ = c₀ ε / 2`
    have hu₀T : u₀ ≤ T := htu.le.trans ht.2
    set lam : ℝ := c₀ * d / 2 with hlam
    have hlam0 : 0 < lam := by positivity
    have hψ' : ∀ s t', u₀ ≤ s → s ≤ t' → t' ≤ T → ψ t' - ψ s = ∫ u in Icc s t', R u :=
      fun s t' h1 h2 h3 => hψ s t' (hu₀2.trans h1) h2 h3
    obtain ⟨hint, hD⟩ := bobylev_duhamel_real (m := lam)
      (hRi.mono_set (Icc_subset_Icc hu₀2 le_rfl)) hψ' htu.le ht.2
    have hsub : Icc u₀ t ⊆ Icc 2 T := Icc_subset_Icc hu₀2 ht.2
    -- the loss is at least `λ` after `u₀`
    have hLlam : ∀ u ∈ Icc u₀ t, lam ≤ loss κ G u (y + u • v) v := fun u hu => by
      rw [bobylev_loss_eq]
      have h1 := hρ d 2 T _ M f₂ G hd le_rfl hG hF u (hsub hu) (y + u • v)
      have hu1 : 1 ≤ u - 1 := by linarith [hu.1]
      have h6 : u - 1 ≤ (u - 1) ^ 6 := le_self_pow₀ hu1 (by norm_num)
      have h6p : 0 < (u - 1) ^ 6 := by positivity
      have hk : Cρ * |M| * d / (u - 1) ^ 6 ≤ c₀ * d / 2 := by
        rw [div_le_iff₀ h6p]
        have : 2 * Cρ * |M| / c₀ ≤ (u - 1) ^ 6 := by linarith [hu.1]
        have h2 : 2 * Cρ * |M| ≤ c₀ * (u - 1) ^ 6 := by
          rw [div_le_iff₀ hc₀] at this; linarith
        nlinarith
      rw [hm] at h1
      linarith
    have hpt : ∀ u ∈ Icc u₀ t, Real.exp (-(lam * (t - u))) * (R u + lam * ψ u) ≤
        d ^ 2 * Cg * Real.exp (-(lam * (t - u))) + d ^ 2 * Hf u := fun u hu => by
      have he : 0 < Real.exp (-(lam * (t - u))) := Real.exp_pos _
      have he1 : Real.exp (-(lam * (t - u))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ lam * (t - u) := mul_nonneg hlam0.le (by linarith [hu.2])
        linarith
      have h1 : R u + lam * ψ u ≤ d ^ 2 * (Cg + Hf u) := by
        have h2 := hHg u (hsub hu) (y + u • v) v
        have h3 : lam * ψ u ≤ ψ u * loss κ G u (y + u • v) v := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hLlam u hu) (hpos u (hsub hu)).le
        show gain κ G G u (y + u • v) v - ψ u * loss κ G u (y + u • v) v + lam * ψ u ≤ _
        linarith
      have hHu := hH0 u
      calc Real.exp (-(lam * (t - u))) * (R u + lam * ψ u)
          ≤ Real.exp (-(lam * (t - u))) * (d ^ 2 * (Cg + Hf u)) :=
            mul_le_mul_of_nonneg_left h1 he.le
        _ = d ^ 2 * Cg * Real.exp (-(lam * (t - u))) +
            Real.exp (-(lam * (t - u))) * (d ^ 2 * Hf u) := by ring
        _ ≤ d ^ 2 * Cg * Real.exp (-(lam * (t - u))) + 1 * (d ^ 2 * Hf u) := by
            gcongr
        _ = _ := by ring
    have hei : IntegrableOn (fun u => Real.exp (-(lam * (t - u)))) (Icc u₀ t) :=
      (by fun_prop : Continuous fun u => Real.exp (-(lam * (t - u)))).continuousOn.integrableOn_Icc
    have hi2 : IntegrableOn (fun u => d ^ 2 * Cg * Real.exp (-(lam * (t - u))) + d ^ 2 * Hf u)
        (Icc u₀ t) := (hei.const_mul _).add ((hHi.mono_set hsub).const_mul _)
    have hI := setIntegral_mono_on hint hi2 measurableSet_Icc hpt
    rw [integral_add (hei.const_mul _) ((hHi.mono_set hsub).const_mul _), integral_const_mul,
      integral_const_mul] at hI
    -- the time integrals
    have hE : ∫ u in Icc u₀ t, Real.exp (-(lam * (t - u))) ≤ 1 / lam := by
      have h := bobylev_exp_integral lam htu.le
      rw [integral_const_mul] at h
      rw [le_div_iff₀ hlam0, mul_comm, h]
      linarith [Real.exp_pos (-(lam * (t - u₀)))]
    have hHt : ∫ u in Icc u₀ t, Hf u ≤ Cg :=
      (setIntegral_mono_set hHi (ae_of_all _ hH0) (Eventually.of_forall hsub)).trans hHint
    have hexp : Real.exp (-(lam * (t - u₀))) * ψ u₀ ≤ ψ u₀ := by
      have : Real.exp (-(lam * (t - u₀))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ lam * (t - u₀) := mul_nonneg hlam0.le (by linarith)
        linarith
      exact mul_le_of_le_one_left (hpos u₀ ⟨hu₀2, hu₀T⟩).le this
    have hAu := hA u₀ ⟨hu₀2, hu₀T⟩
    have hd2C : 0 ≤ d ^ 2 * Cg := by positivity
    have hlamE : d ^ 2 * Cg * (1 / lam) = d * (2 * Cg / c₀) := by
      rw [hlam]; field_simp
    have h1 : d ^ 2 * Cg * ∫ u in Icc u₀ t, Real.exp (-(lam * (t - u))) ≤ d * (2 * Cg / c₀) := by
      rw [← hlamE]; exact mul_le_mul_of_nonneg_left hE hd2C
    have h2 : d ^ 2 * ∫ u in Icc u₀ t, Hf u ≤ d * Cg := by
      calc d ^ 2 * ∫ u in Icc u₀ t, Hf u ≤ d ^ 2 * Cg := by gcongr
        _ ≤ d * Cg := mul_le_mul_of_nonneg_right hdd hCg
    have h3 : d ^ 2 * (Cg * (u₀ - 2) + Cg) ≤ d * (Cg * (u₀ - 2) + Cg) := by
      have : 0 ≤ Cg * (u₀ - 2) + Cg := by nlinarith
      exact mul_le_mul_of_nonneg_right hdd this
    rw [hD]
    nlinarith

end BoltzmannBlowup.Torus
