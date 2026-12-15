module

public import BoltzmannBlowup.Remainder.Majorant

/-!
# Fast outgoing velocities on a single time fibre

For `eq:remainder` (2.8), `fast_fibre_estimate` combines the three
collision regions with a bound independent of the terminal time `t`.
We choose the faster outgoing velocity after applying Fubini, so the
proof needs no measurable selection.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter Real

namespace BoltzmannBlowup

/-- Either order of the two outgoing velocities can be used, so that
the first one always has the larger bracket. -/
def FastPair (v : Vel) (p : CollisionSpace) (z y : Vel) : Prop :=
  bracket y ≤ bracket z ∧
    ((z = postV v p.1 p.2.val ∧ y = postW v p.1 p.2.val) ∨
     (z = postW v p.1 p.2.val ∧ y = postV v p.1 p.2.val))

/-- Choose an order including the case of equal speeds. -/
theorem exists_fastPair (v : Vel) (p : CollisionSpace) : ∃ z y, FastPair v p z y := by
  rcases le_total (bracket (postW v p.1 p.2.val)) (bracket (postV v p.1 p.2.val)) with h | h
  · exact ⟨_, _, h, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, h, Or.inr ⟨rfl, rfl⟩⟩

variable {k : Kernel} {v z y : Vel} {p : CollisionSpace}

/-- Energy and momentum in the chosen order. -/
theorem FastPair.geometry (hf : FastPair v p z y) :
    bracket v / √2 ≤ bracket z ∧ v + p.1 = z + y := by
  have hu : ‖p.2.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using p.2.property
  have he := collision_energy v p.1 p.2.val hu
  have hm := collision_momentum v p.1 p.2.val
  rcases hf with ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨fast_outgoing_bracket he h, hm.symm⟩
  · rw [add_comm] at he hm
    exact ⟨fast_outgoing_bracket he h, hm.symm⟩

/-- The bilinear term for equal inputs is independent of the chosen order. -/
theorem FastPair.product (hf : FastPair v p z y) (g : Vel → ℝ) :
    g (postV v p.1 p.2.val) * g (postW v p.1 p.2.val) = g z * g y := by
  rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact mul_comm _ _

/-- Every fibre of the envelope gain is integrable on `[0,t]` by continuity. -/
theorem lineGain_integrableOn (k : Kernel) (t : ℝ) (x v : Vel) (p : CollisionSpace) :
    IntegrableOn (fun s => lineGain k t x v (p,s)) (Icc 0 t) := by
  have hu : ‖p.2.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using p.2.property
  apply Continuous.integrableOn_Icc
  simp only [lineGain, gainTerm, gain_on_line k t _ x v p.1 p.2.val hu]
  fun_prop

/-- Nonnegativity of every integrand on a line. -/
theorem lineGain_nonneg (k : Kernel) (t s : ℝ) (x v : Vel) (p : CollisionSpace) :
    0 ≤ lineGain k t x v (p,s) :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg (mul_nonneg (profile_pos _ _).le (Real.exp_pos _).le)
      (mul_nonneg (profile_pos _ _).le (Real.exp_pos _).le))

/-- A large deflection allows the use of the extra Gaussian instead
of the partner Gaussian. -/
theorem deflected_fibre (k : Kernel) (t : ℝ) (x : Vel)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hp : p.1 ≠ v)
    (hz : R / √2 ≤ bracket z) (hd : δ * ‖v - p.1‖ / 4 ≤ ‖v - z‖) :
    (∫ s in Icc 0 t, concentration k s (flight t s x v) z * lineGain k t x v (p,s)) ≤
    envelope k t x v * √π *
      (4 / (δ * radialWidth k (R / √2)) * angularWeight k v p.1 p.2) := by
  let V := postV v p.1 p.2.val
  let U := postW v p.1 p.2.val
  let C := ‖v - p.1‖ ^ k.γ * (profile k V * profile k U) * exp (-‖focusY t x v‖ ^ 2)
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (profile_pos _ _).le (profile_pos _ _).le)) (Real.exp_pos _).le
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)
  have hw := fast_width_pos k hR
  have hA := fast_width k hR hz
  have hpos := hw.trans_le hA
  rw [norm_sub_rev v z] at hd
  have h := deflected_gaussian_bound t (focusY t x v) (z - v) hpos hδ hr hd
  let G := fun s : ℝ => concentration k s (flight t s x v) z
  have hg : Continuous G := by unfold G concentration focusY flight; fun_prop
  have hi : IntegrableOn (fun s => C * G s) (Icc 0 t) :=
    (continuous_const.mul hg).integrableOn_Icc
  have hu : ‖p.2.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using p.2.property
  refine (setIntegral_mono_of_nonneg
    (fun s _ => mul_nonneg (concentration_mem _ _ _ _).1 (lineGain_nonneg _ _ _ _ _ _))
    ?_ hi).trans ?_
  · intro s _
    have he : lineGain k t x v (p,s) =
        C * exp (-‖focusY t x v + (1 - s) • (p.1 - v)‖ ^ 2) := by
      simp only [lineGain, gainTerm, gain_on_line k t s x v p.1 p.2.val hu, C, V, U]
      ring
    rw [he, mul_comm C (G s)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
      (concentration_mem _ _ _ _).1
  · rw [integral_const_mul]
    simp only [G, concentration, partner_on_line]
    refine (mul_le_mul_of_nonneg_left h hC).trans ?_
    have hle := div_le_div_of_nonneg_left (Real.sqrt_nonneg π)
      (mul_pos hw (show 0 < δ * ‖v - p.1‖ / 4 by positivity))
      (mul_le_mul_of_nonneg_right hA (by positivity))
    refine (mul_le_mul_of_nonneg_left hle hC).trans_eq ?_
    have hv := profile_pos k v
    unfold C V U envelope angularWeight
    rw [Real.rpow_sub_one hr.ne']
    field_simp


/-- Time-integrated estimate with the chosen faster particle. The right
side is independent of its identity and can be integrated over collisions. -/
theorem fast_fibre_estimate (k : Kernel) (t : ℝ) (x : Vel)
    {R δ : ℝ} (hR : 0 < R) (hv : R ≤ bracket v)
    (hδ : 0 < δ) (hd : δ < 1 / 4) (hp : p.1 ≠ v) (hf : FastPair v p z y) :
    (∫ s in Icc 0 t, concentration k s (flight t s x v) z * lineGain k t x v (p,s)) ≤
    envelope k t x v * √π * remainderWeight k v R δ p := by
  classical
  have hw : 0 ≤ envelope k t x v * √π :=
    mul_nonneg (mul_nonneg (profile_pos _ _).le (Real.exp_pos _).le) (sqrt_nonneg _)
  have hu := angularWeight_nonneg k v p.1 p.2
  have hD := fast_width_pos k hR
  have ha : 0 ≤ smallPartnerWeight k v δ p := by
    unfold smallPartnerWeight
    rw [indicator_apply]
    split
    · exact hu
    · exact le_rfl
  have hb : 0 ≤ largePartnerWeight k v (δ * R) p := by
    unfold largePartnerWeight
    rw [indicator_apply]
    split
    · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (profile_pos _ _).le
    · exact le_rfl
  have hc : 0 ≤ 4 / (δ * radialWidth k (R / √2)) * angularWeight k v p.1 p.2 :=
    mul_nonneg (by positivity) hu
  have h₁ : (∫ s in Icc 0 t, concentration k s (flight t s x v) z * lineGain k t x v (p,s)) ≤
      envelope k t x v * √π * angularWeight k v p.1 p.2 := by
    refine le_trans ?_ (lineGain_partner_on t k t x v p hp)
    exact setIntegral_mono_of_nonneg
      (fun s _ => mul_nonneg (concentration_mem _ _ _ _).1 (lineGain_nonneg _ _ _ _ _ _))
      (fun s _ => mul_le_of_le_one_left (lineGain_nonneg _ _ _ _ _ _) (concentration_mem _ _ _ _).2)
      (lineGain_integrableOn k t x v p)
  unfold remainderWeight
  rcases lt_or_ge ‖p.1‖ (δ * bracket v) with h | h
  · have hm : p ∈ ball (0 : Vel) (δ * bracket v) ×ˢ (univ : Set (sphere (0:Vel) 1)) :=
      ⟨by simpa only [mem_ball, dist_zero_right] using h, mem_univ _⟩
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hw)
    rw [smallPartnerWeight, indicator_of_mem hm]
    linarith only [hb, hc]
  obtain ⟨hz, hm⟩ := hf.geometry
  rcases lt_or_ge ‖v - z‖ (δ * ‖v - p.1‖ / 4) with hs | hs
  · have hm' : p.1 ∈ {w : Vel | δ * R ≤ bracket w} :=
      ((mul_le_mul_of_nonneg_left hv hδ.le).trans h).trans
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
    have h₂ : angularWeight k v p.1 p.2 ≤ 1024 * largePartnerWeight k v (δ * R) p := by
      rw [largePartnerWeight, indicator_of_mem hm', angularWeight, hf.product (profile k),
        div_le_iff₀ (profile_pos _ _)]
      refine (mul_le_mul_of_nonneg_left (deflection_profiles k hδ hd h hz hs hm)
        (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
      ring
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hw)
    linarith only [ha, h₂, hc]
  · have hz' := (div_le_div_of_nonneg_right hv (sqrt_nonneg 2)).trans hz
    exact (deflected_fibre k t x hR hδ hp hz' hs).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (add_nonneg ha (mul_nonneg (by norm_num) hb))) hw)

end BoltzmannBlowup
