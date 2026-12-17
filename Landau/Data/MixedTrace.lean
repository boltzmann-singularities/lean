module

public import Landau.Data.SpatialRhs
public import Landau.Data.Radial
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Limits of mixed words at the focusing time

Sections 4.1 and 4.4. All derivatives with at most one spatial factor have
integrable time increments. `Controlled.mixedTrace_tendsto` proves uniform
convergence over all of phase space. `Controlled.mixedTrace_joint` allows
the phase point to vary simultaneously with the time.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Landau

/-- The first-derivative majorant is globally bounded. -/
theorem P_mul_D_le_one (y v : Vel) : P y v * D (bracket v) ≤ 1 := by
  have hd := D_pos (bracket_pos v)
  have hD : D (bracket v) ≤ D (bracket v) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right hd.le (one_le_D (one_le_bracket _))
  exact (mul_le_mul_of_nonneg_left hD (P_pos _ _).le).trans (P_mul_D_sq_le_one y v)

/-- Uniform Cauchy criterion with increments measured by the primitive of
the time loss in (3.2). Applies to scalar fields and to their derivatives. -/
theorem uniformLimit_of_increment {α E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    {F : ℝ → α → E} {A : ℝ}
    (h : ∀ a ∈ Ico (0:ℝ) 1, ∀ b ∈ Ico (0:ℝ) 1, ∀ x,
      dist (F a x) (F b x) ≤ A * |rateTime a - rateTime b|) :
    TendstoUniformly F (fun x => limUnder (𝓝[<] 1) (fun t => F t x)) (𝓝[<] 1) := by
  have h₀ : Continuous rateTime := by unfold rateTime; fun_prop
  have ht : Tendsto rateTime (𝓝[<] 1) (𝓝 (rateTime 1)) :=
    h₀.continuousAt.continuousWithinAt
  have he : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0:ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have hu : UniformCauchySeqOn F (𝓝[<] 1) univ := by
    intro u hu
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_uniformity_dist.mp hu
    have hz : Tendsto (fun p : ℝ × ℝ => A * |rateTime p.1 - rateTime p.2|)
        ((𝓝[<] 1) ×ˢ (𝓝[<] 1)) (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, abs_zero, mul_zero] using
        (((ht.comp (tendsto_fst (g := 𝓝[<] (1:ℝ)))).sub
          (ht.comp tendsto_snd)).abs.const_mul A)
    filter_upwards [he.prod_mk he, hz.eventually (gt_mem_nhds hδ)] with p hp hδ'
    exact fun x _ => hd ((h _ hp.1 _ hp.2 x).trans_lt hδ')
  exact tendstoUniformlyOn_univ.mp
    (hu.tendstoUniformlyOn_of_tendsto fun _ hx => (hu.cauchy_map hx).le_nhds_lim)

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}

/-- Endpoint value of an unscaled word. -/
def mixedTrace (I : Word n) (g : ℝ → Phase → ℝ) (q : Phase) : ℝ :=
  limUnder (𝓝[<] 1) (fun t => mixed I 1 (g t) q)

/-- Time-independent constant in the pre-focusing mixed estimate. -/
def mixedConst (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  3 * spatialWordConst C n + 2 ^ n * datumNormConst n

/-- Positivity of the mixed constant. -/
theorem mixedConst_pos (hg : Controlled ε C g) (n : ℕ) : 0 < mixedConst C n :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (spatialWordConst_pos hg n))
    (mul_nonneg (by positivity) (datumNormConst_nonneg n))

namespace Controlled

/-- A common integrable temporal bound for all derivatives with at most
one spatial factor. -/
theorem mixed_rhs_le (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (movingRhs ε (1 - t) (g t)) q| ≤
      spatialWordConst C n * ε * (P q.1 q.2 * D (bracket q.2)) * (1 - t) ^ (-(1/2:ℝ)) := by
  rcases (show wCount I = 1 ∨ wCount I = 0 by omega) with hI' | hI'
  · exact (hg.one_spatial_rhs I hI' ht q).trans_eq (by ring)
  have h := hg.rhs I t ht q
  rw [Bernstein.mixed_eq_pow I (1 - t), hI', pow_zero, one_mul, weight, pow_zero, mul_one] at h
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have ht' := hs.1
  have he := hg.pos
  have hp := P_pos q.1 q.2
  have hc := hg.const_pos n
  have hsC := spatialWordConst_pos hg n
  have hm : 2 * C n ≤ spatialWordConst C n :=
    (show 2 * C n ≤ 4 * C n by linarith only [hc]).trans (le_max_left _ _)
  have hd := le_mul_of_one_le_right hp.le (one_le_D (one_le_bracket q.2))
  refine (h.trans (mul_le_mul_of_nonneg_left (rate_le_half hs q.2) (by positivity))).trans ?_
  rw [← mul_assoc, mul_comm _ 2, ← mul_assoc, ← mul_assoc]
  gcongr

/-- The integrated form of the improved bound, at two arbitrary times. -/
theorem mixed_increment (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 1)
    {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) (hab : a ≤ b)
    (q : Phase) :
    |mixed I 1 (g b) q - mixed I 1 (g a) q| ≤
      spatialWordConst C n * ε * (P q.1 q.2 * D (bracket q.2)) * (rateTime b - rateTime a) := by
  let K := spatialWordConst C n * ε * (P q.1 q.2 * D (bracket q.2))
  have hk : 0 < K := mul_pos (mul_pos (spatialWordConst_pos hg n) hg.pos)
    (mul_pos (P_pos _ _) (D_pos (bracket_pos _)))
  change _ ≤ K * _
  rw [mul_sub]
  refine abs_sub_le_of_deriv_bound (convex_Ico _ _)
    (f := fun t => mixed I 1 (g t) q) (g := fun t => K * rateTime t)
    (df := fun t => mixed I 1 (movingRhs ε (1 - t) (g t)) q)
    (dg := fun t => K * (1 + (1 - t) ^ (-(1 / 2 : ℝ))))
    (fun t ht => hg.dt I 1 t ht q)
    (fun _ ht => ((rateTime_deriv ht.2).const_mul K).hasDerivWithinAt)
    (fun _ ht => (hg.mixed_rhs_le I hI ht q).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hk.le)) ha hb hab

/-- The improved uniform weighted bound for a word with at most one spatial factor. -/
theorem mixed_bound (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (g t) q| ≤ mixedConst C n * (P q.1 q.2 * D (bracket q.2)) := by
  have he := hg.pos
  have hc := spatialWordConst_pos hg n
  have hp := P_pos q.1 q.2
  have hd := D_pos (bracket_pos q.2)
  have hK := datumNormConst_nonneg n
  have h := hg.mixed_increment I hI ⟨le_rfl,zero_lt_one⟩ ht ht.1 q
  rw [hg.initial_eq, rateTime_zero, sub_zero] at h
  have ht' := mul_le_mul_of_nonneg_left (rateTime_le ht.2.le)
    (show 0 ≤ spatialWordConst C n * ε * (P q.1 q.2 * D (bracket q.2)) by positivity)
  have h₀ := (initial_mixed_bound I q).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_D (one_le_bracket q.2)) hI)
      (by positivity))
  rw [pow_one] at h₀
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hc.le hg.small) (mul_nonneg hp.le hd.le)
  unfold mixedConst
  linarith only [abs_sub_abs_le_abs_sub (mixed I 1 (g t) q) (mixed I 1 initial q), h, ht', h₀, h₁]

/-- Uniform time increments of words with at most one spatial factor. -/
theorem mixed_dist (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 1)
    {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) (q : Phase) :
    dist (mixed I 1 (g a) q) (mixed I 1 (g b) q) ≤
      spatialWordConst C n * ε * |rateTime a - rateTime b| := by
  have hc := mul_pos (spatialWordConst_pos hg n) hg.pos
  have hp := mul_pos (P_pos q.1 q.2) (D_pos (bracket_pos q.2))
  have h : |mixed I 1 (g a) q - mixed I 1 (g b) q| ≤
      spatialWordConst C n * ε * (P q.1 q.2 * D (bracket q.2)) * |rateTime a - rateTime b| := by
    rcases le_total b a with h | h
    · exact (hg.mixed_increment I hI hb ha h q).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hc.le hp.le))
    · rw [abs_sub_comm, abs_sub_comm (rateTime a)]
      exact (hg.mixed_increment I hI ha hb h q).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hc.le hp.le))
  rw [Real.dist_eq]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hc.le (P_mul_D_le_one _ _)) (abs_nonneg _))

/-- Uniform convergence in phase space up to time one. -/
theorem mixedTrace_tendsto (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 1) :
    TendstoUniformly (fun t => mixed I 1 (g t)) (mixedTrace I g) (𝓝[<] 1) :=
  uniformLimit_of_increment fun _ ha _ hb q => hg.mixed_dist I hI ha hb q

/-- The limits of the mixed words are continuous. -/
theorem mixedTrace_continuous (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 1) :
    Continuous (mixedTrace I g) := by
  refine (hg.mixedTrace_tendsto I hI).continuous (Eventually.frequently ?_)
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t ht
  exact (Bernstein.mixed_smooth I 1 (hg.smooth t ht)).continuous

/-- Joint convergence as the phase point and the time vary simultaneously. -/
theorem mixedTrace_joint (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 1)
    (q : Phase) :
    Tendsto (fun p : ℝ × Phase => mixed I 1 (g p.1) p.2)
      ((𝓝[<] 1) ×ˢ 𝓝 q) (𝓝 (mixedTrace I g q)) := by
  have h : TendstoUniformly (fun p : ℝ × Phase => mixed I 1 (g p.1)) (mixedTrace I g)
      ((𝓝[<] 1) ×ˢ 𝓝 q) :=
    fun u hu => tendsto_fst.eventually (hg.mixedTrace_tendsto I hI u hu)
  exact h.tendsto_comp (hg.mixedTrace_continuous I hI).continuousAt tendsto_snd

/-- The limiting mixed words obey the same bound. -/
theorem mixedTrace_bound (hg : Controlled ε C g) (I : Word n) (hI : wCount I ≤ 1)
    (q : Phase) :
    |mixedTrace I g q| ≤ mixedConst C n * (P q.1 q.2 * D (bracket q.2)) := by
  refine le_of_tendsto ((hg.mixedTrace_tendsto I hI).tendsto_at q).abs ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t ht
  exact hg.mixed_bound I hI ht q

end Controlled
end Landau
