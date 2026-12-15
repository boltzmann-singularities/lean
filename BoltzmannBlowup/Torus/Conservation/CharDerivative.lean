module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# C¹ regularity from phase derivatives and characteristic derivatives

The step from the equation along characteristics to the clause
`f ∈ C¹([0,1) × 𝕋³ × ℝ³)` of `theo:main` (§3.3). If the phase slices of `g`
are C¹ with jointly continuous phase derivative and `g` is differentiable
along the free characteristics `s ↦ (s, y + s v, v)` with continuous
derivative `R`, then `g` is C¹ in all variables. The time partial derivative
is `R - D_z g (v, 0)`. The proof splits an increment into a piece along a
characteristic (mean value inequality) and a piece in a fixed slice.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Asymptotics

namespace BoltzmannBlowup.Torus

/-- The candidate derivative: time partial `R - D_z g (v,0)` and phase derivative `D_z g`. -/
def charDeriv (g R : ℝ → Vel → Vel → ℝ) (p : ℝ × Vel × Vel) : ℝ × Vel × Vel →L[ℝ] ℝ :=
  (R p.1 p.2.1 p.2.2 - fderiv ℝ (fun z : Vel × Vel => g p.1 z.1 z.2) p.2 (p.2.2, 0)) •
      ContinuousLinearMap.fst ℝ ℝ (Vel × Vel) +
    (fderiv ℝ (fun z : Vel × Vel => g p.1 z.1 z.2) p.2).comp
      (ContinuousLinearMap.snd ℝ ℝ (Vel × Vel))

private theorem char_hasFDerivWithinAt {g R : ℝ → Vel → Vel → ℝ} {a b : ℝ}
    (hz : ∀ t ∈ Ico a b, ContDiff ℝ 1 (fun z : Vel × Vel => g t z.1 z.2))
    (hR : ContinuousOn (fun p : ℝ × Vel × Vel => R p.1 p.2.1 p.2.2) (Ico a b ×ˢ univ))
    (hchar : ∀ t ∈ Ico a b, ∀ y v, HasDerivWithinAt (fun s => g s (y + s • v) v)
      (R t (y + t • v) v) (Ici a) t)
    (p : ℝ × Vel × Vel) (hp : p ∈ Ico a b ×ˢ (univ : Set (Vel × Vel))) :
    HasFDerivWithinAt (fun p : ℝ × Vel × Vel => g p.1 p.2.1 p.2.2) (charDeriv g R p)
      (Ico a b ×ˢ univ) p := by
  obtain ⟨t, x, v⟩ := p
  have ht : t ∈ Ico a b := hp.1
  set Dz := fderiv ℝ (fun z : Vel × Vel => g t z.1 z.2) (x, v) with hDzdef
  have hDz : HasFDerivAt (fun z : Vel × Vel => g t z.1 z.2) Dz (x, v) :=
    ((hz t ht).differentiable one_ne_zero (x, v)).hasFDerivAt
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  set Mv := ‖v‖
  set N := ‖Dz‖
  have hMv : 0 ≤ Mv := norm_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  have hc1 : 0 < c / (3 * (Mv + 2)) := by positivity
  obtain ⟨r1, hr1, h1⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp hDz.isLittleO hc1)
  obtain ⟨r2, hr2, h2⟩ := Metric.continuousWithinAt_iff.mp (hR (t, x, v) hp) (c / 3) (by positivity)
  set ρ := min (min r1 r2 / (Mv + 2)) (min 1 (c / (3 * (N + 1)))) with hρdef
  have hρ : 0 < ρ := by positivity
  filter_upwards [inter_mem_nhdsWithin (Ico a b ×ˢ univ) (Metric.ball_mem_nhds (t, x, v) hρ)]
    with q hq
  obtain ⟨⟨ht', -⟩, hqb⟩ := hq
  obtain ⟨t', x', v'⟩ := q
  rw [Metric.mem_ball] at hqb
  set e := ‖(t', x', v') - (t, x, v)‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hde : dist (t', x', v') (t, x, v) = e := dist_eq_norm _ _
  have het : |t' - t| ≤ e := by
    have h : ‖t' - t‖ ≤ e := norm_fst_le ((t', x', v') - (t, x, v))
    rwa [Real.norm_eq_abs] at h
  have hxv : ‖(x' - x, v' - v)‖ ≤ e := norm_snd_le ((t', x', v') - (t, x, v))
  have hex : ‖x' - x‖ ≤ e := (norm_fst_le (x' - x, v' - v)).trans hxv
  have hev : ‖v' - v‖ ≤ e := (norm_snd_le (x' - x, v' - v)).trans hxv
  have heρ : e < ρ := hde ▸ hqb
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ * (Mv + 2) ≤ min r1 r2 := by
    have := min_le_left (min r1 r2 / (Mv + 2)) (min 1 (c / (3 * (N + 1))))
    rw [← hρdef] at this
    rwa [le_div_iff₀ (by positivity)] at this
  have hρ3 : ρ ≤ c / (3 * (N + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hv' : ‖v'‖ ≤ Mv + 1 := by
    have := norm_le_norm_add_norm_sub' v' v
    calc ‖v'‖ ≤ ‖v‖ + ‖v' - v‖ := by
          simpa [norm_sub_rev] using norm_le_insert' v' v
      _ ≤ Mv + 1 := by linarith
  have heM : e * (Mv + 2) < min r1 r2 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right heρ (by positivity)) hρ2
  -- the point where the characteristic through `(t', x', v')` meets time `t`
  set y := x' - t' • v' with hy
  set z : Vel × Vel := (y + t • v', v') with hz'
  have hzx : ‖z - (x, v)‖ ≤ e * (Mv + 2) := by
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · have hz1 : (z - (x, v)).1 = (x' - x) - (t' - t) • v' := by
        simp only [hz', hy, Prod.fst_sub]; module
      rw [hz1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mul_le_mul het hv' (norm_nonneg _) he0]
    · simp only [hz', Prod.snd_sub]
      nlinarith
  -- along the characteristic
  have hchar' : ‖(g t' x' v' - t' * R t x v) - (g t (y + t • v') v' - t * R t x v)‖ ≤
      c / 3 * ‖t' - t‖ := by
    have hsub : uIcc t t' ⊆ Ico a b := Set.ordConnected_Ico.uIcc_subset ht ht'
    have hya : y + t' • v' = x' := by rw [hy]; abel
    have hd : ∀ s ∈ uIcc t t', HasDerivWithinAt (fun s => g s (y + s • v') v' - s * R t x v)
        (R s (y + s • v') v' - R t x v) (uIcc t t') s := by
      intro s hs
      have h := ((hchar s (hsub hs) y v').mono ((hsub.trans Ico_subset_Ici_self))).sub
        ((hasDerivWithinAt_id s (uIcc t t')).mul_const (R t x v))
      rw [one_mul] at h
      exact h
    have hb : ∀ s ∈ uIcc t t', ‖R s (y + s • v') v' - R t x v‖ ≤ c / 3 := by
      intro s hs
      have hs' : |s - t| ≤ |t' - t| := abs_sub_left_of_mem_uIcc hs
      have hst : |t' - s| ≤ |t' - t| := by
        exact abs_sub_right_of_mem_uIcc hs
      have hq : dist (s, y + s • v', v') (t, x, v) < r2 := by
        rw [dist_eq_norm]
        refine lt_of_le_of_lt ?_ (heM.trans_le (min_le_right _ _))
        refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
        · simp only [Prod.fst_sub, Real.norm_eq_abs]; nlinarith
        · have hq1 : y + s • v' - x = (x' - x) - (t' - s) • v' := by rw [hy]; module
          simp only [Prod.snd_sub, Prod.fst_sub, hq1]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [mul_le_mul (hst.trans het) hv' (norm_nonneg _) he0]
        · simp only [Prod.snd_sub]; nlinarith
      exact (h2 ⟨hsub hs, mem_univ _⟩ hq).le
    have := (convex_uIcc t t').norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      left_mem_uIcc right_mem_uIcc
    simpa [hya] using this
  -- in the slice of time `t`
  have hslice : ‖g t z.1 z.2 - g t x v - Dz (z - (x, v))‖ ≤ c / 3 * e := by
    have h := h1 (show dist z (x, v) < r1 by
      rw [dist_eq_norm]; exact hzx.trans_lt (heM.trans_le (min_le_left _ _)))
    refine h.trans ?_
    calc c / (3 * (Mv + 2)) * ‖z - (x, v)‖ ≤ c / (3 * (Mv + 2)) * (e * (Mv + 2)) :=
          mul_le_mul_of_nonneg_left hzx hc1.le
      _ = c / 3 * e := by field_simp
  -- the cross term
  have hcross : ‖(t' - t) * Dz (v' - v, 0)‖ ≤ c / 3 * e := by
    rw [norm_mul, Real.norm_eq_abs]
    have h3 : ‖Dz (v' - v, 0)‖ ≤ N * ‖v' - v‖ := by
      refine (Dz.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ hN)
      simp [Prod.norm_def]
    have h4 : N * ‖v' - v‖ ≤ c / 3 := by
      have : ‖v' - v‖ ≤ c / (3 * (N + 1)) := hev.trans (heρ.le.trans hρ3)
      calc N * ‖v' - v‖ ≤ (N + 1) * (c / (3 * (N + 1))) :=
            mul_le_mul (by linarith) this (norm_nonneg _) (by positivity)
        _ = c / 3 := by field_simp
    nlinarith [abs_nonneg (t' - t), norm_nonneg (Dz (v' - v, 0))]
  -- assemble
  have hlin1 : z - (x, v) = (x' - x, v' - v) - (t' - t) • (v', (0 : Vel)) := by
    rw [hz', hy]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.smul_fst]
      module
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero]
  have hlin2 : (v', (0 : Vel)) = (v, (0 : Vel)) + (v' - v, (0 : Vel)) := by
    ext <;> simp
  have hF : charDeriv g R (t, x, v) ((t', x', v') - (t, x, v)) =
      (t' - t) * (R t x v - Dz (v, 0)) + Dz (x' - x, v' - v) := by
    simp [charDeriv, hDzdef, smul_eq_mul]; ring
  have hid : g t' x' v' - g t x v - charDeriv g R (t, x, v) ((t', x', v') - (t, x, v)) =
      ((g t' x' v' - t' * R t x v) - (g t (y + t • v') v' - t * R t x v)) +
      (g t z.1 z.2 - g t x v - Dz (z - (x, v))) - (t' - t) * Dz (v' - v, 0) := by
    rw [hF, hlin1, map_sub, map_smul, hlin2, map_add, smul_eq_mul]
    simp only [hz']
    ring
  have het' : ‖t' - t‖ ≤ e := by rw [Real.norm_eq_abs]; exact het
  calc ‖g t' x' v' - g t x v - charDeriv g R (t, x, v) ((t', x', v') - (t, x, v))‖
      ≤ c / 3 * ‖t' - t‖ + c / 3 * e + c / 3 * e := by
        rw [hid]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hchar' hslice)) hcross)
    _ ≤ c * e := by nlinarith [mul_le_mul_of_nonneg_left het' (by positivity : 0 ≤ c / 3)]

/-- A function whose phase slices are C¹ with jointly continuous phase derivative and
which is differentiable along free characteristics with continuous derivative is C¹. -/
theorem contDiffOn_one_of_characteristic' {g R : ℝ → Vel → Vel → ℝ} {a b : ℝ}
    (hz : ∀ t ∈ Ico a b, ContDiff ℝ 1 (fun z : Vel × Vel => g t z.1 z.2))
    (hdz : ContinuousOn (fun p : ℝ × Vel × Vel =>
      fderiv ℝ (fun z : Vel × Vel => g p.1 z.1 z.2) p.2) (Ico a b ×ˢ univ))
    (hR : ContinuousOn (fun p : ℝ × Vel × Vel => R p.1 p.2.1 p.2.2) (Ico a b ×ˢ univ))
    (hchar : ∀ t ∈ Ico a b, ∀ y v, HasDerivWithinAt (fun s => g s (y + s • v) v)
      (R t (y + t • v) v) (Ici a) t) :
    ContDiffOn ℝ 1 (fun p : ℝ × Vel × Vel => g p.1 p.2.1 p.2.2) (Ico a b ×ˢ univ) := by
  have hc : ContinuousOn (charDeriv g R) (Ico a b ×ˢ univ) := by
    unfold charDeriv
    refine ContinuousOn.add (ContinuousOn.smul (hR.sub ?_) continuousOn_const)
      (hdz.clm_comp continuousOn_const)
    exact hdz.clm_apply (by fun_prop)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro p hp
  refine ⟨Ico a b ×ˢ univ, by rw [insert_eq_of_mem hp]; exact self_mem_nhdsWithin,
    fun h => absurd h (by simp), charDeriv g R,
    fun q hq => char_hasFDerivWithinAt hz hR hchar q hq, contDiffOn_zero.mpr hc⟩

end BoltzmannBlowup.Torus
