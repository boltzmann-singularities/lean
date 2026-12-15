module

public import BoltzmannBlowup.Fluid.Regular.Truncated
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Positivity and continuation in the bounded class

For §2 (`sec:regular`), the truncation is compatible with a strictly
positive lower solution. As long as there is a uniform improvement of
the upper bound for untruncated solutions, the truncated solution remains
in its interval of agreement, by a uniform step in time.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace BoltzmannBlowup.Fluid.Regular

/-- The untruncated bounded mild solution for the quotient by the square
root Maxwellian, in material coordinates. -/
structure Mild (ε T B : ℝ) (d : Phase → ℝ) (H : Material) : Prop where
  /-- Joint continuity up to both endpoints. -/
  cont : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ)
  /-- Uniform bound on the material field. -/
  bound : ∀ t ∈ Icc 0 T, ∀ z, |H t z| ≤ B
  /-- Integral equation along free trajectories. -/
  equation : ∀ t ∈ Icc 0 T, ∀ z, H t z = d z + ∫ s in Icc 0 t, source ε s (H s) z

variable {ε T B S : ℝ} {d : Phase → ℝ} {H : Material}

/-- Time zero value of a mild solution. -/
theorem Mild.initial (h : Mild ε T B d H) (hT : 0 ≤ T) : H 0 = d := by
  funext z
  simpa using h.equation 0 ⟨le_rfl,hT⟩ z

/-- Material derivative of a mild solution. -/
theorem Mild.deriv (h : Mild ε T B d H) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    HasDerivWithinAt (fun s => H s z) (source ε t (H t) z) (Icc 0 T) t :=
  ((derivWithin_timeIntegral (continuousOn_source_time ε z h.cont h.bound) ht).const_add
    (d z)).congr (fun s hs => h.equation s hs z) (h.equation t ht z)

/-- The truncated flow retains a fixed positive fraction of the initial
value. The extra unit in the damping rate makes the comparison strict
at every potential contact point. -/
theorem Truncated.lower (h : Truncated ε T B d H) (hB : 0 ≤ B) {z : Phase}
    (hd : 0 < d z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    d z * Real.exp (-(ε⁻¹ ^ 2 * (B * partnerMass) + 1) * t) ≤ H t z := by
  let K := ε⁻¹ ^ 2 * (B * partnerMass)
  let u := fun s => d z * Real.exp (-(K+1) * s)
  have hK : 0 ≤ K := by have := partnerMass_nonneg; unfold K; positivity
  have hu (s : ℝ) : HasDerivAt u (-(K+1) * u s) s := by
    convert! (((hasDerivAt_id' s).const_mul (-(K+1))).exp.const_mul (d z)) using 1
    unfold u
    ring
  have hc : ContinuousOn (fun s => H s z) (Icc 0 T) :=
    h.cont.comp (f := fun s : ℝ => (s,z)) (s := Icc 0 T)
      (by fun_prop) (fun _ hs => ⟨hs,mem_univ _⟩)
  have hv (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (fun r => H r z) (truncatedSource ε B s (H s) z) (Ici s) s :=
    (h.deriv hB (Ico_subset_Icc_self hs) z).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))
  have h₀ : u 0 ≤ H 0 z := by simp [u,h.initial (ht.1.trans ht.2)]
  refine image_le_of_deriv_right_lt_deriv_boundary'
    (f' := fun s => -(K+1) * u s) (B := fun s => H s z)
    (B' := fun s => truncatedSource ε B s (H s) z)
    (fun s _ => (hu s).continuousAt.continuousWithinAt)
    (fun s _ => (hu s).hasDerivWithinAt) h₀ hc hv ?_ ht
  intro s hs he
  have hu' : 0 < u s := mul_pos hd (Real.exp_pos _)
  have he' : clip B (H s z) ≤ u s := by
    change u s = H s z at he
    rw [← he,clip,max_eq_left hu'.le]
    exact min_le_left ..
  have hlow := source_lower (F := fun w => clip B (H s w))
    (((continuous_slice h.cont (Ico_subset_Icc_self hs)).max continuous_const).min continuous_const)
    (fun _ => clip_mem hB _) ε s z
  exact lt_of_lt_of_le (by nlinarith only [hu',mul_le_mul_of_nonneg_left he' hK] :
    -(K+1)*u s < -K * clip B (H s z)) hlow

/-- Strict positivity of the truncated solution. -/
theorem Truncated.pos (h : Truncated ε T B d H) (hB : 0 ≤ B)
    (hd : ∀ z, 0 < d z) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    0 < H t z :=
  lt_of_lt_of_le (mul_pos (hd z) (Real.exp_pos _)) (h.lower hB (hd z) ht)

/-- No truncation occurs on a subinterval where the natural upper bound
holds and the initial values are positive. -/
theorem Truncated.mild_of_le (h : Truncated ε T B d H) (hB : 0 ≤ B)
    (hd : ∀ z, 0 < d z) (hS : S ≤ T) (hb : ∀ t ∈ Icc 0 S, ∀ z, H t z ≤ B) :
    Mild ε S B d H := by
  have hsub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc le_rfl hS
  have hi (t : ℝ) (ht : t ∈ Icc 0 S) (z : Phase) : H t z ∈ Icc 0 B :=
    ⟨(h.pos hB hd (hsub ht) z).le,hb t ht z⟩
  refine ⟨h.cont.mono (prod_mono hsub Subset.rfl),
    fun t ht z => (abs_of_nonneg (hi t ht z).1).trans_le (hb t ht z),?_⟩
  intro t ht z
  rw [h.equation t (hsub ht)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
  have hclip : (fun w => clip B (H s w)) = H s :=
    funext fun w => clip_eq (hi _ ⟨hs.1,hs.2.trans ht.2⟩ w)
  rw [truncatedSource,hclip]

/-- Time Lipschitz estimate for the truncated evolution. -/
theorem Truncated.time_change (h : Truncated ε T B d H) (hB : 0 ≤ B)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : Phase) :
    |H t z - H s z| ≤ sourceCeiling ε B * |t - s| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  refine (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => H u z) (f' := fun u => truncatedSource ε B u (H u) z)
    (fun _ hu => h.deriv hB hu z) (fun u _ => ?_) hs ht
  rw [Real.norm_eq_abs]
  exact source_bound (F := fun w => clip B (H u w)) (fun _ => clip_abs hB _) ε u z

/-- A continuation criterion in terms of a strict improvement of the
bound at the right endpoint of every interval of existence. -/
theorem Truncated.unclip (h : Truncated ε T B d H) (hB : 0 ≤ B)
    (hd : ∀ z, 0 < d z) (h₀ : ∀ z, d z ≤ B)
    (himp : ∀ S ∈ Icc 0 T, Mild ε S B d H → ∀ z, H S z ≤ B - 1) :
    Mild ε T B d H := by
  let K := sourceCeiling ε B
  have hK : 0 ≤ K := by
    have := partnerMass_nonneg
    unfold K sourceCeiling
    positivity
  let δ := (K + 1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : K * δ ≤ 1 := by
    rw [show δ = _ from rfl,← div_eq_mul_inv]
    exact (div_le_one (by positivity : 0 < K+1)).mpr (by linarith)
  have advance (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n * δ → ∀ z, H t z ≤ B := by
    induction n with
    | zero =>
      intro t ht hle z
      have he : t = 0 := le_antisymm (by simpa using hle) ht.1
      rw [he,h.initial (ht.1.trans ht.2)]
      exact h₀ z
    | succ n ih =>
      intro t ht hle z
      let s := max 0 (t - δ)
      have hst : s ≤ t := max_le ht.1 (sub_le_self _ hδ.le)
      have hs : s ∈ Icc 0 T := ⟨le_max_left ..,hst.trans ht.2⟩
      have hs' : s ≤ n * δ := by
        rw [Nat.cast_succ,add_mul,one_mul] at hle
        exact max_le (by positivity) (sub_le_iff_le_add.mpr hle)
      have hb : ∀ u ∈ Icc 0 s, ∀ y, H u y ≤ B :=
        fun u hu => ih u ⟨hu.1,hu.2.trans hs.2⟩ (hu.2.trans hs')
      have h₁ := himp s hs (h.mild_of_le hB hd hs.2 hb) z
      have h₂ : H t z - H s z ≤ 1 := by
        refine (le_abs_self _).trans ((h.time_change hB hs ht z).trans
          ((mul_le_mul_of_nonneg_left ?_ hK).trans hsmall))
        rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        exact sub_le_comm.mp (le_max_right (0:ℝ) (t-δ))
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (T / δ)
  exact h.mild_of_le hB hd le_rfl
    (fun t ht => advance n t ht (ht.2.trans ((div_lt_iff₀ hδ).mp hn).le))

end BoltzmannBlowup.Fluid.Regular
