module

public import BoltzmannBlowup.Schwartz.ContinuationDefs
public import BoltzmannBlowup.Schwartz.Obstruction

/-!
# Weighted suprema up to a compact time in Remark 3

For the last paragraph of `rem:schwartz`, on each compact time interval
in [0,1) we replace a velocity supremum B by max(1,B). This continuous
majorant costs at most one in the time integral. It is the maximum of a
continuous function over a fixed compact phase ball, since a single
additional polynomial weight makes the exterior values at most one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup

/-- A continuous path in the Schwartz space has the compact-time decay
used in `ClassicalBeforeFocus.rapid`. -/
theorem rapid_of_schwartz_path {f : Gas} {g : ℝ → SchwartzMap (Vel × Vel) ℝ}
    (hc : ContinuousOn g (Ico (0 : ℝ) 1))
    (hg : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z : Vel × Vel, g t z = f t z.1 z.2)
    (T : ℝ) (hT : T ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Vel × Vel,
      (1 + ‖z‖)^m * f t z.1 z.2 ≤ R := by
  let P := (Finset.Iic (m,0)).sup (schwartzSeminormFamily ℝ (Vel × Vel) ℝ)
  have hP : Continuous P := Seminorm.continuous_finsetSup
    (fun i _ => (schwartz_withSeminorms ℝ (Vel × Vel) ℝ).continuous_seminorm i)
  have hsub : Icc (0 : ℝ) T ⊆ Ico 0 1 := fun _ h => ⟨h.1,h.2.trans_lt hT.2⟩
  have hb : ContinuousOn (fun t => 2^m * P (g t)) (Icc 0 T) :=
    continuousOn_const.mul (hP.comp_continuousOn (hc.mono hsub))
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image hb
  refine ⟨max R 0,le_max_right _ _,fun t ht z => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m,0))
    (k := m) (n := 0) le_rfl le_rfl (g t) z
  rw [norm_iteratedFDeriv_zero, hg t (hsub ht) z, Real.norm_eq_abs] at h
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ (1+‖z‖)^m)).trans
    (h.trans ((hR (mem_image_of_mem _ ht)).trans (le_max_left _ _)))

namespace Continuation

/-- Weighted value of a phase slice. -/
def value (p : ℝ) (f : Gas) (t : ℝ) (z : Vel × Vel) : ℝ :=
  bracket z.2 ^ p * f t z.1 z.2

/-- The supremum enlarged to at least one. -/
def majorant (p : ℝ) (f : Gas) (t : ℝ) : ℝ :=
  max 1 (velocityPeak p (f t)).toReal

/-- The majorant is bounded away from zero. -/
theorem one_le_majorant (p : ℝ) (f : Gas) (t : ℝ) :
    1 ≤ majorant p f t := le_max_left _ _

variable {k : Kernel} {f : Gas} {t T : ℝ}

/-- The value is nonnegative on the solution interval. -/
theorem value_nonneg (hf : ClassicalBeforeFocus k f) (p : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (z : Vel × Vel) : 0 ≤ value p f t z :=
  mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (hf.nonneg t ht _ _)

/-- Joint continuity of the weighted values. -/
theorem value_continuous (hf : ClassicalBeforeFocus k f) (p : ℝ) :
    ContinuousOn (fun q : ℝ × Vel × Vel => value p f q.1 q.2) (Ico 0 1 ×ˢ univ) :=
  ((bracket_contDiff.continuous.comp continuous_snd.snd).rpow_const
    (fun z => Or.inl (bracket_pos z.2.2).ne')).continuousOn.mul hf.continuous

/-- One extra power of decay gives a phase ball outside which the
weighted values are at most one simultaneously on a compact slab. -/
theorem value_bound (hf : ClassicalBeforeFocus k f) (p : ℝ) (hT : T ∈ Ico (0 : ℝ) 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Vel × Vel,
      value p f t z ≤ R ∧ (z ∉ Metric.closedBall 0 R → value p f t z ≤ 1) := by
  let m := ⌈p⌉₊
  obtain ⟨R,hR,h⟩ := hf.rapid T hT (m+1)
  refine ⟨R,hR,fun t ht z => ?_⟩
  have hu : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1,ht.2.trans_lt hT.2⟩
  have hv : bracket z.2 ≤ 1 + ‖z‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2,norm_nonneg z]
  have hp : bracket z.2 ^ p ≤ (1 + ‖z‖)^m := by
    refine (Real.rpow_le_rpow_of_exponent_le (Regular.bracket_one _) (Nat.le_ceil p)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (bracket_pos _).le hv _
  have hw : (1 + ‖z‖) * value p f t z ≤ R := by
    have hh := h t ht z
    rw [pow_succ',mul_assoc] at hh
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (hf.nonneg t hu _ _))
      (by positivity : 0 ≤ 1 + ‖z‖)).trans hh
  refine ⟨(le_mul_of_one_le_left (value_nonneg hf p hu z)
    (le_add_of_nonneg_right (norm_nonneg _))).trans hw,fun hz => ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hz
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + ‖z‖)
  rw [mul_one]
  exact hw.trans (hz.le.trans (le_add_of_nonneg_left zero_le_one))

/-- A uniform upper bound on a phase slice bounds its extended supremum. -/
theorem peak_le (hf : ClassicalBeforeFocus k f) {p M : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (h : ∀ z, value p f t z ≤ M) : velocityPeak p (f t) ≤ ENNReal.ofReal M := by
  refine iSup_le fun z => ?_
  change ‖value p f t z‖ₑ ≤ _
  rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (value_nonneg hf p ht z)]
  exact ENNReal.ofReal_le_ofReal (h z)

/-- At all pre-singular times the extended peak is finite. -/
theorem peak_lt_top (hf : ClassicalBeforeFocus k f) (p : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    velocityPeak p (f t) < ⊤ := by
  obtain ⟨R,_,hR⟩ := value_bound hf p ht
  exact (peak_le hf ht (fun z => (hR t ⟨ht.1,le_rfl⟩ z).1)).trans_lt ENNReal.ofReal_lt_top

/-- The enlarged supremum dominates each value. -/
theorem value_le_majorant (hf : ClassicalBeforeFocus k f) (p : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
    (z : Vel × Vel) : value p f t z ≤ majorant p f t := by
  refine le_trans ?_ (le_max_right _ _)
  rw [← ENNReal.ofReal_le_iff_le_toReal (peak_lt_top hf p ht).ne]
  have h : ‖value p f t z‖ₑ ≤ velocityPeak p (f t) := le_iSup (fun y => ‖value p f t y‖ₑ) z
  rwa [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (value_nonneg hf p ht z)] at h

private theorem compact_max_continuous {X : Type} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {F : ℝ → X → ℝ} {S : Set ℝ}
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ univ)) :
    ContinuousOn (fun t => sSup (F t '' K)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hK.continuous_sSup (f := fun (s : S) => F s) (hF.comp_continuous
    (f := fun q : S × X => ((q.1 : ℝ),q.2)) (by fun_prop)
    (fun q => ⟨q.1.property,mem_univ _⟩))

private theorem majorant_eq (hf : ClassicalBeforeFocus k f) (p : ℝ)
    (ht : t ∈ Ico (0 : ℝ) 1) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ z, z ∉ Metric.closedBall 0 R → value p f t z ≤ 1) :
    majorant p f t = sSup ((fun z => max 1 (value p f t z)) '' Metric.closedBall 0 R) := by
  let F := fun z => max 1 (value p f t z)
  have hF : Continuous F := continuous_const.max
    ((value_continuous hf p).comp_continuous (f := fun z => (t,z))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩))
  obtain ⟨x,_,he,hx⟩ := (isCompact_closedBall (0 : Vel × Vel) R).exists_sSup_image_eq_and_ge
    ⟨0,Metric.mem_closedBall_self hR⟩ hF.continuousOn
  have h₁ : 1 ≤ F x := le_max_left _ _
  refine Eq.trans ?_ he.symm
  refine le_antisymm (max_le h₁ (ENNReal.toReal_le_of_le_ofReal
    (zero_le_one.trans h₁) (peak_le hf ht ?_)))
    (max_le (one_le_majorant ..) (value_le_majorant hf p ht x))
  intro z
  by_cases hz : z ∈ Metric.closedBall 0 R
  · exact (le_max_right _ _).trans (hx z hz)
  exact (hb z hz).trans h₁

/-- Continuity of max(1,B) on any compact slab before time one. -/
theorem majorant_continuous (hf : ClassicalBeforeFocus k f) (p : ℝ) (hT : T ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (majorant p f) (Icc 0 T) := by
  obtain ⟨R,hR,hb⟩ := value_bound hf p hT
  let F := fun (s : ℝ) (z : Vel × Vel) => max 1 (value p f s z)
  have hsub : Icc (0 : ℝ) T ⊆ Ico 0 1 := fun _ h => ⟨h.1,h.2.trans_lt hT.2⟩
  have hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) T ×ˢ univ) :=
    continuousOn_const.sup ((value_continuous hf p).mono (prod_mono hsub Subset.rfl))
  refine (compact_max_continuous (isCompact_closedBall 0 R) hF).congr ?_
  intro s hs
  exact majorant_eq hf p (hsub hs) hR (fun z => (hb s hs z).2)

end Continuation

end BoltzmannBlowup
