module

public import Boltzmann.Construction.Compactness
public import Boltzmann.Geometry.IntegralBound
public import Boltzmann.Limit.Increments

/-!
# An integrable transport coefficient for either angular law

In the cutoff case of §3 one may take the large-jump term into the
weight along each line. A uniform bound for the full line integral gives
the third estimate of `eq:uniform`. For compactness in §5 it suffices to
have one time majorant at bounded velocities.

Equation (4.6) (`eq:uniform`). See `UniformWords.phaseBounds_general` and
`UniformWords.transportBounds_of_weight`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Filter Topology Geometry
open scoped ContDiff

/-- The properties of the weight in `eq:uniform` used for compactness and
the phase bounds on the error. -/
structure TransportWeight (D : Gas) : Prop where
  /-- Nonnegative integrands permit restriction to an initial time interval. -/
  nonneg : ∀ t x v, 0 ≤ D t x v
  /-- Full line integrals have a uniform bound. -/
  line : ∃ B : ℝ, 0 < B ∧ ∀ y v,
    IntegralBound (fun r => D r (y + r • v) v) B (volume.restrict (Icc (0 : ℝ) 2))
  /-- Local equicontinuity allows the time majorant to depend on the velocity radius. -/
  majorant : ∀ R : ℝ, 0 < R → ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 2) ∧
    ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ x v, ‖v‖ ≤ R → D t x v ≤ M t

variable {D : Gas} {p η : ℝ}

/-- The explicit weight from the primitive in `eq:phi` satisfies both requirements. -/
theorem transportWeight_E (hη₀ : 0 ≤ η) (hη : η < 1) : TransportWeight (E η) := by
  constructor
  · exact fun t x v => zero_le_one.trans (one_le_E η t x v)
  · refine ⟨16 / (1 - η), div_pos (by norm_num) (sub_pos.mpr hη), fun y v => ?_⟩
    have h02 : (0 : ℝ) ≤ 2 := by norm_num
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le h02).mp
      (E_line_integrable hη₀ hη y v), ?_⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h02]
    exact E_line_integral_le hη₀ hη y v
  · intro R _
    obtain ⟨M, hM, hm⟩ := E_local_majorant hη₀ hη R
    exact ⟨M, hM, fun t _ _ => hm t⟩

private theorem transport_error {B C : ℝ} (hC : 0 ≤ C)
    (hD : TransportWeight D)
    (hB : ∀ y v, IntegralBound (fun r => D r (y + r • v) v) B
      (volume.restrict (Icc (0 : ℝ) 2)))
    (g : Gas) (hc : ∀ y v, ContinuousOn (fun r => g r (y + r • v) v) (Icc 0 2))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 2, r ≠ 1 → ∀ y v,
      DifferentiableAt ℝ (fun b => g b (y + b • v) v) r ∧
      |alongDerivative g r y v| ≤ C * D r (y + r • v) v * W p r (y + r • v) v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    |g t x v - g 0 (x - t • v) v| ≤ B * C * W p t x v := by
  let y := x - t • v
  have hL := mul_nonneg hC (W_pos p 0 y v).le
  have hline := (hB y v).const_mul hL
  have h := norm_sub_le_integral_across_focus (hc y v) hline.integrable
    (s := 0) (t := t) (fun r hr hr' => by
      obtain ⟨h₁, h₂⟩ := hd r hr hr' y v
      refine ⟨h₁, h₂.trans_eq ?_⟩
      rw [W_on_characteristic]
      ring) le_rfl ht.1 ht.2
  have he : y + t • v = x := sub_add_cancel _ _
  rw [he, zero_smul, add_zero, Real.norm_eq_abs, intervalIntegral.integral_of_le ht.1] at h
  refine h.trans ((setIntegral_mono_set hline.integrable
    (.of_forall fun r => mul_nonneg hL (hD.nonneg r _ v))
    (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))).trans
    (hline.le.trans_eq ?_))
  rw [← W_on_characteristic p t y v, he]
  ring

section Families

variable {α : Type*} {F G : α → Gas} {ε : α → ℝ}

/-- Integration of the commuted transport equation with a general line weight. -/
theorem UniformWords.error_of_weight (h : UniformWords p η ε F D) (hD : TransportWeight D)
    (hG : ∀ a t, ContDiff ℝ ∞ (fun z : Vel × Vel => G a t z.1 z.2))
    (hf : ∀ a t y v, G a t (y + t • v) v = G a 0 y v)
    (h₀ : ∀ a, F a 0 = G a 0) (I : List TransportField) :
    Envelope (fun a t x v => ε a ^ 2 * W p t x v) (fun a => word I (F a - G a)) := by
  obtain ⟨C, hC, hd⟩ := h.transport I
  obtain ⟨B, hB, hbound⟩ := hD.line
  refine ⟨B * C, mul_nonneg hB.le hC, fun a t ht x v => ?_⟩
  have he := transport_error (mul_nonneg hC (sq_nonneg (ε a))) hD hbound
    (word I (F a)) (h.continuous I a) (hd a) ht x v
  have hfree := word_free_transport (hG a) (hf a) I t (x - t • v) v
  rw [sub_add_cancel] at hfree
  rw [word_congr (h₀ a) I, ← hfree] at he
  simp only [word_sub (h.smooth a t ht) (hG a t), Pi.sub_apply]
  exact he.trans_eq (by ring)

/-- The error bound for ordinary phase derivatives, uniform in the outer parameters. -/
theorem UniformWords.phase_error_of_weight (h : UniformWords p η ε F D)
    (hD : TransportWeight D)
    (hG : ∀ a t, ContDiff ℝ ∞ (fun z : Vel × Vel => G a t z.1 z.2))
    (hf : ∀ a t y v, G a t (y + t • v) v = G a 0 y v)
    (h₀ : ∀ a, F a 0 = G a 0) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j (F a - G a) t x v‖ ≤ C * (ε a ^ 2 * W p t x v) :=
  phaseD_envelope (F := fun a => F a - G a)
    (fun a t x v => mul_nonneg (sq_nonneg (ε a)) (W_pos p t x v).le)
    (fun a t ht => (h.smooth a t ht).sub (hG a t)) (h.error_of_weight hD hG hf h₀) j

end Families

variable {ε R : ℝ} {F G : ℕ → Gas}

private theorem component_control (h : UniformWords p η (fun _ => ε) F D)
    (hD : TransportWeight D) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hR : 0 < R)
    (hg : WordCombination F G) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 2) ∧
      ∀ n y v, ‖v‖ ≤ R →
        ContinuousOn (fun t => G n t (y + t • v) v) (Icc 0 2) ∧
        ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 →
          DifferentiableAt ℝ (fun r => G n r (y + r • v) v) t ∧
          |alongDerivative (G n) t y v| ≤ M t := by
  induction hg with
  | ofWord I =>
    obtain ⟨M, hM, hmaj⟩ := hD.majorant R hR
    obtain ⟨C, hC, hc⟩ := h.transport I
    refine ⟨fun r => C * ε ^ 2 * M r, Integrable.const_mul hM _,
      fun n y v hv => ⟨h.continuous I n y v, fun t ht ht' => ?_⟩⟩
    obtain ⟨hd, hle⟩ := hc n t ht ht' y v
    refine ⟨hd, hle.trans ?_⟩
    exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (hD.nonneg _ _ _))
      (W_le_one hp _ _ _)).trans
      (mul_le_mul_of_nonneg_left (hmaj t ht ht' _ _ hv) (by positivity))
  | sub _ _ ih₁ ih₂ =>
    obtain ⟨M, hM, hm⟩ := ih₁
    obtain ⟨L, hL, hl⟩ := ih₂
    refine ⟨M + L, hM.add hL, ?_⟩
    intro n y v hv
    refine ⟨(hm n y v hv).1.sub (hl n y v hv).1, ?_⟩
    intro t ht ht'
    obtain ⟨hd, hb⟩ := (hm n y v hv).2 t ht ht'
    obtain ⟨hd', hb'⟩ := (hl n y v hv).2 t ht ht'
    have he := hd.hasDerivAt.sub hd'.hasDerivAt
    exact ⟨he.differentiableAt,
      (congrArg abs he.deriv).trans_le ((abs_sub _ _).trans (add_le_add hb hb'))⟩
  | timeMul hg ih =>
    obtain ⟨M, hM, hm⟩ := ih
    obtain ⟨C, hC, hc⟩ := hg.envelope h.words
    have hi : IntegrableOn (fun _ => C * ε) (Icc (0 : ℝ) 2) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    refine ⟨fun t => C * ε + 2 * M t, hi.add (Integrable.const_mul hM 2), ?_⟩
    intro n y v hv
    refine ⟨continuousOn_id.mul (hm n y v hv).1, ?_⟩
    intro t ht ht'
    obtain ⟨hd, hb⟩ := (hm n y v hv).2 t ht ht'
    have he := (hasDerivAt_id' t).mul hd.hasDerivAt
    refine ⟨he.differentiableAt, (congrArg abs he.deriv).trans_le ?_⟩
    rw [one_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (hc n t (Ioo_subset_Icc_self ht) (y + t • v) v).trans
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hC hε) (W_le_one hp _ _ _)
    · rw [abs_mul, abs_of_pos ht.1]
      exact mul_le_mul ht.2.le hb (abs_nonneg _) (by norm_num)
  | @congr G H _ e ih =>
    obtain ⟨M, hM, hm⟩ := ih
    refine ⟨M, hM, ?_⟩
    intro n y v hv
    have he : (Icc (0 : ℝ) 2).EqOn (fun r => H n r (y + r • v) v)
        (fun r => G n r (y + r • v) v) := fun r hr => by simp only [e n r hr]
    refine ⟨(hm n y v hv).1.congr he, ?_⟩
    intro t ht ht'
    obtain ⟨hd, hb⟩ := (hm n y v hv).2 t ht ht'
    have he' := he.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)
    exact ⟨(hd.hasDerivAt.congr_of_eventuallyEq he').differentiableAt,
      (congrArg abs he'.deriv_eq).trans_le hb⟩

/-- Global phase bounds do not require a specific time coefficient. -/
theorem UniformWords.phaseBounds_general (h : UniformWords p η (fun _ => ε) F D)
    (hp : 0 ≤ p) (hε : 0 ≤ ε) : PhaseBounds F := by
  refine ⟨h.smooth, fun j => ?_⟩
  obtain ⟨C, hC, hb⟩ := h.phase (fun _ => hε) j
  exact ⟨C * ε, fun n t ht x v => (hb n t ht x v).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε (W_le_one hp _ _ _)) hC)⟩

/-- A local majorant of the weight gives the transport control in §5 for either law. -/
theorem UniformWords.transportBounds_of_weight (h : UniformWords p η (fun _ => ε) F D)
    (hD : TransportWeight D) (hp : 0 ≤ p) (hε : 0 ≤ ε) : TransportBounds F := by
  constructor
  · intro j n y v
    obtain ⟨A, hA⟩ := exists_reconstruction j
    have hc : ContinuousOn (fun t => evalAxes j (phaseAlong j (F n) y v t)) (Icc 0 2) := by
      apply continuousOn_pi.mpr
      intro J
      obtain ⟨_, _, hh⟩ := component_control h hD hp hε
        (show 0 < ‖v‖ + 1 by positivity) (phaseD_combination h.smooth j J)
      exact (hh n y v (by simp)).1
    exact (A.continuous.comp_continuousOn hc).congr (fun _ _ => (hA _).symm)
  · intro j R hR
    choose M hM hm using fun J =>
      component_control h hD hp hε hR (phaseD_combination h.smooth j J)
    obtain ⟨A, hA⟩ := exists_reconstruction j
    have hi : IntegrableOn (fun t => ∑ J, M J t) (Icc (0 : ℝ) 2) :=
      integrable_finsetSum _ (fun J _ => hM J)
    refine ⟨fun t => ‖A‖ * ∑ J, M J t, Integrable.const_mul hi _, ?_⟩
    intro n y v hv t ht ht'
    let G := fun r => evalAxes j (phaseAlong j (F n) y v r)
    let L := fun J => deriv (fun r => G r J) t
    have hd (J : Fin j → PhaseIndex) := (hm J n y v hv).2 t ht ht'
    have h₁ : HasDerivAt G L t := hasDerivAt_pi.mpr fun J => (hd J).1.hasDerivAt
    have h₂ : HasDerivAt (phaseAlong j (F n) y v) (A L) t :=
      (A.hasFDerivAt.comp_hasDerivAt t h₁).congr_of_eventuallyEq
        (.of_forall fun _ => (hA _).symm)
    have h₀ (J : Fin j → PhaseIndex) (_ : J ∈ Finset.univ) : 0 ≤ M J t :=
      (abs_nonneg _).trans (hd J).2
    refine ⟨h₂.differentiableAt, ?_⟩
    rw [h₂.deriv]
    refine (A.le_opNorm L).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg h₀)).mpr
    exact fun J => (hd J).2.trans (Finset.single_le_sum h₀ (Finset.mem_univ J))

end Boltzmann
