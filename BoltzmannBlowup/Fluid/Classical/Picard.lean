module

public import BoltzmannBlowup.Fluid.Classical.Error

/-!
# Construction of the smooth approximation scheme

Section 5, `eq:control` and `eq:data`. Each step improves the error by one
geometric factor throughout a fixed slab. In particular this argument
needs no smallness in the constants for the higher derivatives of the
freshly truncated initial data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {ε T S B C : ℝ} {F : Gas} {g : ℕ → Gas}

private theorem scheme_of_solution (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (hB : 0 < B)
    (h : Mild.KernelBounds ε T S C) (hF : Mild.Solution ε T S B F)
    (hg : Data ε T F g) : Nonempty (Scheme ε T S F) := by
  let K := rate ε B C
  have hC := h.pos
  have hK : 0 ≤ K := by unfold K rate; positivity
  let d (n : ℕ) := B * (1 / 2 : ℝ) ^ n
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hd' (n : ℕ) : d (n+1) = d n / 2 := by unfold d; rw [pow_succ]; ring
  let E (n : ℕ) (t : ℝ) := d n * Mild.clock T K t
  have hE (n : ℕ) (t : ℝ) : 0 ≤ E n t := mul_nonneg (hd _).le (Mild.clock_pos ..).le
  let c (n : ℕ) (t : ℝ) := damp B (E n t)
  have hc (n : ℕ) : ContinuousOn (c n) (Icc 0 S) := by
    have he : ContinuousOn (E n) (Icc 0 S) := (Mild.clock_continuous hS _ _).const_mul _
    exact continuousOn_const.div (continuousOn_const.add he)
      (fun t _ => (add_pos_of_pos_of_nonneg hB (hE n t)).ne')
  have hindex (n : ℕ) : ∃ j, ∀ x v, |g j 0 x v - F 0 x v| ≤ d n / 2 * envelope ε T 0 x v :=
    (hg.approx (d n / 2) (half_pos (hd n))).exists
  choose j hj using hindex
  let P : ℕ → Gas := Nat.rec 0 (fun n p => update ε (g (j n)) (scale (c n) p))
  have hp (n : ℕ) : P (n+1) = update ε (g (j n)) (scale (c n) (P n)) := rfl
  have hs (n : ℕ) : Slab S (P n) := by
    induction n with
    | zero => exact Slab.zero _
    | succ n ih =>
      rw [hp]
      exact (ih.scale (hc n)).update ε (hg.rapid _)
  let Close (n : ℕ) := ∀ t ∈ Icc 0 S, ∀ x v,
    |P n t x v - F t x v| ≤ E n t * envelope ε T t x v
  have hscaled (n : ℕ) (hn : Close n) :
      Mild.Weighted ε T S B (scale (c n) (P n)) ∧
      ∀ t ∈ Icc 0 S, ∀ x v, |scale (c n) (P n) t x v - F t x v| ≤
        2 * E n t * envelope ε T t x v := by
    have ha (t : ℝ) (ht : t ∈ Icc 0 S) (x v : Vel) :=
      damp_estimate hB (hE n t) (Gain.envelope_pos ε T t x v).le (hF.bound t ht x v)
        (hn t ht x v)
    exact ⟨⟨((hs n).scale (hc n)).continuous,fun t ht x v => (ha t ht x v).1⟩,
      fun t ht x v => (ha t ht x v).2⟩
  have hclose (n : ℕ) : Close n := by
    induction n with
    | zero =>
      intro t ht x v
      change |0 - F t x v| ≤ _
      rw [zero_sub, abs_neg]
      refine (hF.bound t ht x v).trans (mul_le_mul_of_nonneg_right ?_
        (Gain.envelope_pos _ _ _ _ _).le)
      simpa only [E,d,pow_zero,mul_one] using
        le_mul_of_one_le_right hB.le (Mild.clock_one hK T t)
    | succ n ih =>
      intro t ht x v
      rw [hp, show E (n+1) t = d n / 2 * Mild.clock T K t by unfold E; rw [hd']]
      exact error_step h hε (hS.trans hST.le) hB hF (hscaled n ih).1 (hd n).le
        (hscaled n ih).2 (hj n) t ht x v
  refine ⟨⟨g,hg,j,c,hc,fun n t => damp_le hB (hE n t),P,rfl,hp,hs,
    ⟨B,hB,fun n => (hscaled n (hclose n)).1⟩,fun η hη => ?_⟩⟩
  have hlim : Tendsto (fun n => d n * Mild.clock T K S * 2) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
    simpa only [d, mul_zero, zero_mul] using
      (((hpow.const_mul B).mul_const (Mild.clock T K S)).mul_const 2)
  filter_upwards [hlim.eventually (gt_mem_nhds hη)] with n hn
  intro t ht x v
  refine (hclose n t ht x v).trans (le_trans ?_ hn.le)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Mild.clock_mono hK T ht.2) (hd n).le)
    (Gain.envelope_le_two ε T t x v) (Gain.envelope_pos _ _ _ _ _).le (hE n S)

/-- On any compact time interval before focusing we have a smooth
approximation scheme with a uniform collision envelope. -/
theorem scheme {U : ℝ} (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (hTU : T ≤ U)
    (hB : 0 ≤ B) (hF : Mild.Solution ε T U B F) (hg : Data ε T F g) :
    Nonempty (Scheme ε T S F) := by
  obtain ⟨C,hc⟩ := Mild.kernel_bounds (U := S) hε (hS.trans hST.le) (by linarith)
  have hf := (hF.restrict (hST.le.trans hTU)).enlarge
    (show B ≤ B+1 from le_add_of_nonneg_right zero_le_one)
  exact scheme_of_solution hε hS hST (by positivity : 0 < B+1) hc hf hg

end BoltzmannBlowup.Fluid.Classical
