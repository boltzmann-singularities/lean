module

public import BoltzmannBlowup.Fluid.Classical.Main

/-!
# Preserving the precise initial data in the phase regularity argument

§5.2, `eq:control`. The same construction as `Classical.scheme` works on a closed
subinterval without assuming any extension of the mild solution beyond
the right endpoint. Here the datum is fixed throughout the iteration and
the input bound is the given B. This permits estimates uniform across
families and the use of a later reference time for each finite cut.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Fluid.Classical
namespace BoltzmannBlowup.Fluid.TruncatedJets


variable {ε T S B : ℝ} {F : Gas}

/-- A phase approximation with exact smooth datum and a prescribed bound on all collision
inputs. The solution is needed only on the interval being estimated. -/
theorem exact_scheme (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (hB : 0 < B)
    (hF : Mild.Solution ε T S B F) (hg : Data ε T F (fun _ => F)) :
    ∃ q : Scheme ε T S F, q.g = (fun _ => F) ∧
      ∀ n, Mild.Weighted ε T S B (q.input n) := by
  obtain ⟨C,h⟩ := Mild.kernel_bounds (U := S) hε (hS.trans hST.le) (by linarith)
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
  let P : ℕ → Gas := Nat.rec 0 (fun n p => update ε F (scale (c n) p))
  have hp (n : ℕ) : P (n+1) = update ε F (scale (c n) (P n)) := rfl
  have hs (n : ℕ) : Slab S (P n) := by
    induction n with
    | zero => exact Slab.zero _
    | succ n ih => exact (ih.scale (hc n)).update ε (hg.rapid 0)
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
      apply error_step h hε (hS.trans hST.le) hB hF (hscaled n ih).1 (hd n).le
        (hscaled n ih).2 _ t ht x v
      intro y u
      rw [sub_self,abs_zero]
      exact mul_nonneg (half_pos (hd n)).le (Gain.envelope_pos ..).le
  have hw (n : ℕ) := (hscaled n (hclose n)).1
  refine ⟨⟨fun _ => F,hg,id,c,hc,fun n t => damp_le hB (hE n t),P,rfl,hp,hs,
    ⟨B,hB,hw⟩,fun η hη => ?_⟩,rfl,hw⟩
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

end BoltzmannBlowup.Fluid.TruncatedJets
