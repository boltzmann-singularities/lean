module

public import BoltzmannBlowup.Fluid.Pulse.CurrentCost
public import BoltzmannBlowup.Fluid.Pulse.Net

/-!
# The single-shell current error

In physical coordinates we subtract the localised target from the
actual current. The three estimates from `eq:net` and the positive
and signed corrections then give a scalar upper bound in the norm
of `eq:free`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T d t δ : ℝ} {n : ℕ} {u : Field} {S : Packets}

/-- Error relative to one term of the partition in time. -/
def currentError (ε T : ℝ) (S : Packets) (u : Field) (d : ℝ) (t : ℝ) (n : ℕ) :=
  current ε (cell ε T S d n) t - χ (clock T t n) • u t

/-- The packet clock and inverse spatial factor recover the original time. -/
theorem clock_time (T t : ℝ) (n : ℕ) :
    T - sc n (-1)^2 * clock T t n = t := by
  rw [clock,← mul_assoc,sc_pow,sc_mul]
  norm_num

/-- The localised target belongs to X even when the full representative is
only known on the interval of the profile hypothesis. -/
theorem profile_piece (hu : Profile T u) (hr : sc n (-1) ∈ scaleRange T) (t : ℝ) :
    MemX (χ (clock T t n) • u t) := by
  by_cases hs : clock T t n ∈ Ioo ((1:ℝ)/4) 4
  · have ht := profile_time hr (Ioo_subset_Icc_self hs)
    rw [clock_time] at ht
    exact (hu.mem t ht).smul _
  rw [χ_zero _ hs,zero_smul]
  exact memX_zero

private theorem restore_profile (T t : ℝ) (u : Field) (n : ℕ) :
    χ (clock T t n) • u t =
      rescale (sc n 1) (χ (clock T t n) • profilePath T u (sc n (-1)) (clock T t n)) := by
  rw [profilePath,clock_time]
  funext x
  simp only [rescale,Pi.smul_apply,smul_smul,sc_mul n (-1) 1,neg_add_cancel,sc_zero,one_smul]
  rw [show sc n 1 * (χ (clock T t n) * sc n (-1)) = χ (clock T t n) by
    rw [mul_left_comm,sc_mul,add_neg_cancel,sc_zero,mul_one]]

/-- Error comparison for a rescaled packet, a correction to its lifted
current and a second correction for positivity. Both constructions have
the same time weights. -/
theorem shell_error {v a b : Vel → Vel} (ht : t < T)
    (hu : Profile T u) (hr : sc n (-1) ∈ scaleRange T)
    (ha : Approx T u (sc n (-1)) δ (S.P n))
    (hsplit : v = rescale (sc n 1) ((S.P n).U (clock T t n) + a + b))
    (hc : MemX a) (hp : MemX b) :
    MemX (v - χ (clock T t n) • u t) ∧
    Real.sqrt (ell T t) * xNorm (v - χ (clock T t n) • u t) ≤
      timeCost (clock T t n) * δ +
        clock T t n ^ ((1:ℝ)/4) * xNorm a +
        clock T t n ^ ((1:ℝ)/4) * xNorm b := by
  let s := clock T t n
  let f := (S.P n).U s
  let g := χ s • profilePath T u (sc n (-1)) s
  have hf : MemX f := (S.P n).U_mem s
  have hg : MemX g := by
    by_cases hs : s ∈ Ioo ((1:ℝ)/4) 4
    · exact (hu.path_mem hr (Ioo_subset_Icc_self hs)).smul _
    unfold g
    rw [χ_zero _ hs,zero_smul]
    exact memX_zero
  have he : v - χ (clock T t n) • u t = rescale (sc n 1) (f - g + a + b) := by
    rw [hsplit,restore_profile,← rescale_sub]
    change rescale (sc n 1) (f + a + b - g) = _
    congr 1
    abel
  have hm : MemX (f - g + a + b) := ((hf.sub hg).add hc).add hp
  rw [he]
  refine ⟨hm.rescale (sc_pos _ _),?_⟩
  rw [xNorm_rescale hm (sc_pos _ _),← mul_assoc,clock_factor ht]
  have hs := clock_pos ht n
  have hu := (xNorm_add_le ((hf.sub hg).add hc) hp).trans
    (add_le_add_left (xNorm_add_le (hf.sub hg) hc) _)
  refine (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hs.le _)).trans ?_
  rw [mul_add,mul_add]
  refine add_le_add_left (add_le_add_left ?_ _) _
  have hδ : xNorm (f - g) ≤ δ / (1+s^2) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact ha s
  exact (mul_le_mul_of_nonneg_left hδ (Real.rpow_nonneg hs.le _)).trans_eq (by
    unfold timeCost s
    ring)

private theorem approx_error (hε : 0 < ε) (ht : t < T)
    (hu : Profile T u) (hr : sc n (-1) ∈ scaleRange T)
    (hn : Ready S n) (ha : Approx T u (sc n (-1)) δ (S.P n))
    (hc : MemX (cutoffCurrent S n (displacement T t n)))
    (hp : MemX (positiveCurrent d n (displacement T t n))) :
    MemX (currentError ε T S u d t n) ∧
    Real.sqrt (ell T t) * xNorm (currentError ε T S u d t n) ≤
      timeCost (clock T t n) * δ +
        clock T t n ^ ((1:ℝ)/4) * xNorm (cutoffCurrent S n (displacement T t n)) +
        clock T t n ^ ((1:ℝ)/4) * xNorm (positiveCurrent d n (displacement T t n)) := by
  exact shell_error ht hu hr ha (hn.current_split hε T d t) hc hp

/-- A sequence of costs controlling every sufficiently high shell. -/
theorem Tracks.error (hS : Tracks T u S) (hε : 0 < ε) (hT : 0 < T)
    (hu : Profile T u) (hd : -(1:ℝ)/256 ≤ d) :
    ∃ (e : ℕ → ℝ) (A B : ℝ), Tendsto e atTop (𝓝 0) ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ᶠ n in atTop, ∀ t < T, MemX (currentError ε T S u d t n) ∧
        Real.sqrt (ell T t) * xNorm (currentError ε T S u d t n) ≤ currentCost T e A B t n := by
  obtain ⟨e,he,h⟩ := hS
  obtain ⟨A,hA,hc⟩ := cutoff_rate S
  obtain ⟨B,hB,hp⟩ := positive_rate
  refine ⟨e,A,B,he,hA,hB,?_⟩
  filter_upwards [S.eventually_ready,eventually_scale hT,h,hc] with n hn hr ha hc' t ht
  obtain ⟨hm,hs⟩ := hc' (clock T t n) (clock_pos ht n).le
  obtain ⟨hm',hs'⟩ := hp d hd n (clock T t n) (clock_pos ht n).le
  obtain ⟨hm'',hu⟩ := approx_error hε ht hu hr hn ha hm hm'
  refine ⟨hm'',hu.trans (add_le_add (add_le_add_right ?_ _) hs')⟩
  rw [clock_root ht,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)

end BoltzmannBlowup.Fluid.Pulse
