module

public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Local
public import BoltzmannBlowup.Fluid.GaussianPulse.Domination

/-!
# Central annuli of the Gaussian series

The lower estimate after `eq:data` uses the part of `eq:pulse` where
the physical foot Y vanishes and K ≤ r‖v‖/ε ≤ 3K. On this set all
three factors in the correction are one. The signed term costs at
most half the correction. This works uniformly at every time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Tail

open Pulse Lift

variable {S : Packets} {N n J : ℕ} {ε T d t : ℝ} {x v : Vel}

/-- The plateau of the velocity cutoff in (3.4). -/
def Annulus (ε : ℝ) (n : ℕ) (v : Vel) : Prop :=
  speed n ≤ radius n * ‖v‖ / ε ∧ radius n * ‖v‖ / ε ≤ 3 * speed n

/-- The annulus in physical velocity coordinates. -/
theorem annulus_iff (hε : 0 < ε) :
    Annulus ε n v ↔ velocity ε n ≤ ‖v‖ ∧ ‖v‖ ≤ 3 * velocity ε n := by
  have hp := div_pos (radius_pos n) hε
  have he : radius n / ε * velocity ε n = speed n := by
    rw [radius,velocity,← mul_assoc,div_mul_cancel₀ _ hε.ne',sc_mul,neg_add_cancel_left,speed]
  rw [Annulus,← div_mul_eq_mul_div,← he,mul_left_comm (3:ℝ)]
  exact ⟨fun h => ⟨le_of_mul_le_mul_left h.1 hp,le_of_mul_le_mul_left h.2 hp⟩,
    fun h => ⟨mul_le_mul_of_nonneg_left h.1 hp.le,mul_le_mul_of_nonneg_left h.2 hp.le⟩⟩

/-- Pointwise comparisons valid beyond a common lower cutoff. -/
structure Controls (S : Packets) (d : ℝ) (N : ℕ) : Prop where
  /-- Every contributing signed packet is above its threshold. -/
  valid : Data.Valid S N
  /-- Two-sided comparison with the Gaussian correction. -/
  compare : ∀ n ≥ N, ∀ p : Phase,
    positivePart d n p / 2 ≤ profile S d n p ∧ profile S d n p ≤ 2 * positivePart d n p

/-- The same lower index works for all upper truncations and every time. -/
theorem eventually_controls (hS : Slow S) (hd : d ≤ 1/128) :
    ∀ᶠ N in atTop, Controls S d N := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (profile_control hS hd)
  filter_upwards [Data.eventually_valid S,eventually_ge_atTop k] with N hN hn
  exact ⟨hN,fun n h => hk n (hn.trans h)⟩

/-- Each sufficiently late physical shell is nonnegative. -/
theorem Controls.nonneg (hN : Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (T t : ℝ) (x v : Vel) : 0 ≤ shell ε T S d n t x v :=
  mul_nonneg (pow_nonneg (div_pos (radius_pos n) hε).le _)
    ((div_nonneg (positivePart_nonneg _ _ _) (by norm_num)).trans (hN.compare n hn _).1)

/-- The entire incoming tail is nonnegative. -/
theorem Controls.series_nonneg (hN : Controls S d N) (hε : 0 < ε)
    (T t : ℝ) (x v : Vel) : 0 ≤ series ε T S d N t x v :=
  tsum_nonneg (fun j => hN.nonneg hε (Nat.le_add_right N j) T t x v)

/-- Transverse and axial bracket weights both attain one at the foot of the flight. -/
theorem correction_at_foot (hε : 0 < ε) (hY : Y ε T t x v = 0) (hv : Annulus ε n v)
    (d : ℝ) : positivePart d n (chart ε T n t x v) = sc n (-d) * (speed n ^ 3)⁻¹ := by
  have he : ‖(chart ε T n t x v).2‖ = radius n * ‖v‖ / ε := by
    rw [chart,norm_smul_of_nonneg (div_pos (sc_pos _ _) hε).le,div_mul_eq_mul_div,radius]
  have hz : ζ (‖(chart ε T n t x v).2‖ / speed n) = 1 := by
    rw [he]
    exact ζ_one ((le_div_iff₀ (speed_pos n)).mpr (by simpa only [one_mul] using hv.1))
      ((div_le_iff₀ (speed_pos n)).mpr hv.2)
  have hy : (chart ε T n t x v).1 = 0 := by simp [chart,hY]
  rw [positivePart,correction,hz,hy]
  simp [gaussian,shape,axial,transverse]

/-- Conversion of the packet amplitude to physical velocity volume. -/
theorem height (hε : 0 < ε) (n : ℕ) (d : ℝ) :
    (radius n / ε)^3 * (sc n (-d) * (speed n ^ 3)⁻¹) =
      (velocity ε n ^ 3)⁻¹ * sc n (-d) := by
  have hr := radius_pos n
  have hk := speed_pos n
  rw [velocity_eq]
  field_simp

/-- Lower bound at the plateau of a single shell, with the exact physical scale. -/
theorem Controls.lower (hN : Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (hY : Y ε T t x v = 0) (hv : Annulus ε n v) :
    (velocity ε n ^ 3)⁻¹ * sc n (-d) / 2 ≤ shell ε T S d n t x v := by
  have hr := div_pos (radius_pos n) hε
  rw [← height hε,← correction_at_foot hε hY hv,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hN.compare n hn _).1 (pow_nonneg hr.le _)

/-- The lower bound survives every partial sum containing this shell,
as well as the full series. -/
theorem Controls.include_shell (hN : Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (T t : ℝ) (x v : Vel) :
    shell ε T S d n t x v ≤ series ε T S d N t x v ∧
    ∀ J, n < N+J → shell ε T S d n t x v ≤ segment ε T S d N J t x v := by
  have hcut (J : ℕ) (hJ : n < N+J) :
      shell ε T S d n t x v ≤ segment ε T S d N J t x v := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Data.segment_apply]
    exact Finset.single_le_sum (f := fun j => shell ε T S d (N+j) t x v)
      (fun j _ => hN.nonneg hε (Nat.le_add_right _ _) T t x v)
      (Finset.mem_range.mpr (by omega : k < J))
  refine ⟨?_,hcut⟩
  obtain ⟨J,hJ,he⟩ := ((eventually_gt_atTop n).and
    (Data.eventually_segment hε T S d N ‖v‖)).exists
  rw [← he t x v le_rfl]
  exact hcut J (by omega)

/-- The bracket form of the lower estimate following (3.6). -/
theorem Controls.bracket_lower (hN : Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (hY : Y ε T t x v = 0) (hv : Annulus ε n v) :
    radius n ^ d / 2 * bracket v ^ (-(3:ℝ)) ≤ shell ε T S d n t x v := by
  have hs := ((annulus_iff hε).mp hv).1.trans (norm_le_bracket v)
  refine le_trans ?_ (hN.lower hε hn hY hv)
  rw [radius,sc_rpow,neg_one_mul,Real.rpow_neg (bracket_pos _).le,Real.rpow_ofNat,
    mul_div_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (pow_pos (velocity_pos hε _) _) (pow_le_pow_left₀ (velocity_pos hε _).le hs _))
    (half_pos (sc_pos _ _)).le

end BoltzmannBlowup.Fluid.GaussianPulse.Tail
