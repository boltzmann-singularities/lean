module

public import BoltzmannBlowup.Fluid.Pulse.Packets
public import BoltzmannBlowup.Fluid.Pulse.Time
public import BoltzmannBlowup.Fluid.Space.Paths

/-!
# Finite approximation nets and diagonal choice

Equation `eq:net` in §3 is obtained by approximating each of finitely
many paths, absorbing their finitely many support thresholds and
derivative constants, then increasing the accuracy slowly. The diagonal
does not discard any of the geometric scales of `eq:pulse`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace BoltzmannBlowup.Fluid.Pulse

open Lift

variable {T : ℝ} {u : Field}

/-- Weighted approximation at one scale, for all times including the exterior
of the rescaled time window. -/
def Approx (T : ℝ) (u : Field) (r δ : ℝ) (P : Packet) : Prop :=
  ∀ s, (1+s^2) * xNorm (P.U s - χ s • profilePath T u r s) ≤ δ

/-- The approximation obtained after diagonalisation. -/
def Tracks (T : ℝ) (u : Field) (S : Packets) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Approx T u (sc n (-1)) (e n) (S.P n)

/-- All sufficiently small dyadic scales lie in the profile range. -/
theorem eventually_scale (hT : 0 < T) : ∀ᶠ n in atTop, sc n (-1) ∈ scaleRange T := by
  filter_upwards [(tendsto_sc_zero (by norm_num : (-1:ℝ) < 0)).eventually
    (gt_mem_nhds (half_pos (Real.sqrt_pos.mpr hT)))] with n hn
  exact ⟨sc_pos _ _, hn⟩

private theorem approx_transfer (hu : Profile T u) {δ r r' : ℝ} (hδ : 0 < δ)
    (hr : r ∈ scaleRange T) (hr' : r' ∈ scaleRange T)
    (hd : ∀ s ∈ profileWindow, xNorm (profilePath T u r s - profilePath T u r' s) ≤ δ/34)
    {P : Packet} (hp : Approx T u r' (δ/2) P) : Approx T u r δ P := by
  intro s
  have hb := hp s
  by_cases hs : s ∈ Ioo ((1:ℝ)/4) 4
  · have hw : s ∈ profileWindow := Ioo_subset_Icc_self hs
    have hm := hu.path_mem hr hw
    have hm' := hu.path_mem hr' hw
    have hc : 1+s^2 ≤ 17 := by nlinarith only [hs.1, hs.2]
    have hk := xNorm_triangle (P.U_mem s) (hm'.smul (χ s)) (hm.smul (χ s))
    rw [← smul_sub, xNorm_smul _ (hm'.sub hm), xNorm_sub_comm (profilePath T u r' s)] at hk
    refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1+s^2)).trans ?_
    rw [mul_add]
    have hl := mul_le_mul hc
      (mul_le_mul (χ_abs_le s) (hd s hw) (xNorm_nonneg _) zero_le_one)
      (mul_nonneg (abs_nonneg _) (xNorm_nonneg _)) (by norm_num)
    linarith only [hl, hb]
  · rw [χ_zero s hs, zero_smul] at hb ⊢
    exact hb.trans (half_le_self hδ.le)

/-- Weighted approximation with a prescribed property of the packet.
For (3.1) we retain the spatial transform identity, spectral support
and all the mixed derivative estimates. -/
def ApproximationIn (C : Packet → Prop) : Prop :=
  ∀ (W : Field) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ →
    (∀ s, s ∉ Ioo ((1:ℝ)/4) 4 → χ s = 0) →
    (∀ s ∈ Icc ((1:ℝ)/4) 4, MemX (W s)) →
    (∀ s ∈ Icc ((1:ℝ)/4) 4, solenoidal (W s)) →
    (∀ s ∈ Icc ((1:ℝ)/4) 4, Tendsto (fun t => xNorm (W t - W s))
      (𝓝[Icc ((1:ℝ)/4) 4] s) (𝓝 0)) →
    ∀ δ > (0:ℝ), ∃ P : Packet, C P ∧ ∀ s, (1+s^2) * xNorm (P.U s - χ s • W s) ≤ δ

private theorem approximation_unrestricted (h : Approximation) :
    ApproximationIn (fun _ => True) := by
  intro W X hX hz hm hf ht δ hδ
  obtain ⟨P,hP⟩ := h W X hX hz hm hf ht δ hδ
  exact ⟨P,trivial,hP⟩

/-- At any fixed accuracy, the approximating packets can be subjected
to any tests that hold eventually for every fixed packet. -/
theorem approximation_within {C : Packet → Prop} (hinv : ApproximationIn C)
    (hT : 0 < T) (hu : Profile T u)
    {δ : ℝ} (hδ : 0 < δ) {q : ℕ → Packet → Prop}
    (hq : ∀ P, ∀ᶠ n in atTop, q n P) :
    ∀ᶠ n in atTop, ∃ P : Packet, C P ∧ Approx T u (sc n (-1)) δ P ∧ q n P := by
  obtain ⟨F, hF, hnet⟩ := hu.net (δ/34) (by positivity)
  have hcover (r : ℝ) (hr : r ∈ F) : ∀ᶠ n in atTop, ∃ P : Packet,
      C P ∧ Approx T u r (δ/2) P ∧ q n P := by
    have h := hF r hr
    obtain ⟨P,hC,hP⟩ := hinv (profilePath T u r) χ χ_smooth χ_zero
      (fun _ hs => hu.path_mem h hs) (fun _ hs => hu.path_div h hs)
      (hu.continuous r h) (δ/2) (half_pos hδ)
    exact (hq P).mono fun _ hn => ⟨P,hC,hP,hn⟩
  filter_upwards [eventually_scale hT, (F.eventually_all).mpr hcover] with n hn hp
  obtain ⟨r,hr,hd⟩ := hnet _ hn
  obtain ⟨P,hC,hP,hq₁⟩ := hp r hr
  exact ⟨P, hC, approx_transfer hu hδ hn (hF r hr) hd hP, hq₁⟩

/-- At any fixed accuracy, the approximating packets can be subjected
to any tests that hold eventually for every fixed packet. -/
theorem approximation_with (hinv : Approximation) (hT : 0 < T) (hu : Profile T u)
    {δ : ℝ} (hδ : 0 < δ) {q : ℕ → Packet → Prop}
    (hq : ∀ P, ∀ᶠ n in atTop, q n P) :
    ∀ᶠ n in atTop, ∃ P : Packet, Approx T u (sc n (-1)) δ P ∧ q n P := by
  filter_upwards [approximation_within (approximation_unrestricted hinv) hT hu hδ hq] with n hn
  obtain ⟨P,_,hp,ht⟩ := hn
  exact ⟨P,hp,ht⟩

/-- For each fixed accuracy and order, the threshold tests are met eventually
by approximations from a finite net. -/
theorem approx_eventually (hinv : Approximation) (hT : 0 < T) (hu : Profile T u)
    {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∀ᶠ n in atTop, ∃ P : Packet, Approx T u (sc n (-1)) δ P ∧
      P.K₀ ≤ sc n κ ∧ ∀ j ≤ m, price P j ≤ sc n γ := by
  apply approximation_with hinv hT hu hδ
  intro P
  exact ((tendsto_sc (by norm_num [κ] : 0 < κ)).eventually
      (eventually_ge_atTop P.K₀)).and
    ((eventually_all_finite (finite_Iic m)).mpr fun j _ =>
      tendsto_allowance.eventually (eventually_ge_atTop _))

/-- The largest of the support threshold and the two derivative constants
of the lift for order i and decay exponent L. -/
def liftConstant (P : Packet) (i L : ℕ) : ℝ :=
  max P.K₀ (max (P.bound i L).choose (P.joint_bound i L).choose)

/-- Subpower growth at every fixed order as in §3 following (3.3).
This applies also to simultaneous linear changes and translations. -/
def Slow (S : Packets) : Prop :=
  ∀ i L : ℕ, ∀ η > (0:ℝ), ∀ᶠ n in atTop, liftConstant (S.P n) i L ≤ sc n η

private theorem slow_diagonal {p : ℕ → ℕ → Prop}
    (hp : ∀ m, ∀ᶠ n in atTop, p n m) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, p n (j n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (p n) n, Filter.tendsto_atTop.mpr ?_, ?_⟩
  · intro m
    filter_upwards [hp m, eventually_ge_atTop m] with n hn hm
    exact Nat.le_findGreatest hm hn
  · filter_upwards [hp 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn

/-- A diagonal for all derivative orders, all decay exponents and every
positive power allowance. The accuracy and the exponents tend to zero
along the same choice of finite nets. The additional property holds
at every index, including the unused initial segment. -/
theorem exists_slow_packets_in {C : Packet → Prop} (hinv : ApproximationIn C)
    (hT : 0 < T) (hu : Profile T u) :
    ∃ S : Packets, Tracks T u S ∧ Slow S ∧ ∀ n, C (S.P n) := by
  let d (m : ℕ) : ℝ := 1 / (m+1:ℝ)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd' (m) : 0 < d m := by unfold d; positivity
  let p (n m : ℕ) := ∃ P : Packet, C P ∧ Approx T u (sc n (-1)) (d m) P ∧
    ∀ i ≤ m, ∀ L ≤ m, liftConstant P i L ≤ sc n (d m)
  have hp (m : ℕ) : ∀ᶠ n in atTop, p n m := by
    apply approximation_within hinv hT hu (hd' m)
    intro P
    exact (eventually_all_finite (finite_Iic m)).mpr fun i _ =>
      (eventually_all_finite (finite_Iic m)).mpr fun L _ =>
        (tendsto_sc (hd' m)).eventually (eventually_ge_atTop _)
  obtain ⟨j,hj,hdg⟩ := slow_diagonal hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp hdg
  let E := {P : Packet // C P}
  have hE (n) (hn : N ≤ n) : ∃ P : E, Approx T u (sc n (-1)) (d (j n)) P.val ∧
      ∀ i ≤ j n, ∀ L ≤ j n, liftConstant P.val i L ≤ sc n (d (j n)) := by
    obtain ⟨P,hC,hP⟩ := hN n hn
    exact ⟨⟨P,hC⟩,hP⟩
  have : Nonempty E := ⟨(hE N le_rfl).choose⟩
  choose! Q happrox hprice using hE
  let P (n : ℕ) := (Q n).val
  have hs (i L : ℕ) {η : ℝ} (hη : 0 < η) :
      ∀ᶠ n in atTop, liftConstant (P n) i L ≤ sc n η := by
    filter_upwards [eventually_ge_atTop N, hj.eventually (eventually_ge_atTop i),
      hj.eventually (eventually_ge_atTop L), (hd.comp hj).eventually_lt_const hη] with n hn hi hL he
    exact (hprice n hn i hi L hL).trans (sc_le _ he.le)
  have ha : ∀ᶠ n in atTop, (P n).K₀ ≤ sc n κ :=
    (hs 0 0 (by norm_num [κ] : 0 < κ)).mono fun _ h => (le_max_left _ _).trans h
  have hg (i : ℕ) : ∀ᶠ n in atTop, price (P n) i ≤ sc n γ :=
    (hs i 4096 (by norm_num [γ] : 0 < γ)).mono fun _ h => (le_max_right _ _).trans h
  exact ⟨⟨P,ha,hg⟩,⟨d ∘ j,hd.comp hj,eventually_atTop.mpr ⟨N,happrox⟩⟩,
    fun i L _ hη => hs i L hη, fun n => (Q n).property⟩

/-- A diagonal for all derivative orders, all decay exponents and every
positive power allowance. The accuracy and the exponents tend to zero
along the same choice of finite nets. -/
theorem exists_slow_packets (hinv : Approximation) (hT : 0 < T) (hu : Profile T u) :
    ∃ S : Packets, Tracks T u S ∧ Slow S := by
  obtain ⟨P,hp,hs,_⟩ := exists_slow_packets_in (approximation_unrestricted hinv) hT hu
  exact ⟨P,hp,hs⟩

/-- Actual diagonal sequence of packets, with the weight of `eq:net`
and the required bounds on the derivatives of every fixed order. -/
theorem exists_packets (hinv : Approximation) (hT : 0 < T) (hu : Profile T u) :
    ∃ S : Packets, Tracks T u S := by
  obtain ⟨S,h,_⟩ := exists_slow_packets hinv hT hu
  exact ⟨S,h⟩

end BoltzmannBlowup.Fluid.Pulse
