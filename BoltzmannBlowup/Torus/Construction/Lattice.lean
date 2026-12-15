module

public import BoltzmannBlowup.Torus.Defs

/-!
# Lattice Gaussian sums

The lattice sums behind the datum `eq:data` (1.2) and the weight `H` of
`eq:weights` (2.2). `∑ₖ exp(-c|y-k|²)` over `k ∈ ℤ³` factorises into three
one-dimensional theta sums. It is summable, periodic, jointly continuous and
bounded uniformly in `y` for `c` bounded below, and bounded below via the
nearest lattice point.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-- The lattice Gaussian sum. -/
def theta (c : ℝ) (y : Vel) : ℝ := ∑' k : Lattice, Real.exp (-(c * ‖y - lat k‖ ^ 2))

/-- A natural number is at most its square. -/
private lemma nat_le_sq (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
  have : k ≤ k * k := Nat.le_mul_self k
  rw [sq]; exact_mod_cast this

/-- One-dimensional theta sum: summable, with the bound
`∑ₙ exp(-c(a-n)²) ≤ 1 + 2/(1 - e^{-c₀})` for `c ≥ c₀ > 0`. -/
private lemma oneD {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (a : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(c * (a - n) ^ 2))) ∧
    ∑' n : ℤ, Real.exp (-(c * (a - n) ^ 2)) ≤ 1 + 2 / (1 - Real.exp (-c₀)) := by
  set q := Real.exp (-c₀) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  set α := a - ⌊a⌋ with hαdef
  have hα0 : 0 ≤ α := by have := Int.floor_le a; linarith
  have hα1 : α < 1 := by have := Int.lt_floor_add_one a; linarith
  set g : ℤ → ℝ := fun n => Real.exp (-(c * (α - n) ^ 2)) with hg
  have hcomp : (fun n : ℤ => Real.exp (-(c * (a - n) ^ 2))) ∘ (Equiv.addRight ⌊a⌋) = g := by
    funext n; simp only [Function.comp, Equiv.coe_addRight, hg, hαdef]; push_cast; ring_nf
  have hexp : ∀ k : ℕ, q ^ k = Real.exp (-(c₀ * k)) := by
    intro k; rw [hq, ← Real.exp_nat_mul]; ring_nf
  have hpos : ∀ m : ℕ, g m ≤ q ^ (m - 1) := by
    intro m
    rw [hexp, hg]
    apply Real.exp_le_exp.mpr
    rcases m with _ | k
    · simp; exact mul_nonneg (by linarith) (sq_nonneg _)
    · simp only [Nat.add_sub_cancel]
      have h1 : (k : ℝ) ≤ (k : ℝ) + 1 - α := by linarith
      have h2 := nat_le_sq k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      have h3 : (k : ℝ) ^ 2 ≤ (α - (k + 1)) ^ 2 := by nlinarith
      nlinarith
  have hneg : ∀ m : ℕ, g (-(m + 1)) ≤ q ^ m := by
    intro m
    rw [hexp, hg]
    apply Real.exp_le_exp.mpr
    have h2 := nat_le_sq m
    have hk : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    have h3 : (m : ℝ) ^ 2 ≤ (α - -(m + 1)) ^ 2 := by nlinarith
    nlinarith
  have hgeo : Summable (fun m : ℕ => q ^ m) := summable_geometric_of_lt_one hq0 hq1
  have hu : Summable (fun m : ℕ => q ^ (m - 1)) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa using hgeo
  have hutsum : ∑' m : ℕ, q ^ (m - 1) = 1 + (1 - q)⁻¹ := by
    rw [hu.tsum_eq_zero_add]; simp [tsum_geometric_of_lt_one hq0 hq1]
  have hg0 : ∀ n, 0 ≤ g n := fun n => (Real.exp_pos _).le
  have hs1 : Summable (fun m : ℕ => g m) := hu.of_nonneg_of_le (fun m => hg0 _) hpos
  have hs2 : Summable (fun m : ℕ => g (-(m + 1))) := hgeo.of_nonneg_of_le (fun m => hg0 _) hneg
  have hgs : Summable g := Summable.of_nat_of_neg_add_one hs1 hs2
  have hgt : ∑' n, g n ≤ 1 + 2 / (1 - q) := by
    rw [tsum_of_nat_of_neg_add_one hs1 hs2]
    have e1 := hs1.tsum_le_tsum hpos hu
    have e2 := hs2.tsum_le_tsum hneg hgeo
    rw [hutsum] at e1; rw [tsum_geometric_of_lt_one hq0 hq1] at e2
    have : 2 / (1 - q) = (1 - q)⁻¹ + (1 - q)⁻¹ := by ring
    linarith
  constructor
  · rw [← (Equiv.addRight ⌊a⌋).summable_iff, hcomp]; exact hgs
  · rw [← (Equiv.addRight ⌊a⌋).tsum_eq]
    have : (fun n : ℤ => Real.exp (-(c * (a - ↑((Equiv.addRight ⌊a⌋) n)) ^ 2))) = g := hcomp
    rw [this]; exact hgt

/-- Coordinates of a lattice point. -/
theorem lat_apply (k : Lattice) (i : Fin 3) : lat k i = (k i : ℝ) := by
  simp [lat]

/-- `lat` is additive. -/
theorem lat_add (k j : Lattice) : lat (k + j) = lat k + lat j := by
  ext i; simp [lat]

/-- The lattice Gaussian factorises over the three coordinates. -/
theorem exp_lattice_eq_prod (c : ℝ) (y : Vel) (k : Lattice) :
    Real.exp (-(c * ‖y - lat k‖ ^ 2)) = ∏ i, Real.exp (-(c * (y i - k i) ^ 2)) := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [lat]

/-- Finite sums of products over `ℤ³` are bounded by the cube of a uniform
bound on one-dimensional finite sums. -/
private lemma sum_prod_le (g : Fin 3 → ℤ → ℝ) (hg0 : ∀ i n, 0 ≤ g i n) (M : ℝ)
    (hM : ∀ i (t : Finset ℤ), ∑ n ∈ t, g i n ≤ M) (u : Finset Lattice) :
    ∑ k ∈ u, ∏ i, g i (k i) ≤ M ^ 3 := by
  classical
  set t : Fin 3 → Finset ℤ := fun i => u.image (fun k => k i)
  have hsub : u ⊆ Fintype.piFinset t := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ hk
  calc ∑ k ∈ u, ∏ i, g i (k i)
      ≤ ∑ k ∈ Fintype.piFinset t, ∏ i, g i (k i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => Finset.prod_nonneg fun i _ => hg0 i (k i))
    _ = ∏ i, ∑ n ∈ t i, g i n := (Finset.prod_univ_sum t g).symm
    _ ≤ ∏ _i : Fin 3, M :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => hg0 i n)
          (fun i _ => hM i (t i))
    _ = M ^ 3 := by simp

/-- Partial sums of the lattice Gaussian are bounded uniformly for `c ≥ c₀`. -/
private lemma partial_le {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (y : Vel)
    (u : Finset Lattice) :
    ∑ k ∈ u, Real.exp (-(c * ‖y - lat k‖ ^ 2)) ≤ (1 + 2 / (1 - Real.exp (-c₀))) ^ 3 := by
  simp_rw [exp_lattice_eq_prod]
  refine sum_prod_le (fun i n => Real.exp (-(c * (y i - n) ^ 2)))
    (fun _ _ => (Real.exp_pos _).le) _ (fun i t => ?_) u
  obtain ⟨hs, ht⟩ := oneD hc₀ hc (y i)
  exact (hs.sum_le_tsum t (fun _ _ => (Real.exp_pos _).le)).trans ht

/-- Summability of the lattice Gaussian for `c > 0`. -/
theorem theta_summable {c : ℝ} (hc : 0 < c) (y : Vel) :
    Summable (fun k : Lattice => Real.exp (-(c * ‖y - lat k‖ ^ 2))) :=
  summable_of_sum_le (fun _ => (Real.exp_pos _).le) (partial_le hc le_rfl y)

/-- The lattice Gaussian sum is `ℤ³`-periodic. -/
theorem theta_periodic (c : ℝ) (y : Vel) (k : Lattice) : theta c (y + lat k) = theta c y := by
  unfold theta
  rw [← (Equiv.addLeft k).tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [Equiv.coe_addLeft, lat_add]
  rw [show y + lat k - (lat k + lat j) = y - lat j by abel]

/-- Uniform upper bound: for `c ≥ c₀ > 0` the sum is at most `(1 + 2/(1 - e^{-c₀}))³`. -/
theorem theta_le {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (y : Vel) :
    theta c y ≤ (1 + 2 / (1 - Real.exp (-c₀))) ^ 3 :=
  Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) (partial_le hc₀ hc y)

/-- Lower bound from the nearest lattice point. -/
theorem exp_le_theta {c : ℝ} (hc : 0 < c) (y : Vel) :
    Real.exp (-(3 / 4 * c)) ≤ theta c y := by
  set k : Lattice := fun i => round (y i)
  have hk : ‖y - lat k‖ ^ 2 ≤ 3 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h : ∀ i, (y - lat k) i ^ 2 ≤ 1 / 4 := by
      intro i
      have h1 : |y i - round (y i)| ≤ 1 / 2 := abs_sub_round _
      have h2 : (y - lat k) i = y i - round (y i) := by simp [lat, k]
      rw [h2, ← sq_abs]
      have h3 : 0 ≤ |y i - round (y i)| := abs_nonneg _
      nlinarith
    calc ∑ i, (y - lat k) i ^ 2 ≤ ∑ _i : Fin 3, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => h i
      _ = 3 / 4 := by norm_num
  calc Real.exp (-(3 / 4 * c)) ≤ Real.exp (-(c * ‖y - lat k‖ ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ theta c y :=
        (theta_summable hc y).le_tsum k (fun _ _ => (Real.exp_pos _).le)

/-- Positivity of the lattice Gaussian sum. -/
theorem theta_pos {c : ℝ} (hc : 0 < c) (y : Vel) : 0 < theta c y :=
  (Real.exp_pos _).trans_le (exp_le_theta hc y)

/-- The lattice Gaussian sum is non-increasing in `c`. -/
theorem theta_anti {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h : c₁ ≤ c₂) (y : Vel) :
    theta c₂ y ≤ theta c₁ y := by
  refine (theta_summable (hc₁.trans_le h) y).tsum_le_tsum (fun k => ?_) (theta_summable hc₁ y)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (sq_nonneg _)))

/-- Joint continuity on `c > 0`. -/
theorem theta_continuousOn :
    ContinuousOn (fun p : ℝ × Vel => theta p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  set c₀ := p.1 / 2
  set C := 2 * p.1
  set r := ‖p.2‖ + 1
  have hc₀ : 0 < c₀ := by positivity
  set s : Set (ℝ × Vel) := Icc c₀ C ×ˢ Metric.closedBall 0 r
  have hs : s ∈ 𝓝 p := by
    refine prod_mem_nhds (Icc_mem_nhds (by simp only [c₀]; linarith)
      (by simp only [C]; linarith)) ?_
    refine mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) Metric.ball_subset_closedBall
    simp [r]
  have hcont : ContinuousOn (fun q : ℝ × Vel => theta q.1 q.2) s := by
    refine continuousOn_tsum (u := fun k : Lattice =>
        Real.exp (C * r ^ 2) * Real.exp (-(c₀ / 2 * ‖0 - lat k‖ ^ 2)))
      (fun k => (by fun_prop : Continuous fun q : ℝ × Vel =>
        Real.exp (-(q.1 * ‖q.2 - lat k‖ ^ 2))).continuousOn)
      ((theta_summable (by positivity) 0).mul_left _) ?_
    intro k q hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
    rw [Metric.mem_closedBall, dist_zero_right] at hq3
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hL : ‖lat k‖ ≤ ‖q.2 - lat k‖ + ‖q.2‖ := by
      have := norm_sub_le q.2 (q.2 - lat k)
      rw [sub_sub_cancel] at this; linarith
    have h0 : ‖(0 : Vel) - lat k‖ = ‖lat k‖ := by simp
    rw [h0]
    have hA := norm_nonneg (q.2 - lat k)
    have hY := norm_nonneg q.2
    have hL0 := norm_nonneg (lat k)
    have hL2 : ‖lat k‖ ^ 2 ≤ 2 * ‖q.2 - lat k‖ ^ 2 + 2 * ‖q.2‖ ^ 2 := by
      have := pow_le_pow_left₀ hL0 hL 2
      nlinarith [sq_nonneg (‖q.2 - lat k‖ - ‖q.2‖)]
    have hY2 : ‖q.2‖ ^ 2 ≤ r ^ 2 := by nlinarith
    have e1 : c₀ * ‖q.2 - lat k‖ ^ 2 ≤ q.1 * ‖q.2 - lat k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hq1 (sq_nonneg _)
    have e2 : c₀ * ‖q.2‖ ^ 2 ≤ C * r ^ 2 := by
      have : c₀ ≤ C := by linarith
      exact mul_le_mul this hY2 (sq_nonneg _) (by linarith)
    nlinarith
  exact (hcont.continuousAt hs).continuousWithinAt

/-- `datum` is a scaled lattice Gaussian sum. -/
theorem datum_eq_theta (d : ℝ) (x v : Vel) : datum d x v = d * B v * theta (A v) (x + v) := by
  unfold datum theta
  rw [tsum_mul_left]

/-- `H` is a scaled lattice Gaussian sum. -/
theorem H_eq_theta (t : ℝ) (x v : Vel) : H t x v = B v * theta (D v ^ 2 / 4) (x + τ t • v) := by
  unfold H theta
  congr 1
  refine tsum_congr fun k => ?_
  congr 2
  ring

/-- `D(V) ≥ 1`. -/
theorem one_le_D (v : Vel) : 1 ≤ D v := by
  have hb : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hl : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    linarith
  unfold D width
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hb (by simp [widthExponent, κ, Kernel.constant]; norm_num))
    (Real.one_le_rpow hl (by norm_num))

/-- `A(V) > 0`. -/
theorem A_pos (v : Vel) : 0 < A v := by
  unfold A; positivity

/-- `D(V)²/4 > 0`. -/
theorem D_sq_div_pos (v : Vel) : 0 < D v ^ 2 / 4 := by
  have := one_le_D v
  positivity

/-- `B(V) > 0`. -/
theorem B_pos (v : Vel) : 0 < B v := profile_pos κ v

/-- Continuity of `B`. -/
theorem B_continuous : Continuous B := (profile_contDiff κ).continuous

/-- Continuity of `D`. -/
theorem D_continuous : Continuous D := (width_contDiff κ).continuous

/-- The datum (1.2) is `ℤ³`-periodic in position. -/
theorem datum_periodic (d : ℝ) (x v : Vel) (k : Lattice) : datum d (x + lat k) v = datum d x v := by
  rw [datum_eq_theta, datum_eq_theta, add_right_comm, theta_periodic]

/-- The datum (1.2) is strictly positive for `ε > 0`. -/
theorem datum_pos {d : ℝ} (hd : 0 < d) (x v : Vel) : 0 < datum d x v := by
  rw [datum_eq_theta]
  exact mul_pos (mul_pos hd (B_pos v)) (theta_pos (A_pos v) _)

/-- Joint continuity of the datum (1.2). -/
theorem datum_continuous (d : ℝ) : Continuous (fun z : Vel × Vel => datum d z.1 z.2) := by
  have hA : Continuous A := continuous_const.add (D_continuous.pow 2)
  have h := theta_continuousOn.comp_continuous
    (f := fun z : Vel × Vel => (A z.2, z.1 + z.2))
    ((hA.comp continuous_snd).prodMk (continuous_fst.add continuous_snd))
    (fun z => ⟨A_pos z.2, trivial⟩)
  simp_rw [datum_eq_theta]
  exact (continuous_const.mul (B_continuous.comp continuous_snd)).mul h

/-- The datum is dominated by the weight `H` at time zero. -/
theorem datum_le_H {d : ℝ} (hd : 0 ≤ d) (x v : Vel) : datum d x v ≤ d * H 0 x v := by
  rw [datum_eq_theta, H_eq_theta, mul_assoc]
  have hτ : τ 0 • v = v := by simp [τ]
  rw [hτ]
  have hc : D v ^ 2 / 4 ≤ A v := by unfold A; nlinarith [sq_nonneg (D v)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (theta_anti (D_sq_div_pos v) hc _) (B_pos v).le) hd

/-- `H` and `W` are transported along free characteristics. -/
theorem H_transported (t s : ℝ) (x v : Vel) : H s (flight t s x v) v = H t x v := by
  rw [H_eq_theta, H_eq_theta]
  congr 2
  simp only [flight, τ]
  module

/-- Free transport of the datum is dominated by `H`. -/
theorem free_le_H {d : ℝ} (hd : 0 ≤ d) (t : ℝ) (x v : Vel) : free d t x v ≤ d * H t x v := by
  have h := H_transported t 0 x v
  simp only [flight, sub_zero] at h
  rw [← h]
  exact datum_le_H hd _ _

/-- `W` is transported along free characteristics. -/
theorem W_transported (t s : ℝ) (x v : Vel) : W s (flight t s x v) v = W t x v := by
  simp only [W, H_transported]

/-- `H` is `ℤ³`-periodic in position. -/
theorem H_periodic (t : ℝ) (x v : Vel) (k : Lattice) : H t (x + lat k) v = H t x v := by
  rw [H_eq_theta, H_eq_theta, add_right_comm, theta_periodic]

/-- Positivity of `H`. -/
theorem H_pos (t : ℝ) (x v : Vel) : 0 < H t x v := by
  rw [H_eq_theta]
  exact mul_pos (B_pos v) (theta_pos (D_sq_div_pos v) _)

/-- Positivity of `P`. -/
theorem P_pos (v : Vel) : 0 < P v :=
  Real.rpow_pos_of_pos (bracket_pos v) _

/-- Positivity of `W`. -/
theorem W_pos (t : ℝ) (x v : Vel) : 0 < W t x v :=
  add_pos (H_pos t x v) (P_pos v)

/-- `H ≤ C B(V)` uniformly. -/
theorem H_le : ∃ C : ℝ, 0 < C ∧ ∀ t x v, H t x v ≤ C * B v := by
  have hq : Real.exp (-(1 / 4 : ℝ)) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have hq' : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) := by linarith
  refine ⟨(1 + 2 / (1 - Real.exp (-(1 / 4 : ℝ)))) ^ 3, by positivity, fun t x v => ?_⟩
  rw [H_eq_theta, mul_comm _ (B v)]
  have h1 := one_le_D v
  have hc : (1 / 4 : ℝ) ≤ D v ^ 2 / 4 := by nlinarith
  exact mul_le_mul_of_nonneg_left (theta_le (by norm_num) hc _) (B_pos v).le

/-- Joint continuity of `H`. -/
theorem H_continuous : Continuous (fun z : ℝ × Vel × Vel => H z.1 z.2.1 z.2.2) := by
  have hc : Continuous fun z : ℝ × Vel × Vel => D z.2.2 ^ 2 / 4 :=
    ((D_continuous.comp (continuous_snd.comp continuous_snd)).pow 2).div_const 4
  have hy : Continuous fun z : ℝ × Vel × Vel => z.2.1 + τ z.1 • z.2.2 := by
    unfold τ; fun_prop
  have h := theta_continuousOn.comp_continuous (hc.prodMk hy)
    (fun z => ⟨D_sq_div_pos z.2.2, trivial⟩)
  simp_rw [H_eq_theta]
  exact (B_continuous.comp (continuous_snd.comp continuous_snd)).mul h

/-- Continuity of `P`. -/
theorem P_continuous : Continuous P :=
  bracket_contDiff.continuous.rpow_const (fun v => Or.inl (bracket_pos v).ne')

/-- Joint continuity of `W`. -/
theorem W_continuous : Continuous (fun z : ℝ × Vel × Vel => W z.1 z.2.1 z.2.2) :=
  H_continuous.add (P_continuous.comp (continuous_snd.comp continuous_snd))

/-- `W` is jointly Borel measurable. -/
theorem W_borel : BorelGas W := W_continuous.measurable

end BoltzmannBlowup.Torus
