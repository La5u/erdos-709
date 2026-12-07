module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.GCD.Basic

public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Finset
open scoped BigOperators

/-!
A conditional bound for Erdős problem #709 from the normalized GCD sum.
The proof uses the totient Gram representation, a residue second moment
on rich points, and Hall's theorem on the dyadic bands.
-/

@[expose] def GCDSumBound (n : ℕ) (G : ℝ) : Prop :=
  ∀ E : Finset ℕ, (∀ a ∈ E, 0 < a) → E.card ≤ n →
    (∑ a ∈ E, ∑ b ∈ E, (Nat.gcd a b : ℝ) / Real.sqrt ((a : ℝ) * b)) ≤
      (E.card : ℝ) * G

@[expose] def HasDistinctMultiples (A : Finset ℕ) (X L : ℕ) : Prop :=
  ∃ φ : ℕ → ℕ, Set.InjOn φ A ∧ ∀ a ∈ A, φ a ∈ Finset.Ico X (X + L) ∧ a ∣ φ a

@[expose] def HasDistinctIntegerMultiples (A : Finset ℕ) (X : ℤ) (L : ℕ) : Prop :=
  ∃ f : ℕ → ℤ, Set.InjOn f A ∧ ∀ a ∈ A, X ≤ f a ∧ f a < X + (L : ℤ) ∧ (a : ℤ) ∣ f a

namespace Erdos709

/-! ## The GCD quadratic form -/

@[expose] noncomputable def gcdWeight (e f : ℕ) : ℝ :=
  (Nat.gcd e f : ℝ) / Real.sqrt ((e : ℝ) * f)

/-- The GCD quadratic-form bound, with `Nat.clog 4 n` the base-four ceiling logarithm. -/
@[expose] noncomputable def gcdLambda (n : ℕ) (G : ℝ) : ℝ :=
  G * (1 + 2 * Real.sqrt (Nat.clog 4 n : ℝ))^2

theorem le_gcdLambda {n : ℕ} {G : ℝ} (hG : 0 ≤ G) : G ≤ gcdLambda n G := by
  have hs := Real.sqrt_nonneg (Nat.clog 4 n : ℝ)
  exact calc
    G = G * 1 := (mul_one G).symm
    _ ≤ gcdLambda n G := mul_le_mul_of_nonneg_left (by nlinarith) hG

-- The divisor coordinates realize the normalized GCD kernel as a Gram matrix.
private noncomputable def gcdGram (N e : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k => if (k : ℕ) ∣ e then Real.sqrt (Nat.totient k : ℝ) / Real.sqrt e else 0

open scoped RealInnerProductSpace in
private theorem gcdGram_inner {N e f : ℕ} (he : 0 < e) (heN : e < N) :
    ⟪gcdGram N e, gcdGram N f⟫ = gcdWeight e f := by
  have hs (k : Fin N) :
      (gcdGram N e) k * (gcdGram N f) k =
        (if (k : ℕ) ∣ Nat.gcd e f then (Nat.totient k : ℝ) else 0) /
          (Real.sqrt e * Real.sqrt f) := by
    by_cases hke : (k : ℕ) ∣ e <;> by_cases hkf : (k : ℕ) ∣ f <;>
      simp [gcdGram, Nat.dvd_gcd_iff, hke, hkf, div_mul_div_comm, ← sq,
        Real.sq_sqrt (Nat.cast_nonneg _)]
  have hdiv : (range N).filter (fun k => k ∣ Nat.gcd e f) = (Nat.gcd e f).divisors := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    have hg : Nat.gcd e f ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left f he)
    exact ⟨fun h => ⟨h.2, hg⟩,
      fun h => ⟨(Nat.le_of_dvd he (h.1.trans (Nat.gcd_dvd_left e f))).trans_lt heN, h.1⟩⟩
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [mul_comm ((gcdGram N f) _), hs]
  have hsum : (∑ k : Fin N, if (k : ℕ) ∣ Nat.gcd e f then
      (Nat.totient k : ℝ) else 0) = (Nat.gcd e f : ℝ) := by
    rw [Finset.sum_fin_eq_sum_range]
    calc
      _ = ∑ k ∈ range N, if k ∣ Nat.gcd e f then (Nat.totient k : ℝ) else 0 := by
        apply sum_congr rfl
        intro k hk
        simp only [dite_eq_left (mem_range.mp hk)]
      _ = _ := by
        rw [← Finset.sum_filter, hdiv, ← Nat.cast_sum, Nat.sum_totient]
  rw [← Finset.sum_div, hsum, gcdWeight, Real.sqrt_mul (Nat.cast_nonneg e)]

private theorem sum_dyadic {M : Type*} [AddCommMonoid M] (B : Finset ℕ)
    (v : ℕ → ℝ) (hv : ∀ b ∈ B, v b ≤ 1) (F : ℕ → M) (I : ℕ) :
    (∑ e ∈ B, F e) =
      (∑ i ∈ range I, ∑ e ∈ B.filter
        (fun e => (1 / 2 : ℝ) ^ (i + 1) < v e ∧ v e ≤ (1 / 2 : ℝ) ^ i), F e) +
      (∑ e ∈ B.filter (fun e => v e ≤ (1 / 2 : ℝ) ^ I), F e) := by
  induction I with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, pow_zero]
    rw [filter_eq_self.mpr hv]
  | succ I ih =>
    rw [ih, sum_range_succ, add_assoc]
    congr 1
    let C := B.filter fun e => v e ≤ (1 / 2 : ℝ) ^ I
    have hmono : (1 / 2 : ℝ) ^ (I + 1) ≤ (1 / 2 : ℝ) ^ I := by
      rw [pow_succ]
      nlinarith [show 0 ≤ (1 / 2 : ℝ)^I by positivity]
    have h₁ : C.filter (fun e => ¬ v e ≤ (1 / 2 : ℝ) ^ (I + 1)) =
        B.filter (fun e => (1 / 2 : ℝ) ^ (I + 1) < v e ∧ v e ≤ (1 / 2 : ℝ) ^ I) := by
      ext e
      simp only [C, mem_filter, not_le]
      tauto
    have h₂ : C.filter (fun e => v e ≤ (1 / 2 : ℝ) ^ (I + 1)) =
        B.filter (fun e => v e ≤ (1 / 2 : ℝ) ^ (I + 1)) := by
      ext e
      simp only [C, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hmono⟩, h.2⟩⟩
    rw [← h₁, ← h₂, add_comm, sum_filter_add_sum_filter_not]

private theorem gcd_spectral_unit {n : ℕ} {G : ℝ} {B : Finset ℕ}
    (hG : GCDSumBound n G) (hG₀ : 0 ≤ G) (hB : ∀ b ∈ B, 0 < b)
    (hBn : B.card ≤ n) (v : ℕ → ℝ) (hv : ∀ b ∈ B, 0 ≤ v b)
    (hunit : ∑ b ∈ B, (v b)^2 = 1) :
    (∑ e ∈ B, ∑ f ∈ B, gcdWeight e f * v e * v f) ≤ gcdLambda n G := by
  let I := Nat.clog 4 n
  let t (i : ℕ) := (1 / 2 : ℝ) ^ i
  let C (i : ℕ) := B.filter (fun e => t (i + 1) < v e ∧ v e ≤ t i)
  let T := B.filter (fun e => v e ≤ t I)
  let F (e : ℕ) := v e • gcdGram (B.sup id + 1) e
  have ht (i : ℕ) : 0 ≤ t i := by dsimp [t]; positivity
  have hC (i : ℕ) : C i ⊆ B := filter_subset ..
  have hT : T ⊆ B := filter_subset ..
  have hnorm (S : Finset ℕ) (hS : S ⊆ B) :
      ‖∑ e ∈ S, F e‖ ^ 2 = ∑ e ∈ S, ∑ f ∈ S, gcdWeight e f * v e * v f := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply sum_congr rfl
    intro e he
    rw [inner_sum]
    apply sum_congr rfl
    intro f hf
    simp only [F, real_inner_smul_left, real_inner_smul_right]
    have heN : e < B.sup id + 1 := Nat.lt_succ_of_le (le_sup (f := id) (hS he))
    rw [gcdGram_inner (hB _ (hS he)) heN]
    ring
  have hbounded (S : Finset ℕ) (hS : S ⊆ B) (a : ℝ) (ha : 0 ≤ a)
      (hsa : ∀ e ∈ S, v e ≤ a) : ‖∑ e ∈ S, F e‖ ^ 2 ≤ a^2 * ((S.card : ℝ) * G) := by
    rw [hnorm S hS]
    calc
      _ ≤ ∑ e ∈ S, ∑ f ∈ S, a^2 * gcdWeight e f := by
        apply sum_le_sum
        intro e he
        apply sum_le_sum
        intro f hf
        have hprod := mul_le_mul (hsa e he) (hsa f hf) (hv _ (hS hf)) ha
        have hw : 0 ≤ gcdWeight e f := by unfold gcdWeight; positivity
        rw [mul_assoc, mul_comm (a^2)]
        exact mul_le_mul_of_nonneg_left (by simpa [pow_two] using hprod) hw
      _ ≤ _ := by
        simp_rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hG S (fun e he => hB e (hS he))
          ((card_le_card hS).trans hBn)) (sq_nonneg a)
  -- Each dyadic band costs at most twice the Euclidean norm of its weights.
  have hlevel (i : ℕ) :
      ‖∑ e ∈ C i, F e‖ ≤ 2 * Real.sqrt G * Real.sqrt (∑ e ∈ C i, (v e)^2) := by
    have hu := hbounded (C i) (hC i) (t i) (ht i) (fun e he => (mem_filter.mp he).2.2)
    have hl : (C i).card * (t i / 2)^2 ≤ ∑ e ∈ C i, (v e)^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro e he
      have hh := (mem_filter.mp he).2.1
      change t (i+1) < v e at hh
      have ht' : t (i+1) = t i / 2 := by
        dsimp [t]
        rw [pow_succ]
        ring
      rw [ht'] at hh
      exact (sq_le_sq₀ (by positivity [ht i]) (hv _ (hC i he))).2 hh.le
    have hc : 0 ≤ ∑ e ∈ C i, (v e)^2 := sum_nonneg fun _ _ => sq_nonneg _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, mul_pow, Real.sq_sqrt hG₀, Real.sq_sqrt hc]
    calc
      _ ≤ (t i)^2 * ((C i).card * G) := hu
      _ = 4 * G * ((C i).card * (t i / 2)^2) := by ring
      _ ≤ _ := by norm_num; exact mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * G by positivity)
  have htail : ‖∑ e ∈ T, F e‖ ≤ Real.sqrt G := by
    have hu := hbounded T hT (t I) (ht I) (fun _ he => (mem_filter.mp he).2)
    have hcard : (T.card : ℝ) ≤ 4^I := by
      exact_mod_cast (card_le_card hT).trans (hBn.trans (Nat.le_pow_clog (by decide) n))
    have htI : (t I)^2 * (4 : ℝ)^I = 1 := by
      dsimp [t]
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
      norm_num
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hG₀]
    calc
      _ ≤ (t I)^2 * ((T.card : ℝ) * G) := hu
      _ ≤ (t I)^2 * (4^I * G) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hG₀) (sq_nonneg _)
      _ = G := by rw [← mul_assoc, htI, one_mul]
  have hv₁ (e : ℕ) (he : e ∈ B) : v e ≤ 1 := by
    have := single_le_sum (f := fun b => (v b)^2) (fun _ _ => sq_nonneg _) he
    rw [hunit] at this
    exact (sq_le_sq₀ (hv e he) (by norm_num : (0 : ℝ) ≤ 1)).1 (by simpa using this)
  have hmass : (∑ i ∈ range I, ∑ e ∈ C i, (v e)^2) ≤ 1 := by
    have hs := sum_dyadic B v hv₁ (fun e => (v e)^2) I
    change (∑ b ∈ B, (v b)^2) = _ + ∑ e ∈ T, (v e)^2 at hs
    rw [hunit] at hs
    linarith [show 0 ≤ ∑ e ∈ T, (v e)^2 from sum_nonneg fun _ _ => sq_nonneg _]
  have hlevels : (∑ i ∈ range I, Real.sqrt (∑ e ∈ C i, (v e)^2)) ≤ Real.sqrt I := by
    apply (sq_le_sq₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (Nat.cast_nonneg I)]
    have hcs := sum_mul_sq_le_sq_mul_sq (range I) (fun _ => (1 : ℝ))
      (fun i => Real.sqrt (∑ e ∈ C i, (v e)^2))
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
    simp_rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hcs
    exact hcs.trans (by simpa using mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg I))
  rw [← hnorm B Subset.rfl]
  have hsplit := sum_dyadic B v hv₁ F I
  change (∑ e ∈ B, F e) = (∑ i ∈ range I, ∑ e ∈ C i, F e) + ∑ e ∈ T, F e at hsplit
  have htri : ‖∑ e ∈ B, F e‖ ≤ Real.sqrt G * (1 + 2 * Real.sqrt I) := calc
    _ ≤ (∑ i ∈ range I, ‖∑ e ∈ C i, F e‖) + ‖∑ e ∈ T, F e‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ ≤ (∑ i ∈ range I, 2 * Real.sqrt G * Real.sqrt (∑ e ∈ C i, (v e)^2)) +
        Real.sqrt G := add_le_add (sum_le_sum fun i _ => hlevel i) htail
    _ ≤ _ := by
      rw [← mul_sum]
      convert add_le_add_right (mul_le_mul_of_nonneg_left hlevels
        (show 0 ≤ 2 * Real.sqrt G by positivity)) (Real.sqrt G) using 1 <;> ring
  calc
    _ ≤ (Real.sqrt G * (1 + 2 * Real.sqrt I))^2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
    _ = _ := by rw [mul_pow, Real.sq_sqrt hG₀]; rfl

theorem gcd_spectral_bound {n : ℕ} {G : ℝ} {B : Finset ℕ}
    (hG : GCDSumBound n G) (hG₁ : 1 ≤ G) (hB : ∀ b ∈ B, 0 < b)
    (hBn : B.card ≤ n) (v : ℕ → ℝ) (hv : ∀ b ∈ B, 0 ≤ v b) :
    (∑ e ∈ B, ∑ f ∈ B, gcdWeight e f * v e * v f) ≤
      gcdLambda n G * ∑ e ∈ B, (v e)^2 := by
  let S := ∑ e ∈ B, (v e)^2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  rcases hS.eq_or_lt with hzero | hpos
  · have hz (e : ℕ) (he : e ∈ B) : v e = 0 := by
      have hh : (v e)^2 ≤ S := single_le_sum (fun _ _ => sq_nonneg _) he
      rw [← hzero] at hh
      nlinarith
    change _ ≤ gcdLambda n G * S
    rw [← hzero, mul_zero]
    apply sum_nonpos
    intro e he
    simp [hz e he]
  · let c := Real.sqrt S
    have hc : 0 < c := Real.sqrt_pos.2 hpos
    have hcc : c^2 = S := Real.sq_sqrt hS
    let w (e : ℕ) := v e / c
    have hunit : ∑ e ∈ B, (w e)^2 = 1 := by
      simp_rw [w, div_pow]
      rw [← sum_div, hcc, div_self hpos.ne']
    have hbound := gcd_spectral_unit hG (by linarith) hB hBn w
      (fun e he => div_nonneg (hv e he) hc.le) hunit
    have heq : (∑ e ∈ B, ∑ f ∈ B, gcdWeight e f * v e * v f) =
        (∑ e ∈ B, ∑ f ∈ B, gcdWeight e f * w e * w f) * c^2 := by
      simp_rw [sum_mul]
      apply sum_congr rfl
      intro e he
      apply sum_congr rfl
      intro f hf
      dsimp [w]
      field_simp [hc.ne']
    change _ ≤ gcdLambda n G * S
    rw [heq, ← hcc]
    exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

/-! ## Finite rows and divisor counts -/

@[expose] def r (E : Finset ℕ) (t : ℕ) : ℕ := (E.filter (· ∣ t)).card

private def dist (u v : ℕ) : ℕ := Int.natAbs ((v : ℤ) - u)

private theorem dvd_dist {d u v : ℕ} : d ∣ dist u v ↔ (d : ℤ) ∣ (v : ℤ) - u := by
  rw [dist, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]

private theorem band_pos {R a : ℕ} (h : a ∈ Ioc (R / 2) R) : 0 < a :=
  Nat.zero_le _ |>.trans_lt (mem_Ioc.mp h).1

private theorem signed_count {X H u m : ℕ} (hu : u ∈ Ico X (X + H)) (hm : 0 < m) :
    (((((Ico X (X + H)).erase u).filter fun v => m ∣ dist u v).card : ℕ) : ℝ)
      ≤ (H : ℝ) / m := by
  let S := ((Ico X (X + H)).erase u).filter fun v => m ∣ dist u v
  let P := (Icc 1 ((u - X) / m)).disjSum (Icc 1 ((X + H - 1 - u) / m))
  let f (v : ℕ) : ℕ ⊕ ℕ :=
    if v < u then Sum.inl ((u - v) / m) else Sum.inr ((v - u) / m)
  have spec (v) (hv : v ∈ S) :
      v ≠ u ∧ X ≤ v ∧ v < X + H ∧ m ∣ dist u v := by
    simpa [S, mem_filter, mem_erase, mem_Ico, and_assoc] using hv
  obtain ⟨hXu, huH⟩ := mem_Ico.mp hu
  have maps : ∀ v ∈ S, f v ∈ P := by
    intro v hv
    obtain ⟨hne, hvX, hvH, hd⟩ := spec v hv
    by_cases h : v < u
    · rw [dist, Int.natAbs_natCast_sub_natCast_of_le h.le] at hd
      simp only [f, ite_eq_left h, P, mem_disjSum, mem_Icc]
      exact Or.inl ⟨_, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hm,
        Nat.div_le_div_right (by omega)⟩, rfl⟩
    · rw [dist, Int.natAbs_natCast_sub_natCast_of_ge (by omega)] at hd
      simp only [f, ite_eq_right h, P, mem_disjSum, mem_Icc]
      exact Or.inr ⟨_, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hm,
        Nat.div_le_div_right (by omega)⟩, rfl⟩
  have inj : Set.InjOn f S := by
    intro v hv w hw heq
    have hv' := spec v hv
    have hw' := spec w hw
    by_cases h₁ : v < u <;> by_cases h₂ : w < u <;> simp [f, h₁, h₂] at heq
    · have h₃ := Nat.div_mul_cancel
          (by simpa [dist, Int.natAbs_natCast_sub_natCast_of_le h₁.le] using hv'.2.2.2 :
            m ∣ u - v)
      have h₄ := Nat.div_mul_cancel
          (by simpa [dist, Int.natAbs_natCast_sub_natCast_of_le h₂.le] using hw'.2.2.2 :
            m ∣ u - w)
      rw [heq, h₄] at h₃
      omega
    · have h₃ := Nat.div_mul_cancel
          (by simpa [dist, Int.natAbs_natCast_sub_natCast_of_ge (by omega : u ≤ v)]
            using hv'.2.2.2 : m ∣ v - u)
      have h₄ := Nat.div_mul_cancel
          (by simpa [dist, Int.natAbs_natCast_sub_natCast_of_ge (by omega : u ≤ w)]
            using hw'.2.2.2 : m ∣ w - u)
      rw [heq, h₄] at h₃
      omega
  have hc := card_le_card_of_injOn f maps inj
  simp [P, Nat.card_Icc] at hc
  change (S.card : ℝ) ≤ (H : ℝ) / m
  apply (le_div_iff₀ (by exact_mod_cast hm)).2
  have hb₁ := Nat.div_mul_le_self (u - X) m
  have hb₂ := Nat.div_mul_le_self (X + H - 1 - u) m
  have hb : S.card * m ≤ H := by
    have hh := Nat.mul_le_mul_right m hc
    rw [add_mul] at hh
    omega
  exact_mod_cast hb

private theorem lcm_bound {R L a b : ℕ}
    (ha : a ∈ Ioc (R / 2) R) (hb : b ∈ Ioc (R / 2) R) :
    ((L * R : ℕ) : ℝ) / (Nat.lcm a b : ℝ) ≤
      2 * (L : ℝ) * ((Nat.gcd a b : ℝ) / Real.sqrt ((a : ℝ) * b)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast band_pos ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast band_pos hb
  have hm : (0 : ℝ) < Nat.lcm a b := by
    exact_mod_cast Nat.lcm_pos (band_pos ha) (band_pos hb)
  have hs := Real.sqrt_pos.2 (mul_pos ha' hb')
  have hs₂ := Real.sq_sqrt (mul_nonneg ha'.le hb'.le)
  have hg : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * b := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have har : (R : ℝ) ≤ 2 * a := by
    exact_mod_cast (show R ≤ 2 * a by have := (mem_Ioc.mp ha).1; omega)
  have hbr : (R : ℝ) ≤ 2 * b := by
    exact_mod_cast (show R ≤ 2 * b by have := (mem_Ioc.mp hb).1; omega)
  have hr : (R : ℝ) ≤ 2 * Real.sqrt ((a : ℝ) * b) := by
    have h := mul_le_mul har hbr (Nat.cast_nonneg _) (by positivity)
    nlinarith
  rw [Nat.cast_mul, div_le_iff₀ hm, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hs]
  rw [mul_assoc (2 * (L : ℝ)), hg]
  have h := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ (L : ℝ) * Real.sqrt ((a : ℝ) * b) by positivity)
  nlinarith

/-- The nonzero signed differences cost at most one interval length per lcm. -/
theorem signed_gcd_second_moment {n R L X u : ℕ} {G : ℝ} {E : Finset ℕ}
    (hG : GCDSumBound n G) (hE : E ⊆ Ioc (R / 2) R) (he : E.card ≤ n)
    (hu : u ∈ Ico X (X + L * R)) :
    ∑ v ∈ (Ico X (X + L * R)).erase u, (r E (Int.natAbs ((v : ℤ) - u)) : ℝ)^2
      ≤ 2 * (L : ℝ) * E.card * G := by
  classical
  let S := (Ico X (X + L * R)).erase u
  change ∑ v ∈ S, (r E (dist u v) : ℝ)^2 ≤ _
  have exp (v : ℕ) : (r E (dist u v) : ℝ)^2 =
      ∑ a ∈ E, ∑ b ∈ E, if Nat.lcm a b ∣ dist u v then (1 : ℝ) else 0 := by
    have h : (r E (dist u v) : ℝ) = ∑ a ∈ E, if a ∣ dist u v then 1 else 0 := by
      simp only [r, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [h, pow_two, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    simp only [Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  simp_rw [exp]
  rw [sum_comm]
  calc
    _ = ∑ a ∈ E, ∑ b ∈ E, ((S.filter fun v => Nat.lcm a b ∣ dist u v).card : ℝ) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ ≤ ∑ a ∈ E, ∑ b ∈ E,
        (2 * (L : ℝ)) * ((Nat.gcd a b : ℝ) / Real.sqrt ((a : ℝ) * b)) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact (signed_count hu (Nat.lcm_pos (band_pos (hE ha)) (band_pos (hE hb)))).trans
        (lcm_bound (hE ha) (hE hb))
    _ ≤ _ := by
      simp_rw [← mul_sum]
      rw [mul_assoc (2 * (L : ℝ))]
      exact mul_le_mul_of_nonneg_left (hG E (fun _ ha => band_pos (hE ha)) he)
        (by positivity)


theorem gcdSumBound_one_le {n : ℕ} {G : ℝ} (hG : GCDSumBound n G) (hn : 0 < n) :
    1 ≤ G := by
  simpa using hG {1} (by simp) (by simpa using (show 1 ≤ n from hn))

private theorem congruence_count (D U : Finset ℕ) (u : ℕ) :
    (∑ d ∈ D, ((U.filter fun v => v % d = u % d).card : ℝ)) =
      ∑ v ∈ U, (r D (dist u v) : ℝ) := by
  simp only [r, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro d _
  have h : v % d = u % d ↔ d ∣ dist u v :=
    calc
      _ ↔ Nat.ModEq d u v := eq_comm
      _ ↔ _ := Nat.modEq_iff_dvd.trans dvd_dist.symm
  simp only [h]

private def startIndex (X d : ℕ) : ℕ :=
  X / d + if X % d = 0 then 0 else 1

private def rowTerm (X d i : ℕ) : ℕ := d * (startIndex X d + i)

def firstMultiples (X L d : ℕ) : Finset ℕ :=
  (range L).image (rowTerm X d)

private theorem rowTerm_injective {X d : ℕ} (hd : 0 < d) :
    Function.Injective (rowTerm X d) := by
  intro i j h
  simp only [rowTerm] at h
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hd h)

theorem firstMultiples_card {X L d : ℕ} (hd : 0 < d) :
    (firstMultiples X L d).card = L := by
  rw [firstMultiples, card_image_of_injective _ (rowTerm_injective hd), card_range]

theorem firstMultiples_dvd {X L d u : ℕ} (hu : u ∈ firstMultiples X L d) : d ∣ u := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  exact dvd_mul_right _ _

theorem firstMultiples_subset_Ico {X L R d : ℕ} (hd : d ∈ Ioc (R / 2) R) :
    firstMultiples X L d ⊆ Ico X (X + L * R) := by
  have hdpos : 0 < d := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
  have hdR := (mem_Ioc.mp hd).2
  intro u hu
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  have hiL := mem_range.mp hi
  have hdiv := Nat.mod_add_div X d
  have hmod := Nat.mod_lt X hdpos
  have hstart : X ≤ d * startIndex X d ∧ d * startIndex X d < X + d := by
    by_cases h : X % d = 0 <;> simp [startIndex, h, Nat.mul_add] <;> omega
  have hi' := Nat.mul_le_mul_right d (show i + 1 ≤ L by omega)
  rw [Nat.add_mul, Nat.one_mul] at hi'
  have hLR := Nat.mul_le_mul_left L hdR
  rw [mem_Ico, rowTerm, Nat.mul_add, Nat.mul_comm d i]
  omega

def incidentRows (X L : ℕ) (D : Finset ℕ) (u : ℕ) : Finset ℕ :=
  D.filter fun d => u ∈ firstMultiples X L d

private theorem sum_filter_swap {α β : Type*} (A : Finset α) (B : Finset β)
    (p : α → β → Prop) [DecidableRel p] :
    (∑ a ∈ A, (((B.filter (p a)).card : ℕ) : ℝ)) =
      ∑ b ∈ B, (((A.filter fun a => p a b).card : ℕ) : ℝ) := by
  simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  exact sum_comm

/-- Number of ways to complete a path with first modulus `d` and endpoints `u,w`. -/

private theorem row_dvd_difference {X L e u w : ℕ}
    (hu : u ∈ firstMultiples X L e) (hw : w ∈ firstMultiples X L e) :
    e ∣ Int.natAbs ((w : ℤ) - u) := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  exact dvd_sub (by exact_mod_cast firstMultiples_dvd hw)
    (by exact_mod_cast firstMultiples_dvd hu)

private theorem degree_total {X L : ℕ} {D U : Finset ℕ}
    (hpos : ∀ e ∈ D, 0 < e) (hsub : ∀ e ∈ D, firstMultiples X L e ⊆ U) :
    (∑ u ∈ U, ((incidentRows X L D u).card : ℝ)) = (D.card : ℝ) * L := by
  unfold incidentRows
  rw [sum_filter_swap]
  calc
    _ = ∑ e ∈ D, (L : ℝ) := by
      apply sum_congr rfl
      intro e he
      rw [show (U.filter fun u => u ∈ firstMultiples X L e) = firstMultiples X L e by
        ext u
        exact mem_filter.trans ⟨And.right, fun hu => ⟨hsub e he hu, hu⟩⟩,
        firstMultiples_card (hpos e he)]
    _ = _ := by simp

private def signedSteps (H : ℕ) : Finset ℤ := (Ioo (-(H : ℤ)) H).erase 0

private theorem signedSteps_second_moment {n R L : ℕ} {E : Finset ℕ} {G : ℝ}
    (hG : GCDSumBound n G) (hE : E ⊆ Ioc (R / 2) R) (hn : E.card ≤ n)
    (hH : 0 < L * R) :
    ∑ t ∈ signedSteps (L * R), (r E t.natAbs : ℝ)^2 ≤ 4 * (L : ℝ) * E.card * G := by
  let H := L * R
  let f (t : ℤ) := (t + H).toNat
  have hf (t) (ht : t ∈ signedSteps H) : (f t : ℤ) = t + H := by
    have hlo := (mem_Ioo.mp (mem_erase.mp ht).2).1
    exact Int.toNat_of_nonneg (by omega)
  have hmaps : ∀ t ∈ signedSteps H, f t ∈ (Ico 0 (0 + (2 * L) * R)).erase H := by
    intro t ht
    obtain ⟨hne, ht'⟩ := mem_erase.mp ht
    have hhi := (mem_Ioo.mp ht').2
    have heq := hf t ht
    rw [mul_assoc, ← show H = L * R from rfl]
    exact mem_erase.mpr ⟨by omega, mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩⟩
  have hinj : Set.InjOn f (signedSteps H) := by
    intro t ht u hu h
    have h₁ := hf t ht
    have h₂ := hf u hu
    omega
  have heq (t) (ht : t ∈ signedSteps H) : (f t : ℤ) - H = t := by rw [hf t ht]; ring
  have hcenter : H ∈ Ico 0 (0 + (2 * L) * R) := by
    rw [mul_assoc, ← show H = L * R from rfl]
    exact mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
  calc
    _ = ∑ t ∈ signedSteps H, (r E (Int.natAbs ((f t : ℤ) - H)) : ℝ)^2 := by
      exact sum_congr rfl (fun t ht => by rw [heq t ht])
    _ = ∑ v ∈ (signedSteps H).image f, (r E (Int.natAbs ((v : ℤ) - H)) : ℝ)^2 :=
      (sum_image (f := fun v : ℕ => (r E (Int.natAbs ((v : ℤ) - H)) : ℝ)^2) hinj).symm
    _ ≤ ∑ v ∈ (Ico 0 (0 + (2 * L) * R)).erase H, (r E (Int.natAbs ((v : ℤ) - H)) : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      have h := signed_gcd_second_moment hG hE hn hcenter
      push_cast at h
      linarith

private theorem intersection_card_bound {X L R d e : ℕ}
    (hd : d ∈ Ioc (R / 2) R) (he : e ∈ Ioc (R / 2) R) :
    ((firstMultiples X L d ∩ firstMultiples X L e).card : ℝ) ≤
      1 + ((L * R : ℕ) : ℝ) / Nat.lcm d e := by
  let S := firstMultiples X L d ∩ firstMultiples X L e
  have hm := Nat.lcm_pos (band_pos hd) (band_pos he)
  by_cases h : S.Nonempty
  · obtain ⟨u, hu⟩ := h
    have hu' := mem_inter.mp hu
    have hsub : S.erase u ⊆ ((Ico X (X + L * R)).erase u).filter
        fun v => Nat.lcm d e ∣ dist u v := by
      intro v hv
      obtain ⟨hne, hv⟩ := mem_erase.mp hv
      obtain ⟨hv₁, hv₂⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, firstMultiples_subset_Ico hd hv₁⟩,
        Nat.lcm_dvd (row_dvd_difference hu'.1 hv₁) (row_dvd_difference hu'.2 hv₂)⟩
    have hb := (Nat.cast_le.mpr (card_le_card hsub)).trans
      (signed_count (firstMultiples_subset_Ico hd hu'.1) hm)
    rw [← card_erase_add_one hu, Nat.cast_add, Nat.cast_one]
    linarith
  · change (S.card : ℝ) ≤ _
    rw [show S = ∅ from not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    positivity

private theorem signedSteps_dvd_card_le {H m : ℕ} (hm : 0 < m) :
    (((signedSteps H).filter fun t => (m : ℤ) ∣ t).card : ℝ) ≤ (2 * (H : ℝ)) / m := by
  by_cases hH : H = 0
  · simp [hH, signedSteps]
  let S := (signedSteps H).filter fun t => (m : ℤ) ∣ t
  let f (t : ℤ) := (t + H).toNat
  have hf (t) (ht : t ∈ S) : (f t : ℤ) = t + H := by
    have hlo := (mem_Ioo.mp (mem_erase.mp (mem_filter.mp ht).1).2).1
    exact Int.toNat_of_nonneg (by omega)
  have hc : H ∈ Ico 0 (0 + 2 * H) := mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
  have hs : S.card ≤ ((((Ico 0 (0 + 2 * H)).erase H).filter fun u => m ∣ dist H u)).card := by
    refine card_le_card_of_injOn f (fun t ht => ?_) (fun t ht u hu heq => ?_)
    · obtain ⟨ht', hd⟩ := mem_filter.mp ht
      obtain ⟨hne, hb⟩ := mem_erase.mp ht'
      obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hb
      have heq := hf t ht
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩⟩, ?_⟩
      rw [dvd_dist, heq, add_sub_cancel_right]
      exact hd
    · have h₁ := hf t ht
      have h₂ := hf u hu
      omega
  have h := (Nat.cast_le.mpr hs).trans (signed_count hc hm)
  simpa using h

private theorem signedSteps_common_multiples {R L e f : ℕ}
    (he : e ∈ Ioc (R / 2) R) (hf : f ∈ Ioc (R / 2) R) :
    (((signedSteps (L * R)).filter fun t => (e : ℤ) ∣ t ∧ (f : ℤ) ∣ t).card : ℝ) ≤
      4 * (L : ℝ) * gcdWeight e f := by
  have h (t : ℤ) : (e : ℤ) ∣ t ∧ (f : ℤ) ∣ t ↔ (Nat.lcm e f : ℤ) ∣ t := by
    rw [← Int.dvd_natAbs (b := t), ← Int.dvd_natAbs (b := t), ← Int.dvd_natAbs (b := t)]
    simp only [Int.natCast_dvd_natCast, Nat.lcm_dvd_iff]
  simp_rw [h]
  refine (signedSteps_dvd_card_le (Nat.lcm_pos (band_pos he) (band_pos hf))).trans ?_
  have hb := lcm_bound (L := L) he hf
  unfold gcdWeight
  push_cast at hb ⊢
  calc
    _ = 2 * ((L : ℝ) * R / Nat.lcm e f) := by ring
    _ ≤ _ := by linarith only [hb]

private theorem signedSteps_divisor_bound {R L : ℕ} {D : Finset ℕ}
    (hD : D ⊆ Ioc (R / 2) R) {t : ℤ} (ht : t ∈ signedSteps (L * R)) :
    r D t.natAbs ≤ L := by
  obtain ⟨hne, hb⟩ := mem_erase.mp ht
  obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hb
  let a := t.natAbs
  have ha : 0 < a := Int.natAbs_pos.mpr hne
  have haH : a < L * R := by omega
  have hR : 0 < R := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at haH
  let m := (a - 1) / R + 1
  have ham : a ≤ m * R := by
    have hmR := (Nat.div_lt_iff_lt_mul hR).mp (show (a - 1) / R < m by omega)
    omega
  have hc : (Ico m (m + L)).card = L := by simp
  rw [← hc]
  apply card_le_card_of_injOn (fun e => a / e)
  · intro e he
    obtain ⟨heD, hed⟩ := mem_filter.mp he
    have hband := mem_Ioc.mp (hD heD)
    have hmul := Nat.div_mul_cancel hed
    change a / e * e = a at hmul
    change a / e ∈ Ico m (m + L)
    have hlo := Nat.mul_le_mul_left (a / e) hband.2
    rw [hmul] at hlo
    have hR' : R < 2 * e := by omega
    have hq : 0 < a / e := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, zero_mul] at hmul
      exact ha.ne' hmul.symm
    have hhi := Nat.mul_lt_mul_of_pos_left hR' hq
    rw [← mul_assoc, mul_comm (a / e) 2, mul_assoc, hmul] at hhi
    refine mem_Ico.mpr ⟨?_, ?_⟩
    · exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hR).2 (by omega))
    · apply (Nat.mul_lt_mul_right hR).mp
      rw [add_mul]
      omega
  · intro e he f hf hef
    have heq := Nat.div_mul_cancel (mem_filter.mp he).2
    have hfq := Nat.div_mul_cancel (mem_filter.mp hf).2
    change a / e * e = a at heq
    change a / f * f = a at hfq
    change a / e = a / f at hef
    rw [← hef] at hfq
    have hq : 0 < a / e := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, zero_mul] at heq
      exact ha.ne' heq.symm
    exact Nat.eq_of_mul_eq_mul_left hq (heq.trans hfq.symm)

/-! ## The residue second moment -/

private theorem energy_closure {s M L G Λ E F T B Q O : ℝ}
    (hs : 0 ≤ s) (hM : 0 ≤ M) (hMs : M ≤ s) (hL : 0 < L)
    (hG : 1 ≤ G) (hΛ : G ≤ Λ) (hF : 0 ≤ F) (hE : E = s * M + F)
    (hT : L / 256 * F ≤ T) (hcs : T^2 ≤ s * M * B)
    (hdiag : B ≤ L * T + O) (_hO : 0 ≤ O) (_hQ : 0 ≤ Q)
    (hOsq : O^2 ≤ (4 * L * s * G)^2 * Q)
    (hQb : Q ≤ 4 * L^2 * Λ * E) :
    E ≤ 2^14 * s^2 * Λ := by
  have hΛ₁ : 1 ≤ Λ := hG.trans hΛ
  have hb : s * M ≤ s^2 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hMs)]
  have hsM : 0 ≤ s * M := mul_nonneg hs hM
  have hK : 0 ≤ s^2 * Λ := by positivity
  have hK' : s * M ≤ s^2 * Λ := by
    exact hb.trans (le_mul_of_one_le_right (sq_nonneg _) hΛ₁)
  by_cases hsmall : F ≤ 512 * (s * M)
  · nlinarith [hE, hK']
  have hlarge : 512 * (s * M) ≤ F := le_of_lt (lt_of_not_ge hsmall)
  have heF : E ≤ 2 * F := by linarith
  have hT₀ : 0 ≤ T := (by positivity : 0 ≤ L / 256 * F).trans hT
  have hT₁ : 2 * L * (s * M) ≤ T := by
    calc
      _ = L / 256 * (512 * (s * M)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlarge (by positivity)).trans hT
  have hdiag' : T^2 ≤ 2 * (s * M) * O := by
    have h₁ := hcs.trans (mul_le_mul_of_nonneg_left hdiag hsM)
    have h₂ := mul_le_mul_of_nonneg_right hT₁ hT₀
    nlinarith
  have h₂ : (L / 256 * F)^2 ≤ 2 * (s * M) * O :=
    (pow_le_pow_left₀ (by positivity) hT 2).trans hdiag'
  have h₃ : ((L / 256 * F)^2)^2 ≤ (2 * (s * M))^2 * O^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  have h₄ : Q ≤ 8 * L^2 * Λ * F := by
    calc
      _ ≤ 4 * L^2 * Λ * E := hQb
      _ ≤ 4 * L^2 * Λ * (2 * F) :=
        mul_le_mul_of_nonneg_left heF (by positivity)
      _ = _ := by ring
  have h₅ : O^2 ≤ 128 * L^4 * s^2 * G^2 * Λ * F := by
    calc
      _ ≤ (4 * L * s * G)^2 * Q := hOsq
      _ ≤ (4 * L * s * G)^2 * (8 * L^2 * Λ * F) :=
        mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)
      _ = _ := by ring
  have h₆ : L^4 * F^4 ≤ L^4 * (2^41 * (s^2 * Λ)^3 * F) := by
    have hM₂ := pow_le_pow_left₀ hsM hb 2
    have hG₂ := pow_le_pow_left₀ (by linarith : 0 ≤ G) hΛ 2
    have hMG := mul_le_mul hM₂ hG₂ (sq_nonneg _) (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_right hMG
      (show 0 ≤ 2^41 * L^4 * s^2 * Λ * F by positivity)
    have hh' := mul_le_mul_of_nonneg_left h₅ (sq_nonneg (2 * (s * M)))
    nlinarith only [h₃, hh', hh]
  have h₇ := le_of_mul_le_mul_left h₆ (show 0 < L^4 by positivity)
  have hFp : 0 < F := lt_of_le_of_lt (by positivity : 0 ≤ 512 * (s * M)) (lt_of_not_ge hsmall)
  have h₈ : F^3 ≤ 2^41 * (s^2 * Λ)^3 := by
    apply le_of_mul_le_mul_right _ hFp
    convert h₇ using 1
    ring
  have h₉ : F ≤ 13004 * (s^2 * Λ) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity : 0 ≤ 13004 * (s^2 * Λ)) (by decide : 3 ≠ 0)
    have hk := pow_nonneg hK 3
    nlinarith only [h₈, hh, hk]
  norm_num
  linarith

private theorem energy_shift_sum (P : Finset ℕ) (S : Finset ℤ) (y : ℕ)
    (hP : ∀ x ∈ P, ((x : ℤ) - y) ∈ S)
    (f : ℤ → ℝ) :
    (∑ t ∈ S, if ∃ x ∈ P, (x : ℤ) - y = t then f t else 0) =
      ∑ x ∈ P, f ((x : ℤ) - y) := by
  classical
  let s := P.image (fun x : ℕ => (x : ℤ) - y)
  have hi : Set.InjOn (fun x : ℕ => (x : ℤ) - y) P := by
    intro x hx z hz h
    change (x : ℤ) - y = (z : ℤ) - y at h
    omega
  calc
    _ = ∑ t ∈ s, if ∃ x ∈ P, (x : ℤ) - y = t then f t else 0 :=
      (sum_subset (image_subset_iff.mpr hP) (by
        intro t ht hn
        rw [ite_eq_right]
        simpa [s, mem_image] using hn)).symm
    _ = ∑ t ∈ s, f t := sum_congr rfl fun t ht => ite_eq_left (mem_image.mp ht)
    _ = _ := sum_image hi

private theorem energy_nonzero_shift {X H u v : ℕ}
    (hu : u ∈ Ico X (X + H)) (hv : v ∈ Ico X (X + H)) (hne : v ≠ u) :
    (v : ℤ) - u ∈ signedSteps H := by
  have := mem_Ico.mp hu
  have := mem_Ico.mp hv
  simp only [signedSteps, mem_erase, mem_Ioo]
  omega

private noncomputable def energyHit (P : Finset ℕ) (y : ℕ) (t : ℤ) : ℝ := by
  classical
  exact if ∃ x ∈ P, (x : ℤ) - y = t then 1 else 0

private theorem energyHit_nonneg (P : Finset ℕ) (y : ℕ) (t : ℤ) :
    0 ≤ energyHit P y t := by
  classical
  simp only [energyHit]
  split <;> norm_num

private theorem energyHit_sq (P : Finset ℕ) (y : ℕ) (t : ℤ) :
    energyHit P y t ^ 2 = energyHit P y t := by
  classical
  simp only [energyHit]
  split <;> norm_num

private theorem energyHit_step_bound {R L X e f y z : ℕ} {P P' : Finset ℕ} {t : ℤ}
    (he : e ∈ Ioc (R / 2) R) (hf : f ∈ Ioc (R / 2) R)
    (hP : P ⊆ firstMultiples X L e) (hP' : P' ⊆ firstMultiples X L f) :
    (∑ u ∈ (signedSteps (L * R)).erase t, energyHit P y u * energyHit P' z u) *
        (energyHit P y t * energyHit P' z t) ≤
      (4 * (L : ℝ) * gcdWeight e f) * (energyHit P y t * energyHit P' z t) := by
  classical
  by_cases hy : ∃ x ∈ P, (x : ℤ) - y = t
  swap
  · simp [energyHit, hy]
  by_cases hz : ∃ x ∈ P', (x : ℤ) - z = t
  swap
  · simp [energyHit, hz]
  obtain ⟨x, hx, hxt⟩ := hy
  obtain ⟨w, hw, hwt⟩ := hz
  let T := ((signedSteps (L * R)).erase t).filter fun u =>
    (∃ x ∈ P, (x : ℤ) - y = u) ∧ (∃ x ∈ P', (x : ℤ) - z = u)
  let B := (signedSteps (L * R)).filter fun v => (e : ℤ) ∣ v ∧ (f : ℤ) ∣ v
  have hc : T.card ≤ B.card := by
    refine card_le_card_of_injOn (fun u : ℤ => u - t) ?_ ?_
    · intro u hu
      obtain ⟨hu₀, ⟨x', hx', hxu⟩, w', hw', hwu⟩ := mem_filter.mp hu
      have hdu : u - t = (x' : ℤ) - x := by omega
      have hdv : u - t = (w' : ℤ) - w := by omega
      refine mem_filter.mpr ⟨?_, ?_, ?_⟩
      · change u - t ∈ signedSteps (L * R)
        rw [hdu]
        exact energy_nonzero_shift (firstMultiples_subset_Ico he (hP hx))
          (firstMultiples_subset_Ico he (hP hx')) (by
            have := (mem_erase.mp hu₀).1
            omega)
      · change (e : ℤ) ∣ u - t
        rw [hdu]
        exact dvd_sub (Int.natCast_dvd_natCast.mpr (firstMultiples_dvd (hP hx')))
          (Int.natCast_dvd_natCast.mpr (firstMultiples_dvd (hP hx)))
      · change (f : ℤ) ∣ u - t
        rw [hdv]
        exact dvd_sub (Int.natCast_dvd_natCast.mpr (firstMultiples_dvd (hP' hw')))
          (Int.natCast_dvd_natCast.mpr (firstMultiples_dvd (hP' hw)))
    · intro u _ v _ h
      change u - t = v - t at h
      omega
  have hs : (∑ u ∈ (signedSteps (L * R)).erase t, energyHit P y u * energyHit P' z u) =
      (T.card : ℝ) := by
    simp only [T, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply sum_congr rfl
    intro u hu
    simp only [energyHit]
    by_cases h₁ : ∃ x ∈ P, (x : ℤ) - y = u <;>
      by_cases h₂ : ∃ x ∈ P', (x : ℤ) - z = u <;> simp [h₁, h₂]
  rw [hs]
  simp only [energyHit, ite_eq_left (show ∃ x ∈ P, (x : ℤ) - y = t from ⟨x,hx,hxt⟩),
    ite_eq_left (show ∃ w ∈ P', (w : ℤ) - z = t from ⟨w,hw,hwt⟩), mul_one]
  exact (show (T.card : ℝ) ≤ B.card by exact_mod_cast hc).trans
    (signedSteps_common_multiples he hf)

private theorem energyHit_row_bound {X L e : ℕ} (he : 0 < e)
    (P : Finset ℕ) (hP : P ⊆ firstMultiples X L e) (S : Finset ℤ) (y z : ℕ) :
    (∑ t ∈ S, energyHit P y t * energyHit P z t) ≤
      if z % e = y % e then (L : ℝ) else 0 := by
  classical
  let T := S.filter fun t =>
    (∃ x ∈ P, (x : ℤ) - y = t) ∧ (∃ x ∈ P, (x : ℤ) - z = t)
  have hs : (∑ t ∈ S, energyHit P y t * energyHit P z t) = (T.card : ℝ) := by
    simp only [T, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply sum_congr rfl
    intro t ht
    simp only [energyHit]
    by_cases h₁ : ∃ x ∈ P, (x : ℤ) - y = t <;>
      by_cases h₂ : ∃ x ∈ P, (x : ℤ) - z = t <;> simp [h₁, h₂]
  rw [hs]
  split_ifs with h
  · have hsub : T ⊆ P.image (fun x : ℕ => (x : ℤ) - y) := by
      intro t ht
      exact mem_image.mpr (mem_filter.mp ht).2.1
    have hc := (card_le_card hsub).trans card_image_le
    exact_mod_cast hc.trans ((card_le_card hP).trans_eq (firstMultiples_card he))
  · have hT : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨_, ⟨x,hx,hxt⟩, w,hw,hwt⟩ := mem_filter.mp ht
      have hd : (e : ℤ) ∣ (w : ℤ) - x :=
        dvd_sub (Int.natCast_dvd_natCast.mpr (firstMultiples_dvd (hP hw)))
          (Int.natCast_dvd_natCast.mpr (firstMultiples_dvd (hP hx)))
      have heq : (z : ℤ) - y = (w : ℤ) - x := by omega
      exact h (Nat.modEq_iff_dvd.mpr (heq ▸ hd)).symm
    simp [hT]

private theorem energy_square_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ S, f x)^2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f

private theorem energy_offdiag_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    (∑ t ∈ S, f t)^2 =
      (∑ t ∈ S, f t ^ 2) + ∑ t ∈ S, ∑ u ∈ S.erase t, f t * f u := by
  rw [pow_two, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum, ← sum_erase_add _ _ ht, pow_two, add_comm]

private theorem energy_q_bound {n R L X : ℕ} {G : ℝ} {D V : Finset ℕ}
    (hG : GCDSumBound n G) (hG₁ : 1 ≤ G)
    (hD : D ⊆ Ioc (R / 2) R) (hn : D.card ≤ n)
    (P : ℕ → Finset ℕ) (hP : ∀ e ∈ D, P e ⊆ firstMultiples X L e) :
    let S := signedSteps (L * R)
    let A := fun e y t => energyHit (P e) y t
    let μ := fun t u => ∑ e ∈ D, ∑ y ∈ V, A e y t * A e y u
    (∑ t ∈ S, ∑ u ∈ S.erase t, (μ t u)^2) ≤
      4 * (L : ℝ)^2 * gcdLambda n G *
        (∑ e ∈ D, ∑ y ∈ V, ((V.filter fun z => z % e = y % e).card : ℝ)) := by
  classical
  dsimp only
  let S := signedSteps (L * R)
  let A := fun e y t => energyHit (P e) y t
  let μ := fun t u => ∑ e ∈ D, ∑ y ∈ V, A e y t * A e y u
  let g := fun e t => ∑ y ∈ V, A e y t
  let q := fun e => ∑ t ∈ S, (g e t)^2
  let W := fun (e f : ℕ) => 4 * (L : ℝ) * gcdWeight e f
  let E := ∑ e ∈ D, ∑ y ∈ V, ((V.filter fun z => z % e = y % e).card : ℝ)
  change (∑ t ∈ S, ∑ u ∈ S.erase t, (μ t u)^2) ≤ _
  have hq (e : ℕ) (he : e ∈ D) :
      q e ≤ (L : ℝ) * ∑ y ∈ V, ((V.filter fun z => z % e = y % e).card : ℝ) := by
    calc
      q e = ∑ y ∈ V, ∑ z ∈ V, ∑ t ∈ S, A e y t * A e z t := by
        simp only [q, g, pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro y hy
        rw [sum_comm]
        exact sum_congr rfl fun z hz => sum_congr rfl fun t ht => mul_comm _ _
      _ ≤ ∑ y ∈ V, ∑ z ∈ V, if z % e = y % e then (L : ℝ) else 0 := by
        exact sum_le_sum fun y hy => sum_le_sum fun z hz =>
          energyHit_row_bound (band_pos (hD he)) (P e) (hP e he) S y z
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y hy
        simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
        apply sum_congr rfl
        intro z hz
        split <;> simp_all
  have hq_nonneg (e : ℕ) : 0 ≤ q e := sum_nonneg fun _ _ => sq_nonneg _
  have hg (e f : ℕ) :
      (∑ t ∈ S, g e t * g f t) ≤ Real.sqrt (q e) * Real.sqrt (q f) := by
    have hh := sum_mul_sq_le_sq_mul_sq S (g e) (g f)
    have hsq : (Real.sqrt (q e) * Real.sqrt (q f))^2 = q e * q f := by
      rw [mul_pow, Real.sq_sqrt (hq_nonneg e), Real.sq_sqrt (hq_nonneg f)]
    nlinarith [show 0 ≤ Real.sqrt (q e) * Real.sqrt (q f) by positivity]
  have hstep (e f y z : ℕ) (he : e ∈ D) (hf : f ∈ D) (t : ℤ) :
      (∑ u ∈ S.erase t, A e y u * A f z u) * (A e y t * A f z t) ≤
        W e f * (A e y t * A f z t) :=
    energyHit_step_bound (hD he) (hD hf) (hP e he) (hP f hf)
  calc
    (∑ t ∈ S, ∑ u ∈ S.erase t, (μ t u)^2) =
        ∑ t ∈ S, ∑ e ∈ D, ∑ y ∈ V, ∑ f ∈ D, ∑ z ∈ V,
          (∑ u ∈ S.erase t, A e y u * A f z u) * (A e y t * A f z t) := by
      apply sum_congr rfl
      intro t ht
      simp only [μ, pow_two, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [sum_comm]
      apply sum_congr rfl
      intro y hy
      rw [sum_comm]
      apply sum_congr rfl
      intro f hf
      rw [sum_comm]
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro u hu
      ring
    _ ≤ ∑ t ∈ S, ∑ e ∈ D, ∑ y ∈ V, ∑ f ∈ D, ∑ z ∈ V,
          W e f * (A e y t * A f z t) := by
      exact sum_le_sum fun t ht => sum_le_sum fun e he => sum_le_sum fun y hy =>
        sum_le_sum fun f hf => sum_le_sum fun z hz => hstep e f y z he hf t
    _ = ∑ e ∈ D, ∑ f ∈ D, W e f * ∑ t ∈ S, g e t * g f t := by
      simp only [g, mul_sum, sum_mul]
      rw [sum_comm (s := S) (t := D)]
      apply sum_congr rfl
      intro e he
      conv_lhs =>
        arg 2
        intro t
        rw [sum_comm (s := V) (t := D)]
      rw [sum_comm (s := S) (t := D)]
      apply sum_congr rfl
      intro f hf
      apply sum_congr rfl
      intro t ht
      rw [sum_comm]
    _ ≤ ∑ e ∈ D, ∑ f ∈ D, W e f * (Real.sqrt (q e) * Real.sqrt (q f)) := by
      exact sum_le_sum fun e he => sum_le_sum fun f hf =>
        mul_le_mul_of_nonneg_left (hg e f) (by dsimp [W, gcdWeight]; positivity)
    _ = 4 * (L : ℝ) *
        (∑ e ∈ D, ∑ f ∈ D, gcdWeight e f * Real.sqrt (q e) * Real.sqrt (q f)) := by
      simp only [mul_sum]
      exact sum_congr rfl fun e he => sum_congr rfl fun f hf => by dsimp [W]; ring
    _ ≤ (4 * (L : ℝ)) * (gcdLambda n G * ∑ e ∈ D, q e) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.sq_sqrt (hq_nonneg _)] using
        gcd_spectral_bound hG hG₁ (fun e he => band_pos (hD he)) hn
          (fun e => Real.sqrt (q e)) (fun e he => Real.sqrt_nonneg _)
    _ ≤ 4 * (L : ℝ)^2 * gcdLambda n G * E := by
      have h := sum_le_sum hq
      simp only [← mul_sum] at h
      have hLam := (show 0 ≤ G by linarith).trans (le_gcdLambda (n := n) (by linarith : 0 ≤ G))
      calc
        _ ≤ (4 * (L : ℝ)) * (gcdLambda n G * ((L : ℝ) * E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hLam) (by positivity)
        _ = _ := by ring


set_option maxHeartbeats 600000 in
/-- The nonzero shift correlations close against the residue energy of the rich points. -/
theorem rich_residue_energy_bound {n R L X : ℕ} {G : ℝ} {D V : Finset ℕ}
    (hG : GCDSumBound n G) (hG₁ : 1 ≤ G) (hD : D ⊆ Ioc (R / 2) R)
    (hn : D.card ≤ n) (hV : V ⊆ Ico X (X + L * R)) (hcard : V.card ≤ D.card)
    (hL : 0 < L)
    (hrich : ∀ u ∈ V, (L : ℝ) / 256 ≤ (incidentRows X L D u).card) :
    (∑ d ∈ D, ∑ u ∈ V, ((V.filter fun v => v % d = u % d).card : ℝ)) ≤
      2^14 * (D.card : ℝ)^2 * gcdLambda n G := by
  classical
  by_cases hVe : V = ∅
  · have hLam : 0 ≤ gcdLambda n G :=
      (show 0 ≤ G by linarith).trans (le_gcdLambda (n := n) (by linarith : 0 ≤ G))
    rw [hVe]
    simp only [sum_empty, sum_const_zero]
    positivity
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hVe
  have hvI := mem_Ico.mp (hV hv)
  have hH : 0 < L * R := by omega
  let S := signedSteps (L * R)
  let P (e : ℕ) := V ∩ firstMultiples X L e
  let A (e y : ℕ) (t : ℤ) := energyHit (P e) y t
  let w (t : ℤ) : ℝ := r D t.natAbs
  let N (e y : ℕ) := ∑ t ∈ S, w t * A e y t
  let T := ∑ e ∈ D, ∑ y ∈ V, N e y
  let B := ∑ e ∈ D, ∑ y ∈ V, (N e y)^2
  let μ (t u : ℤ) := ∑ e ∈ D, ∑ y ∈ V, A e y t * A e y u
  let J := S.sigma (fun t => S.erase t)
  let Q := ∑ p ∈ J, (μ p.1 p.2)^2
  let O := ∑ p ∈ J, (w p.1 * w p.2) * μ p.1 p.2
  let F := ∑ y ∈ V, ∑ x ∈ V.erase y, (r D (dist y x) : ℝ)
  let E := ∑ e ∈ D, ∑ y ∈ V, ((V.filter fun z => z % e = y % e).card : ℝ)
  have hwn (t : ℤ) : 0 ≤ w t := by dsimp [w]; positivity
  have hAn (e y : ℕ) (t : ℤ) : 0 ≤ A e y t := energyHit_nonneg _ _ _
  have hμn (t u : ℤ) : 0 ≤ μ t u := by
    exact sum_nonneg fun e he => sum_nonneg fun y hy => mul_nonneg (hAn e y t) (hAn e y u)
  have hN (e y : ℕ) (hy : y ∈ V) :
      N e y = ∑ x ∈ V.erase y,
        if x ∈ firstMultiples X L e then (r D (dist y x) : ℝ) else 0 := by
    calc
      N e y = ∑ t ∈ S, if ∃ x ∈ (P e).erase y, (x : ℤ) - y = t then w t else 0 := by
        apply sum_congr rfl
        intro t ht
        have hne := (mem_erase.mp ht).1
        have hh : (∃ x ∈ (P e).erase y, (x : ℤ) - y = t) ↔
            ∃ x ∈ P e, (x : ℤ) - y = t := by
          constructor
          · rintro ⟨x, hx, hxt⟩
            exact ⟨x, (mem_erase.mp hx).2, hxt⟩
          · rintro ⟨x, hx, hxt⟩
            exact ⟨x, mem_erase.mpr ⟨by omega, hx⟩, hxt⟩
        simp only [A, energyHit, hh]
        split <;> simp
      _ = ∑ x ∈ (P e).erase y, w ((x : ℤ) - y) :=
        energy_shift_sum _ _ _ (by
          intro x hx
          obtain ⟨hne, hx'⟩ := mem_erase.mp hx
          exact energy_nonzero_shift (hV hy) (hV (mem_inter.mp hx').1) hne) w
      _ = _ := by
        have heq : (P e).erase y = (V.erase y).filter (· ∈ firstMultiples X L e) := by
          ext x
          simp [P, and_assoc]
        rw [heq, sum_filter]
        rfl
  have hmass : (L : ℝ) / 256 * F ≤ T := by
    have hx (y : ℕ) (hy : y ∈ V) :
        (∑ e ∈ D, N e y) =
          ∑ x ∈ V.erase y,
            (r D (dist y x) : ℝ) * ((incidentRows X L D x).card : ℝ) := by
      simp only [hN _ _ hy]
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      simp only [incidentRows, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        mul_sum]
      apply sum_congr rfl
      intro e he
      split <;> simp_all
    rw [show T = ∑ y ∈ V, ∑ e ∈ D, N e y from sum_comm]
    simp only [F, mul_sum]
    apply sum_le_sum
    intro y hy
    rw [hx y hy]
    exact sum_le_sum fun x hx =>
      (mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left (hrich x (mem_of_mem_erase hx)) (by positivity))
  have henergy : E = (D.card : ℝ) * V.card + F := by
    dsimp only [E, F]
    rw [sum_comm]
    simp_rw [congruence_count]
    have hh (y : ℕ) (hy : y ∈ V) :
        (∑ x ∈ V, (r D (dist y x) : ℝ)) =
          (D.card : ℝ) + ∑ x ∈ V.erase y, (r D (dist y x) : ℝ) := by
      rw [← sum_erase_add _ _ hy, add_comm]
      simp [dist, r]
    calc
      _ = ∑ y ∈ V, ((D.card : ℝ) + ∑ x ∈ V.erase y, (r D (dist y x) : ℝ)) :=
        sum_congr rfl hh
      _ = _ := by simp [sum_add_distrib, mul_comm]
  have hcs : T^2 ≤ (D.card : ℝ) * V.card * B := by
    have hh := energy_square_sum (D ×ˢ V) (fun p : ℕ × ℕ => N p.1 p.2)
    simpa only [T, B, card_product, Nat.cast_mul, sum_product] using hh
  have hdiag : B ≤ (L : ℝ) * T + O := by
    calc
      B = (∑ e ∈ D, ∑ y ∈ V, ∑ t ∈ S, (w t * A e y t)^2) + O := by
        dsimp only [B, N]
        simp only [energy_offdiag_sum, sum_add_distrib]
        congr 1
        rw [show O = ∑ t ∈ S, ∑ u ∈ S.erase t, (w t * w u) * μ t u from
          (sum_sigma' S (fun t => S.erase t) (fun t u => (w t * w u) * μ t u)).symm]
        simp only [μ, mul_sum]
        conv_lhs =>
          arg 2
          intro e
          rw [sum_comm (s := V) (t := S)]
        rw [sum_comm (s := D) (t := S)]
        apply sum_congr rfl
        intro t ht
        conv_lhs =>
          arg 2
          intro e
          rw [sum_comm (s := V) (t := S.erase t)]
        rw [sum_comm (s := D) (t := S.erase t)]
        apply sum_congr rfl
        intro u hu
        apply sum_congr rfl
        intro e he
        apply sum_congr rfl
        intro y hy
        ring
      _ ≤ _ := by
        apply add_le_add_left
        simp only [T, N, mul_sum]
        apply sum_le_sum
        intro e he
        apply sum_le_sum
        intro y hy
        apply sum_le_sum
        intro t ht
        have hw : w t ≤ (L : ℝ) := by
          dsimp [w]
          exact_mod_cast signedSteps_divisor_bound hD ht
        rw [mul_pow]
        change (w t)^2 * (energyHit (P e) y t)^2 ≤ _
        rw [energyHit_sq]
        calc
          _ ≤ ((L : ℝ) * w t) * A e y t :=
            mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (hwn t) (sub_nonneg.mpr hw)])
              (hAn e y t)
          _ = _ := by ring
  have hOsq : O^2 ≤ (4 * (L : ℝ) * D.card * G)^2 * Q := by
    have hW : (∑ t ∈ S, (w t)^2) ≤ 4 * (L : ℝ) * D.card * G :=
      signedSteps_second_moment hG hD hn hH
    have hh := sum_mul_sq_le_sq_mul_sq J
      (fun p : Sigma (fun _ : ℤ => ℤ) => w p.1 * w p.2) (fun p => μ p.1 p.2)
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    calc
      (∑ p ∈ J, (w p.1 * w p.2)^2) = ∑ t ∈ S, ∑ u ∈ S.erase t, (w t * w u)^2 :=
        (sum_sigma' S (fun t => S.erase t) (fun t u => (w t * w u)^2)).symm
      _ ≤ ∑ t ∈ S, ∑ u ∈ S, (w t * w u)^2 := by
        exact sum_le_sum fun t ht =>
          sum_le_sum_of_subset_of_nonneg (erase_subset t S) (fun _ _ _ => sq_nonneg _)
      _ = (∑ t ∈ S, (w t)^2)^2 := by
        simp only [mul_pow, ← mul_sum]
        rw [pow_two, sum_mul]
      _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hW 2
  have hQ : Q ≤ 4 * (L : ℝ)^2 * gcdLambda n G * E := by
    rw [show Q = ∑ t ∈ S, ∑ u ∈ S.erase t, (μ t u)^2 from
      (sum_sigma' S (fun t => S.erase t) (fun t u => (μ t u)^2)).symm]
    exact energy_q_bound hG hG₁ hD hn P (fun _ _ => inter_subset_right)
  have hO₀ : 0 ≤ O := sum_nonneg fun p hp =>
    mul_nonneg (mul_nonneg (hwn _) (hwn _)) (hμn _ _)
  have hQ₀ : 0 ≤ Q := sum_nonneg fun p hp => sq_nonneg _
  have hF₀ : 0 ≤ F := sum_nonneg fun y hy => sum_nonneg fun x hx => Nat.cast_nonneg _
  exact energy_closure (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hcard)
    (by exact_mod_cast hL) hG₁ (le_gcdLambda (n := n) (by linarith : 0 ≤ G))
    hF₀ henergy hmass hcs hdiag hO₀ hQ₀ hOsq hQ

/-! ## The cubic midpoint bound -/

private theorem sum_by_fibers {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → β}
    (h : ∀ a ∈ s, f a ∈ t) (w : β → ℝ) :
    (∑ a ∈ s, w (f a)) =
      ∑ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) * w b := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_fiberwise_of_maps_to' h w).symm

private theorem double_fiber_card_le (d r : ℕ) :
    ((Finset.range d).filter fun c => (2 * c) % d = r).card ≤ 2 := by
  calc
    _ ≤ ({r / 2, (r + d) / 2} : Finset ℕ).card := by
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h := Nat.mod_add_div (2 * c) d
      have hq : (2 * c) / d < 2 := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hc.1)).2 (by omega)
      generalize 2 * c / d = q at h hq
      rcases (show q = 0 ∨ q = 1 by omega) with h0 | h1
      · rw [h0, Nat.mul_zero, Nat.add_zero, hc.2] at h
        exact Or.inl (by omega)
      · rw [h1, Nat.mul_one, hc.2] at h
        exact Or.inr (by omega)
    _ ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)

private theorem modDouble_card_le (U : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    (((U ×ˢ U).filter fun p => p.2 % d = (2 * p.1) % d).card : ℝ) ≤
      2 * ∑ u ∈ U, ((U.filter fun v => v % d = u % d).card : ℝ) := by
  let m (c : ℕ) : ℝ := ((U.filter fun v => v % d = c).card : ℝ)
  let f (c : ℕ) : ℕ := (2 * c) % d
  have hr (u : ℕ) : u % d ∈ Finset.range d := Finset.mem_range.mpr (Nat.mod_lt _ hd)
  have hf (u : ℕ) : f u ∈ Finset.range d := hr (2 * u)
  have hcard : (((U ×ˢ U).filter fun p => p.2 % d = (2 * p.1) % d).card : ℝ)
      = ∑ u ∈ U, m (f (u % d)) := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst)
      (s := (U ×ˢ U).filter fun p => p.2 % d = (2 * p.1) % d) (t := U)
      (by intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    rw [h, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have heq : (((U ×ˢ U).filter fun p => p.2 % d = (2 * p.1) % d).filter
        fun p => p.1 = u) =
        {u} ×ˢ (U.filter fun v => v % d = (2 * u) % d) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hy⟩, hxy⟩, rfl⟩
        exact ⟨rfl, hy, hxy⟩
      · rintro ⟨rfl, hy, hxy⟩
        exact ⟨⟨⟨hu, hy⟩, hxy⟩, rfl⟩
    rw [heq, Finset.card_product, Finset.card_singleton, one_mul]
    change m ((2 * u) % d) = m ((2 * (u % d)) % d)
    congr 1
    rw [Nat.mul_mod, Nat.mul_mod 2 (u % d), Nat.mod_mod]
  have hdouble :
      (∑ c ∈ Finset.range d, (m (f c)) ^ 2) ≤ 2 * ∑ c ∈ Finset.range d, m c ^ 2 := by
    rw [sum_by_fibers (fun c _ => hf c) (fun c => m c ^ 2), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast double_fiber_card_le d c)
      (sq_nonneg _)
  rw [hcard]
  change (∑ u ∈ U, (fun c => m (f c)) (u % d)) ≤ 2 * ∑ u ∈ U, m (u % d)
  rw [sum_by_fibers (fun u _ => hr u) (fun c => m (f c)),
    sum_by_fibers (fun u _ => hr u) m]
  change (∑ c ∈ Finset.range d, m c * m (f c)) ≤ 2 * ∑ c ∈ Finset.range d, m c * m c
  simp only [← pow_two]
  have hprod :
      2 * (∑ c ∈ Finset.range d, m c * m (f c)) ≤
        (∑ c ∈ Finset.range d, m c ^ 2) + (∑ c ∈ Finset.range d, m (f c) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    nlinarith [sq_nonneg (m c - m (f c))]
  have hs : 0 ≤ ∑ c ∈ Finset.range d, m c ^ 2 :=
    Finset.sum_nonneg fun c _ => sq_nonneg (m c)
  linarith

/-- Count candidate midpoint images by at most twice the residue collisions. -/
theorem midpointImage_card_le (D U : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) :
    (((D ×ˢ (U ×ˢ U)).filter fun p => p.2.2 % p.1 = (2 * p.2.1) % p.1).card : ℝ) ≤
      2 * ∑ d ∈ D, ∑ u ∈ U, ((U.filter fun v => v % d = u % d).card : ℝ) := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst)
    (s := (D ×ˢ (U ×ˢ U)).filter fun p => p.2.2 % p.1 = (2 * p.2.1) % p.1) (t := D)
    (by intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
  rw [h, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have heq : (((D ×ˢ (U ×ˢ U)).filter fun p => p.2.2 % p.1 = (2 * p.2.1) % p.1).filter
      fun p => p.1 = d) =
      {d} ×ˢ ((U ×ˢ U).filter fun p => p.2 % d = (2 * p.1) % d) := by
    ext ⟨e, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, hy⟩, hey⟩, rfl⟩
      exact ⟨rfl, hy, hey⟩
    · rintro ⟨rfl, hy, hey⟩
      exact ⟨⟨⟨hd, hy⟩, hey⟩, rfl⟩
  rw [heq, Finset.card_product, Finset.card_singleton, one_mul]
  exact modDouble_card_le U d (hD d hd)

private def richLongRows (B V : Finset ℕ) (X L R d : ℕ) : Finset ℕ :=
  B.filter fun e => L * R < Nat.lcm d e ∧
    ((firstMultiples X L d ∩ firstMultiples X L e) ∩ V).Nonempty

private theorem richLongRows_total {n R L X : ℕ} {G : ℝ} {D : Finset ℕ}
    (hG : GCDSumBound n G) (hG₀ : 0 ≤ G) (hD : D ⊆ Ioc (R / 2) R) (hn : D.card ≤ n)
    {B V : Finset ℕ} (hB : B ⊆ D) (hV : V.card ≤ D.card) (hs : 0 < D.card)
    (hlarge : 64 * G ≤ (L : ℝ)) (hL : 0 < L)
    (htotal : (3 / 4 : ℝ) * (D.card : ℝ) * L ≤
      ∑ u ∈ V, ((incidentRows X L B u).card : ℝ)) :
    (3 / 8 : ℝ) * (D.card : ℝ) * (L : ℝ)^2 ≤
      ∑ d ∈ B, ((richLongRows B V X L R d).card : ℝ) := by
  classical
  let P := firstMultiples X L
  let b (u : ℕ) : ℝ := (incidentRows X L B u).card
  have hdpos : (0 : ℝ) < D.card := by exact_mod_cast hs
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hcs := sq_sum_le_card_mul_sum_sq (s := V) (f := b)
  have hcV : (V.card : ℝ) ≤ D.card := by exact_mod_cast hV
  have hsq : (9 / 16 : ℝ) * (D.card : ℝ) * (L : ℝ)^2 ≤ ∑ u ∈ V, b u ^ 2 := by
    apply (mul_le_mul_iff_right₀ hdpos).mp
    calc
      _ = ((3 / 4 : ℝ) * (D.card : ℝ) * L)^2 := by ring
      _ ≤ (∑ u ∈ V, b u)^2 := pow_le_pow_left₀ (by positivity) htotal _
      _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right hcV (sum_nonneg fun _ _ => sq_nonneg _)
  have heq : ∑ u ∈ V, b u ^ 2 = ∑ d ∈ B, ∑ e ∈ B, (((P d ∩ P e) ∩ V).card : ℝ) := by
    have hexp (u : ℕ) (hu : u ∈ V) : b u ^ 2 = ∑ d ∈ B, ∑ e ∈ B,
        if u ∈ (P d ∩ P e) ∩ V then (1 : ℝ) else 0 := by
      simp only [b, incidentRows, card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, pow_two, sum_mul]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [mem_inter]
      by_cases h₁ : u ∈ P d <;> by_cases h₂ : u ∈ P e <;>
        simp [P, h₁, h₂, hu]
    rw [sum_congr rfl hexp]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext u
    simp only [mem_filter, mem_inter]
    tauto
  have hpair (d) (hd : d ∈ B) (e) (he : e ∈ B) :
      (((P d ∩ P e) ∩ V).card : ℝ) ≤ (if e ∈ richLongRows B V X L R d then 1 else 0) +
        2 * (((L * R : ℕ) : ℝ) / Nat.lcm d e) := by
    have hb : (((P d ∩ P e) ∩ V).card : ℝ) ≤ _ :=
      (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
        (intersection_card_bound (X := X) (L := L) (hD (hB hd)) (hD (hB he)))
    by_cases hlt : L * R < Nat.lcm d e
    · have hdiv : ((L * R : ℕ) : ℝ) / Nat.lcm d e < 1 := by
        apply (div_lt_one (by exact_mod_cast Nat.lcm_pos (band_pos (hD (hB hd))) (band_pos (hD (hB he))))).2
        exact_mod_cast hlt
      have hsmall : ((P d ∩ P e) ∩ V).card ≤ 1 := by
        by_contra! h
        have h' : (2 : ℝ) ≤ ((P d ∩ P e) ∩ V).card := by exact_mod_cast h
        change (((P d ∩ P e) ∩ V).card : ℝ) ≤ _ at hb
        linarith
      by_cases hne : ((P d ∩ P e) ∩ V).Nonempty
      · have hm : e ∈ richLongRows B V X L R d := mem_filter.mpr ⟨he, hlt, hne⟩
        simp only [hm, ite_true]
        have hc : (((P d ∩ P e) ∩ V).card : ℝ) ≤ 1 := by exact_mod_cast hsmall
        linarith only [hc, show (0 : ℝ) ≤ ((L * R : ℕ) : ℝ) / Nat.lcm d e by positivity]
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
        positivity
    · have hdiv : 1 ≤ ((L * R : ℕ) : ℝ) / Nat.lcm d e := by
        apply (one_le_div (by exact_mod_cast Nat.lcm_pos (band_pos (hD (hB hd))) (band_pos (hD (hB he))))).2
        exact_mod_cast (le_of_not_gt hlt)
      have hm : e ∉ richLongRows B V X L R d := fun h => hlt (mem_filter.mp h).2.1
      simp only [hm, ite_false, zero_add]
      linarith
  have hshort : ∑ d ∈ B, ∑ e ∈ B, 2 * (((L * R : ℕ) : ℝ) / Nat.lcm d e) ≤
      4 * (L : ℝ) * D.card * G := by
    calc
      _ ≤ ∑ d ∈ B, ∑ e ∈ B,
        (4 * (L : ℝ)) * ((Nat.gcd d e : ℝ) / Real.sqrt ((d : ℝ) * e)) := by
        apply sum_le_sum
        intro d hd
        apply sum_le_sum
        intro e he
        linarith [lcm_bound (L := L) (hD (hB hd)) (hD (hB he))]
      _ ≤ _ := by
        simp_rw [← mul_sum]
        rw [mul_assoc (4 * (L : ℝ))]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (hG B (fun _ hd => band_pos (hD (hB hd))) ((card_le_card hB).trans hn)).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hB) hG₀
  have hI := hsq.trans (heq.le.trans (sum_le_sum
    (fun d hd => sum_le_sum (fun e he => hpair d hd e he))))
  simp_rw [sum_add_distrib] at hI
  have hind (d : ℕ) : ∑ e ∈ B, (if e ∈ richLongRows B V X L R d then (1 : ℝ) else 0) =
      ((richLongRows B V X L R d).card : ℝ) := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    exact mem_filter.trans ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  simp_rw [hind] at hI
  have hquarter : 4 * (L : ℝ) * D.card * G ≤ (D.card : ℝ) * (L : ℝ)^2 / 16 := by
    nlinarith [mul_le_mul_of_nonneg_left hlarge (show 0 ≤ (L : ℝ) * D.card by positivity)]
  have hnonneg : 0 ≤ (D.card : ℝ) * (L : ℝ)^2 := by positivity
  linarith

private theorem rich_incidence_lower {L X : ℕ} {D U V : Finset ℕ}
    (hpos : ∀ d ∈ D, 0 < d) (hrows : ∀ d ∈ D, firstMultiples X L d ⊆ U)
    (hU : U.card ≤ D.card)
    (hpoor : ∀ u ∈ U \ V, ((incidentRows X L D u).card : ℝ) ≤ (L : ℝ) / 256) :
    (3 / 4 : ℝ) * (D.card : ℝ) * L ≤ ∑ u ∈ V, ((incidentRows X L
      (D.filter fun d => ((firstMultiples X L d \ V).card : ℝ) ≤ (L : ℝ) / 32) u).card : ℝ) := by
  classical
  let P := firstMultiples X L
  let B := D.filter fun d => ((P d \ V).card : ℝ) ≤ (L : ℝ) / 32
  have hB : B ⊆ D := filter_subset _ _
  have hswap (C W : Finset ℕ) : ∑ u ∈ W, ((incidentRows X L C u).card : ℝ) =
      ∑ d ∈ C, ((W.filter fun u => u ∈ P d).card : ℝ) := by
    unfold incidentRows
    exact sum_filter_swap W C (fun u d => u ∈ P d)
  have heq : ∑ u ∈ U \ V, ((incidentRows X L D u).card : ℝ) =
      ∑ d ∈ D, ((P d \ V).card : ℝ) := by
    rw [hswap]
    apply sum_congr rfl
    intro d hd
    congr 2
    ext u
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hrows d hd h.1, h.2⟩, h.1⟩⟩
  have hpoorSum : ∑ d ∈ D, ((P d \ V).card : ℝ) ≤ (D.card : ℝ) * (L / 256) := by
    rw [← heq]
    calc
      _ ≤ ∑ u ∈ U \ V, (L : ℝ) / 256 := sum_le_sum hpoor
      _ = ((U \ V).card : ℝ) * (L / 256) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_card sdiff_subset).trans hU) (by positivity)
  have hbad : ((D \ B).card : ℝ) * (L / 32) ≤ (D.card : ℝ) * (L / 256) := by
    calc
      _ = ∑ d ∈ D \ B, (L : ℝ) / 32 := by simp
      _ ≤ ∑ d ∈ D \ B, ((P d \ V).card : ℝ) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hdD, hdB⟩ := mem_sdiff.mp hd
        exact le_of_not_ge (fun h => hdB (mem_filter.mpr ⟨hdD, h⟩))
      _ ≤ ∑ d ∈ D, ((P d \ V).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
      _ ≤ _ := hpoorSum
  have hcards : ((D \ B).card : ℝ) + B.card = D.card := by
    exact_mod_cast (show (D \ B).card + B.card = D.card by
      rw [card_sdiff_of_subset hB]; exact Nat.sub_add_cancel (card_le_card hB))
  change _ ≤ ∑ u ∈ V, ((incidentRows X L B u).card : ℝ)
  rw [hswap]
  have hrow (d) (hd : d ∈ B) :
      ((V.filter fun u => u ∈ P d).card : ℝ) = L - (P d \ V).card := by
    have hc : (V.filter fun u => u ∈ P d).card + (P d \ V).card = L := by
      rw [show (V.filter fun u => u ∈ P d) = P d ∩ V by
        ext u; simp [and_comm]]
      rw [← card_union_of_disjoint (by
        rw [disjoint_left]; simp only [mem_inter, mem_sdiff]; tauto)]
      rw [show (P d ∩ V) ∪ (P d \ V) = P d by ext u; simp]
      exact firstMultiples_card (hpos d (hB hd))
    have hc' : ((V.filter fun u => u ∈ P d).card : ℝ) + (P d \ V).card = L := by
      exact_mod_cast hc
    linarith
  rw [sum_congr rfl hrow, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hs : ∑ d ∈ B, ((P d \ V).card : ℝ) ≤ (D.card : ℝ) * (L / 256) :=
    (sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => by positivity)).trans hpoorSum
  nlinarith [congrArg (fun x : ℝ => x * (L : ℝ)) hcards,
    mul_nonneg (show (0 : ℝ) ≤ D.card by positivity) (show (0 : ℝ) ≤ L by positivity)]
private noncomputable def richStepRows (B V : Finset ℕ) (X L R d : ℕ) (t : ℤ) : Finset ℕ := by
  classical
  exact (richLongRows B V X L R d).filter fun e => (e : ℤ) ∣ t ∧
    ∃ u ∈ (firstMultiples X L d ∩ firstMultiples X L e) ∩ V,
      ∃ x ∈ firstMultiples X L e ∩ V, ∃ w ∈ firstMultiples X L e ∩ V,
        (x : ℤ) = (u : ℤ) + t ∧ (w : ℤ) = (u : ℤ) + 2 * t

private theorem many_rich_steps {B V : Finset ℕ} {X L R d e : ℕ}
    (hB : B ⊆ Ioc (R / 2) R) (hL : 64 ≤ L)
    (he : e ∈ richLongRows B V X L R d)
    (hbad : ((firstMultiples X L e \ V).card : ℝ) ≤ (L : ℝ) / 32) :
    (L : ℝ) / 8 ≤ (((signedSteps (L * R)).filter
        fun t => e ∈ richStepRows B V X L R d t).card : ℝ) := by
  classical
  let M := (L - 1) / 4
  obtain ⟨heB, _, u, hu⟩ := mem_filter.mp he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_inter.mp (mem_inter.mp hu).1).2
  have hiL := mem_range.mp hi
  have hep := band_pos (hB heB)
  have heR := (mem_Ioc.mp (hB heB)).2
  have hM : 4 * M + 1 ≤ L := by
    have := Nat.div_mul_le_self (L - 1) 4
    dsimp [M]
    omega
  let sign : ℤ := if 2 * i < L then 1 else -1
  let t (k : ℕ) : ℤ := sign * (e : ℤ) * ((k : ℤ) + 1)
  let v (j k : ℕ) := rowTerm X e (if 2 * i < L then i + j * (k + 1) else i - j * (k + 1))
  have hv (j k : ℕ) (hj : j ≤ 2) (hk : k ∈ range M) :
      v j k ∈ firstMultiples X L e ∧
        (v j k : ℤ) = (rowTerm X e i : ℤ) + (j : ℤ) * t k := by
    have hjk : j * (k + 1) ≤ 2 * M :=
      Nat.mul_le_mul hj (mem_range.mp hk)
    by_cases h : 2 * i < L
    · have hidx : i + j * (k + 1) < L := by omega
      refine ⟨mem_image.mpr ⟨_, mem_range.mpr hidx, by simp [v, h]⟩, ?_⟩
      simp [v, rowTerm, t, sign, h]
      ring
    · have hle : j * (k + 1) ≤ i := by omega
      have hidx : i - j * (k + 1) < L := by omega
      refine ⟨mem_image.mpr ⟨_, mem_range.mpr hidx, by simp [v, h]⟩, ?_⟩
      simp [v, rowTerm, t, sign, h, Nat.cast_sub hle]
      ring
  have ht_inj : Function.Injective t := by
    intro k k' h
    have he' : (0 : ℤ) < e := by exact_mod_cast hep
    simp only [t, sign] at h
    split_ifs at h <;> exact_mod_cast (show (k : ℤ) = k' by nlinarith)
  have hloss (j : ℕ) (hj₀ : 0 < j) (hj : j ≤ 2) :
      (((range M).filter fun k => v j k ∉ V).card : ℝ) ≤
        (firstMultiples X L e \ V).card := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (v j)
    · intro k hk
      obtain ⟨hkM, hkV⟩ := mem_filter.mp hk
      exact mem_sdiff.mpr ⟨(hv j k hj hkM).1, hkV⟩
    · intro k hk k' hk' heq
      have h₁ := (hv j k hj (mem_filter.mp hk).1).2
      have h₂ := (hv j k' hj (mem_filter.mp hk').1).2
      have hj' : (0 : ℤ) < j := by exact_mod_cast hj₀
      apply ht_inj
      rw [heq] at h₁
      nlinarith
  let W := (range M).filter (fun k => v 1 k ∈ V ∧ v 2 k ∈ V)
  have hcard : M ≤ W.card +
      ((range M).filter fun k => v 1 k ∉ V).card +
      ((range M).filter fun k => v 2 k ∉ V).card := by
    calc
      M = (range M).card := (card_range M).symm
      _ ≤ (W ∪ ((range M).filter fun k => v 1 k ∉ V) ∪
          ((range M).filter fun k => v 2 k ∉ V)).card := by
        apply card_le_card
        intro k hk
        simp only [W, mem_union, mem_filter]
        tauto
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hcard' : (M : ℝ) ≤ (W.card : ℝ) +
      ((range M).filter fun k => v 1 k ∉ V).card +
      ((range M).filter fun k => v 2 k ∉ V).card := by exact_mod_cast hcard
  have hW : W.card ≤ ((signedSteps (L * R)).filter
        fun t => e ∈ richStepRows B V X L R d t).card := by
    refine card_le_card_of_injOn t ?_ ht_inj.injOn
    intro k hk
    obtain ⟨hkM, hk₁, hk₂⟩ := mem_filter.mp hk
    have hkL : k + 1 < L := by have := mem_range.mp hkM; omega
    have hb' : e * (k + 1) < L * R := by
      calc
        _ < e * L := Nat.mul_lt_mul_of_pos_left hkL hep
        _ ≤ _ := by rw [Nat.mul_comm e L]; exact Nat.mul_le_mul_left L heR
    have hb : (e : ℤ) * ((k : ℤ) + 1) < ((L * R : ℕ) : ℤ) := by exact_mod_cast hb'
    have hp : (0 : ℤ) < (e : ℤ) * ((k : ℤ) + 1) := by positivity
    refine mem_filter.mpr ⟨?_, mem_filter.mpr ⟨he, ?_, rowTerm X e i, hu, ?_⟩⟩
    · simp only [signedSteps, mem_erase, mem_Ioo, t, sign]
      split_ifs <;> exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨sign * ((k : ℤ) + 1), ?_⟩
      dsimp [t]
      ring
    · obtain ⟨hv₁, hx⟩ := hv 1 k (by omega) hkM
      obtain ⟨hv₂, hw⟩ := hv 2 k (by omega) hkM
      exact ⟨v 1 k, mem_inter.mpr ⟨hv₁, hk₁⟩, v 2 k, mem_inter.mpr ⟨hv₂, hk₂⟩,
        by simpa using hx, by simpa using hw⟩
  have hMlo : L ≤ 4 * M + 4 := by dsimp [M]; omega
  have hMlo' : (L : ℝ) ≤ 4 * (M : ℝ) + 4 := by exact_mod_cast hMlo
  have hL' : (64 : ℝ) ≤ L := by exact_mod_cast hL
  have hW' : (W.card : ℝ) ≤ _ := Nat.cast_le.mpr hW
  linarith [hloss 1 (by omega) (by omega), hloss 2 (by omega) (by omega)]
/-- A deficient family in one band forces the cubic bound. -/
theorem midpoint_band_bound {n R L X : ℕ} {G : ℝ} {D : Finset ℕ}
    (hG : GCDSumBound n G) (hG₁ : 1 ≤ G) (hD : D ⊆ Ioc (R / 2) R)
    (hn : D.card ≤ n) (hDne : D.Nonempty) (hlarge : 64 * G ≤ (L : ℝ))
    (hU : (D.biUnion (firstMultiples X L)).card ≤ D.card) :
    (L : ℝ)^3 ≤ (2^24 * Real.sqrt 2) * (D.card : ℝ) * G * gcdLambda n G := by
  classical
  let P := firstMultiples X L
  let U := D.biUnion P
  let V := U.filter fun u => (L : ℝ) / 256 ≤ (incidentRows X L D u).card
  let B := D.filter fun d => ((P d \ V).card : ℝ) ≤ (L : ℝ) / 32
  let S := signedSteps (L * R)
  let K := (B ×ˢ S).filter fun p => (richStepRows B V X L R p.1 p.2).Nonempty
  let F : ℝ := ∑ d ∈ B, ((richLongRows B V X L R d).card : ℝ)
  let k (p : ℕ × ℤ) : ℝ := (richStepRows B V X L R p.1 p.2).card
  let T : ℝ := ∑ p ∈ (B ×ˢ S), k p
  have hB : B ⊆ D := filter_subset _ _
  have hVU : V ⊆ U := filter_subset _ _
  have hVcard := (card_le_card hVU).trans hU
  have hL₆₄ : 64 ≤ L := by
    exact_mod_cast (show (64 : ℝ) ≤ L by linarith)
  have hLpos : 0 < L := by omega
  have hLp : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hDpos : 0 < D.card := card_pos.mpr hDne
  have hDp : (0 : ℝ) < D.card := by exact_mod_cast hDpos
  have hG₀ : 0 ≤ G := by linarith
  obtain ⟨d₀, hd₀⟩ := hDne
  have hR : 0 < R := (band_pos (hD hd₀)).trans_le (mem_Ioc.mp (hD hd₀)).2
  have hrows (d : ℕ) (hd : d ∈ D) : P d ⊆ U := fun _ hu => mem_biUnion.mpr ⟨d, hd, hu⟩
  have hVband : V ⊆ Ico X (X + L * R) := by
    intro u hu
    obtain ⟨d, hd, hud⟩ := mem_biUnion.mp (hVU hu)
    exact firstMultiples_subset_Ico (hD hd) hud
  have htotal : (3 / 4 : ℝ) * (D.card : ℝ) * L ≤
      ∑ u ∈ V, ((incidentRows X L B u).card : ℝ) := by
    apply rich_incidence_lower (fun d hd => band_pos (hD hd)) hrows hU
    intro u hu
    obtain ⟨huU, huV⟩ := mem_sdiff.mp hu
    exact le_of_not_ge (fun h => huV (mem_filter.mpr ⟨huU, h⟩))
  have hF : (3 / 8 : ℝ) * (D.card : ℝ) * (L : ℝ)^2 ≤ F :=
    richLongRows_total hG hG₀ hD hn hB hVcard hDpos hlarge hLpos htotal
  have hT : (L : ℝ) * F ≤ 8 * T := by
    dsimp [T, F]
    rw [sum_product, mul_sum, mul_sum]
    apply sum_le_sum
    intro d hd
    have hsum : ∑ t ∈ S, k (d, t) =
        ∑ e ∈ richLongRows B V X L R d,
          (((S.filter fun t => e ∈ richStepRows B V X L R d t).card : ℕ) : ℝ) := by
      simp_rw [k, richStepRows]
      rw [sum_filter_swap]
      apply sum_congr rfl
      intro e he
      simp [he]
    rw [hsum, mul_sum, card_eq_sum_ones, Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro e he
    rw [Nat.cast_one, mul_one]
    have hb := many_rich_steps (hB.trans hD) hL₆₄ he
      (mem_filter.mp (mem_filter.mp he).1).2
    linarith only [hb]
  have hmoment : ∑ p ∈ B ×ˢ S, (k p)^2 ≤ 4 * (L : ℝ) * G * F := by
    rw [sum_product, show F = ∑ d ∈ B, ((richLongRows B V X L R d).card : ℝ) from rfl, mul_sum]
    apply sum_le_sum
    intro d hd
    calc
      _ ≤ ∑ t ∈ S, (r (richLongRows B V X L R d) t.natAbs : ℝ)^2 := by
        apply sum_le_sum
        intro t _
        apply pow_le_pow_left₀ (by positivity)
        apply Nat.cast_le.mpr
        apply card_le_card
        intro e he
        obtain ⟨he, hdiv, _⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨he, ?_⟩
        rwa [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      _ ≤ _ := by
        have hsub : richLongRows B V X L R d ⊆ D := (filter_subset _ _).trans hB
        have h := signedSteps_second_moment hG (hsub.trans hD)
          ((card_le_card hsub).trans hn) (Nat.mul_pos hLpos hR)
        change (∑ t ∈ S, (r (richLongRows B V X L R d) t.natAbs : ℝ)^2) ≤ _ at h
        linarith only [h]
  have hsupport : ∑ p ∈ K, k p = T := by
    apply sum_subset (filter_subset _ _)
    intro p hp hnot
    have hempty : richStepRows B V X L R p.1 p.2 = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun h => hnot (mem_filter.mpr ⟨hp, h⟩))
    simp [k, hempty]
  have hcs : T^2 ≤ (K.card : ℝ) * (4 * (L : ℝ) * G * F) := by
    rw [← hsupport]
    refine (sq_sum_le_card_mul_sum_sq (s := K) (f := k)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hmoment
  have hFpos : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hTpos : 0 < T := by
    have := mul_pos hLp hFpos
    linarith
  have hTupper : T ≤ 32 * G * K.card := by
    apply (mul_le_mul_iff_right₀ hTpos).mp
    calc
      _ = T^2 := by ring
      _ ≤ _ := hcs
      _ = 4 * G * (K.card : ℝ) * ((L : ℝ) * F) := by ring
      _ ≤ 4 * G * (K.card : ℝ) * (8 * T) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by ring
  have hKlower : (3 / 8 : ℝ) * (D.card : ℝ) * (L : ℝ)^3 ≤ 256 * G * K.card := by
    have h := mul_le_mul_of_nonneg_right hF hLp.le
    nlinarith only [h, hT, hTupper]
  let Q := (D ×ˢ (V ×ˢ V)).filter fun p => p.2.2 % p.1 = (2 * p.2.1) % p.1
  have hpath (p : ℕ × ℤ) (hp : p ∈ K) :
      ∃ x w : ℕ, (p.1, x, w) ∈ Q ∧ (w : ℤ) - x = p.2 := by
    obtain ⟨hp', e, he⟩ := mem_filter.mp hp
    obtain ⟨he', _, u, hu, x, hx, w, hw, hxeq, hweq⟩ := mem_filter.mp he
    have hd := hB (mem_product.mp hp').1
    have hdu := firstMultiples_dvd (mem_inter.mp (mem_inter.mp hu).1).1
    have hww : w + u = 2 * x := by exact_mod_cast (show (w : ℤ) + u = 2 * x by omega)
    have hmod : w % p.1 = (2 * x) % p.1 := by
      rw [← hww, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdu, add_zero, Nat.mod_mod]
    exact ⟨x, w, mem_filter.mpr ⟨mem_product.mpr ⟨hd,
      mem_product.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hw).2⟩⟩, hmod⟩, by omega⟩
  choose x w hw using hpath
  let f (p : ℕ × ℤ) : ℕ × ℕ × ℕ := if hp : p ∈ K then (p.1, x p hp, w p hp) else (0, 0, 0)
  have hKQ : K.card ≤ Q.card := by
    apply card_le_card_of_injOn f
    · intro p hp
      change p ∈ K at hp
      simpa [f, hp] using (hw p hp).1
    · intro p hp q hq heq
      change p ∈ K at hp
      change q ∈ K at hq
      simp only [f, hp, hq, dite_true, Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (by rw [← (hw p hp).2, ← (hw q hq).2, heq.2.1, heq.2.2])
  have hKupper : (K.card : ℝ) ≤ 2 ^ 15 * (D.card : ℝ)^2 * gcdLambda n G := by
    have henergy := rich_residue_energy_bound hG hG₁ hD hn hVband hVcard hLpos
      (fun u hu => (mem_filter.mp hu).2)
    have hQ := midpointImage_card_le D V (fun _ hd => band_pos (hD hd))
    have hcast : (K.card : ℝ) ≤ Q.card := by exact_mod_cast hKQ
    change (Q.card : ℝ) ≤ _ at hQ
    linarith only [hcast, hQ, henergy]
  have hLambda₀ : 0 ≤ gcdLambda n G := hG₀.trans (le_gcdLambda hG₀)
  have hC : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  apply (mul_le_mul_iff_right₀ hDp).mp
  calc
    _ ≤ (8 / 3 : ℝ) * (256 * G * K.card) := by linarith only [hKlower]
    _ ≤ (8 / 3 : ℝ) * (256 * G * (2 ^ 15 * (D.card : ℝ)^2 * gcdLambda n G)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKupper (by positivity)) (by norm_num)
    _ = (4 / 3 : ℝ) * (2^24 * (D.card : ℝ) * G * gcdLambda n G * D.card) := by ring
    _ ≤ Real.sqrt 2 * (2^24 * (D.card : ℝ) * G * gcdLambda n G * D.card) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by ring

/-! ## Hall matching and dyadic assembly -/

private theorem matching_of_no_deficit {R L X : ℕ} {D : Finset ℕ}
    (hD : D ⊆ Ioc (R / 2) R)
    (expand : ∀ E ⊆ D, E ⊆ Ioc (R / 2) R → 0 < E.card →
      (E.biUnion (firstMultiples X L)).card ≤ E.card → False) :
    HasDistinctMultiples D X (L * R) := by
  classical
  let P (a : (D : Set ℕ)) := firstMultiples X L a.val
  have hall (B : Finset (D : Set ℕ)) : B.card ≤ (B.biUnion P).card := by
    let E := B.image Subtype.val
    have hED : E ⊆ D := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha
      exact b.property
    have hEB : E.card = B.card := card_image_of_injective B Subtype.val_injective
    have hUnion : E.biUnion (firstMultiples X L) = B.biUnion P := by
      ext v
      simp only [mem_biUnion, mem_image, P, E]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, hv⟩
        exact ⟨b, hb, hv⟩
      · rintro ⟨b, hb, hv⟩
        exact ⟨b.val, ⟨b, hb, rfl⟩, hv⟩
    by_contra! hbad
    exact expand E hED (hED.trans hD) (by omega)
      (by rw [hUnion, hEB]; exact hbad.le)
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective P).mp hall
  let φ (a : ℕ) := if ha : a ∈ D then f ⟨a, ha⟩ else 0
  refine ⟨φ, ?_, ?_⟩
  · intro a ha b hb heq
    have ha' : a ∈ D := ha
    have hb' : b ∈ D := hb
    exact congrArg Subtype.val (hf (by simpa [φ, ha', hb'] using heq))
  · intro a ha
    have hp := hm ⟨a, ha⟩
    simpa [φ, ha] using And.intro
      (firstMultiples_subset_Ico (hD ha) hp) (firstMultiples_dvd hp)

/-- Assign the top band its own block, then continue with the halved endpoint. -/
theorem dyadic_assembly {n L : ℕ}
    (band : ∀ R (D : Finset ℕ), D ⊆ Ioc (R / 2) R → D.card ≤ n →
      ∀ X, HasDistinctMultiples D X (L * R)) :
    ∀ R (A : Finset ℕ), (∀ a ∈ A, 2 ≤ a ∧ a ≤ R) → A.card ≤ n →
      ∀ X, HasDistinctMultiples A X (2 * L * R) := by
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro A hA hn X
    by_cases hR : R < 2
    · have hEmpty : A = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro a ha
        obtain ⟨h₂, h₁⟩ := hA a ha
        omega
      simp [hEmpty, HasDistinctMultiples]
    let B := A.filter fun a => R / 2 < a
    let C := A.filter fun a => a ≤ R / 2
    have hB : B ⊆ Ioc (R / 2) R := by
      intro a ha
      obtain ⟨ha, hb⟩ := mem_filter.mp ha
      exact mem_Ioc.mpr ⟨hb, (hA a ha).2⟩
    have hC : ∀ a ∈ C, 2 ≤ a ∧ a ≤ R / 2 := by
      intro a ha
      obtain ⟨ha, hc⟩ := mem_filter.mp ha
      exact ⟨(hA a ha).1, hc⟩
    obtain ⟨f, hf, hf₀⟩ := band R B hB ((card_le_card (filter_subset _ _)).trans hn) X
    obtain ⟨g, hg, hg₀⟩ := ih (R / 2) (by omega) C hC
      ((card_le_card (filter_subset _ _)).trans hn) (X + L * R)
    have hlen : L * R + 2 * L * (R / 2) ≤ 2 * L * R := by
      have h := Nat.mul_le_mul_left L (show 2 * (R / 2) ≤ R by omega)
      rw [← mul_assoc, mul_comm L 2] at h
      calc
        _ ≤ L * R + L * R := Nat.add_le_add_left h _
        _ = _ := by ring
    let φ (a : ℕ) := if R / 2 < a then f a else g a
    have h₁ (a) (ha : a ∈ A) (hb : R / 2 < a) := hf₀ a (by
      exact mem_filter.mpr ⟨ha, hb⟩)
    have h₂ (a) (ha : a ∈ A) (hc : ¬ R / 2 < a) := hg₀ a (by
      exact mem_filter.mpr ⟨ha, Nat.le_of_not_gt hc⟩)
    refine ⟨φ, ?_, ?_⟩
    · intro a ha b hb heq
      have ha' : a ∈ A := ha
      have hb' : b ∈ A := hb
      by_cases hₐ : R / 2 < a <;> by_cases hᵦ : R / 2 < b
      · exact hf (mem_filter.mpr ⟨ha', hₐ⟩) (mem_filter.mpr ⟨hb', hᵦ⟩)
          (by simpa [φ, hₐ, hᵦ] using heq)
      · have hai := (mem_Ico.mp (h₁ a ha' hₐ).1).2
        have hbi := (mem_Ico.mp (h₂ b hb' hᵦ).1).1
        simp [φ, hₐ, hᵦ] at heq
        omega
      · have hai := (mem_Ico.mp (h₂ a ha' hₐ).1).1
        have hbi := (mem_Ico.mp (h₁ b hb' hᵦ).1).2
        simp [φ, hₐ, hᵦ] at heq
        omega
      · exact hg (mem_filter.mpr ⟨ha', Nat.le_of_not_gt hₐ⟩)
          (mem_filter.mpr ⟨hb', Nat.le_of_not_gt hᵦ⟩)
          (by simpa [φ, hₐ, hᵦ] using heq)
    · intro a ha
      by_cases hₐ : R / 2 < a
      · obtain ⟨h, hd⟩ := h₁ a ha hₐ
        obtain ⟨hlo, hhi⟩ := mem_Ico.mp h
        simpa [φ, hₐ] using And.intro (mem_Ico.mpr ⟨hlo,
          show f a < X + 2 * L * R by omega⟩) hd
      · obtain ⟨h, hd⟩ := h₂ a ha hₐ
        obtain ⟨hlo, hhi⟩ := mem_Ico.mp h
        simpa [φ, hₐ] using And.intro (mem_Ico.mpr ⟨show X ≤ g a by omega,
          show g a < X + 2 * L * R by omega⟩) hd

private theorem integer_matching {A : Finset ℕ} {L : ℕ}
    (hA : ∀ a ∈ A, 2 ≤ a) (h : ∀ X : ℕ, HasDistinctMultiples A X L) (X : ℤ) :
    HasDistinctIntegerMultiples A X L := by
  let P := ∏ a ∈ A, a
  let T : ℤ := (P : ℤ) * X.natAbs
  have hP : 0 < P := prod_pos fun a ha => (by have := hA a ha; omega)
  have hT : (X.natAbs : ℤ) ≤ T := by
    have hP' : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP
    simpa [T] using mul_le_mul_of_nonneg_right hP' (Int.natCast_nonneg X.natAbs)
  have hX : 0 ≤ X + T := by have := (Int.le_natAbs (a := -X)); simp at this; omega
  obtain ⟨f, hf, hm⟩ := h (X + T).toNat
  have hcast := Int.toNat_of_nonneg hX
  refine ⟨fun a => (f a : ℤ) - T, ?_, ?_⟩
  · intro a ha b hb he
    apply hf ha hb
    change (f a : ℤ) - T = (f b : ℤ) - T at he
    omega
  · intro a ha
    obtain ⟨hI, hd⟩ := hm a ha
    obtain ⟨hl, hh⟩ := mem_Ico.mp hI
    have hdiv : (a : ℤ) ∣ T :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem id ha)) _
    change X ≤ (f a : ℤ) - T ∧ (f a : ℤ) - T < X + (L : ℤ) ∧ _
    exact ⟨by omega, by omega, dvd_sub (Int.natCast_dvd_natCast.mpr hd) hdiv⟩

/-- A common row length suffices in every dyadic band. -/
theorem erdos709_matching {n L : ℕ} {G : ℝ} (hG : GCDSumBound n G)
    (hL : n < L ∨ (64 * G ≤ (L : ℝ) ∧
      (2^24 * Real.sqrt 2) * (n : ℝ) * gcdLambda n G ^ 2 < (L : ℝ)^3)) :
    ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ X : ℤ,
      HasDistinctIntegerMultiples A X (2 * L * A.sup id) := by
  intro A hcard hA X
  apply integer_matching hA _ X
  refine dyadic_assembly (n := n) (L := L) ?_ (A.sup id) A
    (fun a ha => ⟨hA a ha, le_sup (f := id) ha⟩) hcard.le
  intro R D hD hn Y
  refine matching_of_no_deficit hD (fun E hED hE hpos hUnion => ?_)
  have hEn := (card_le_card hED).trans hn
  rcases hL with hL | ⟨hlarge, hsize⟩
  · obtain ⟨e, he⟩ := card_pos.mp hpos
    have hrow : firstMultiples Y L e ⊆ E.biUnion (firstMultiples Y L) :=
      fun x hx => mem_biUnion.mpr ⟨e, he, hx⟩
    have h := (card_le_card hrow).trans (hUnion.trans hEn)
    rw [firstMultiples_card (band_pos (hE he))] at h
    exact (not_le_of_gt hL) h
  · have hG₁ := gcdSumBound_one_le hG (hpos.trans_le hEn)
    have hG₀ : 0 ≤ G := by linarith
    have hΛ : G ≤ gcdLambda n G := le_gcdLambda hG₀
    have hΛ₀ := hG₀.trans hΛ
    have hcard' : (E.card : ℝ) ≤ n := by exact_mod_cast hEn
    have hb := midpoint_band_bound hG hG₁ hE hEn (card_pos.mp hpos) hlarge hUnion
    refine (not_lt_of_ge (hb.trans ?_)) hsize
    rw [pow_two, ← mul_assoc]
    gcongr

/-- A uniform integer interval multiplier with exponent one third. -/
theorem erdos709_upper_bound {n : ℕ} {G : ℝ} (hG : GCDSumBound n G) :
    ∃ k : ℕ, (k : ℝ) ≤ 2^10 * ((n : ℝ) * gcdLambda n G ^ 2) ^ (1 / 3 : ℝ) ∧
      ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ X : ℤ,
        HasDistinctIntegerMultiples A X (k * A.sup id) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, by simp, fun A hcard _ X => ?_⟩
    have hA := card_eq_zero.mp hcard
    simp [hA, HasDistinctIntegerMultiples]
  let Λ := gcdLambda n G
  let z := ((n : ℝ) * Λ ^ 2) ^ (1 / 3 : ℝ)
  let L : ℕ := ⌈384 * z⌉₊
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hG₁ := gcdSumBound_one_le hG hn
  have hG₀ : 0 ≤ G := by linarith
  have hΛ : G ≤ Λ := le_gcdLambda hG₀
  have hΛ₁ : 1 ≤ Λ := hG₁.trans hΛ
  have hΛ₂ : 1 ≤ Λ ^ 2 := by nlinarith
  have hz : 1 ≤ z := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hn₁ hΛ₂) (by norm_num)
  have hzpow : z ^ 3 = (n : ℝ) * Λ ^ 2 := by
    dsimp [z]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlow : 384 * z ≤ (L : ℝ) := Nat.le_ceil _
  have hupp : (L : ℝ) < 384 * z + 1 := Nat.ceil_lt_add_one (by positivity)
  have hscale {a : ℝ} (ha : 0 ≤ a) (han : a ≤ n) (haΛ : a ≤ Λ) : a ≤ z := by
    apply (pow_le_pow_iff_left₀ ha (by positivity) (by decide : 3 ≠ 0)).mp
    rw [hzpow, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ ha haΛ 2) han ha (by positivity) |>.trans_eq (mul_comm _ _)
  have hL : n < L ∨ (64 * G ≤ (L : ℝ) ∧
      (2^24 * Real.sqrt 2) * (n : ℝ) * gcdLambda n G ^ 2 < (L : ℝ)^3) := by
    by_cases h : G ≤ n
    · right
      refine ⟨by linarith [hscale hG₀ h hΛ], ?_⟩
      change (2^24 * Real.sqrt 2) * (n : ℝ) * Λ ^ 2 < (L : ℝ)^3
      have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ = (2^24 * Real.sqrt 2) * z^3 := by rw [hzpow]; ring
        _ < (384 * z)^3 := by
          rw [mul_pow]
          exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow 3
    · left
      exact_mod_cast (show (n : ℝ) < L by
        have h' := hscale (Nat.cast_nonneg n) le_rfl ((le_of_not_ge h).trans hΛ)
        linarith)
  refine ⟨2 * L, ?_, erdos709_matching hG hL⟩
  change ((2 * L : ℕ) : ℝ) ≤ 2^10 * z
  push_cast
  norm_num
  linarith

/-- Distinct multiples in the half-open interval with the stated real endpoint. -/
theorem erdos709_distinct_multiples {n : ℕ} {G : ℝ} (hG : GCDSumBound n G)
    {A : Finset ℕ} (hcard : A.card = n) (hA : ∀ a ∈ A, 2 ≤ a) (X : ℤ) :
    ∃ f : ℕ → ℤ, Set.InjOn f A ∧ ∀ a ∈ A, (a : ℤ) ∣ f a ∧ X ≤ f a ∧
      (f a : ℝ) < (X : ℝ) + 2^10 * ((n : ℝ) * gcdLambda n G ^ 2) ^ (1 / 3 : ℝ) *
        ((A.sup id : ℕ) : ℝ) := by
  obtain ⟨k, hk, hmatch⟩ := erdos709_upper_bound hG
  obtain ⟨f, hf, hm⟩ := hmatch A hcard hA X
  refine ⟨f, hf, fun a ha => ?_⟩
  obtain ⟨hlo, hhi, hd⟩ := hm a ha
  have hhi' : (f a : ℝ) < (X : ℝ) + (k : ℝ) * ((A.sup id : ℕ) : ℝ) := by
    exact_mod_cast hhi
  exact ⟨hd, hlo, hhi'.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)) _)⟩

end Erdos709

#print axioms Erdos709.gcd_spectral_bound
#print axioms Erdos709.rich_residue_energy_bound
#print axioms Erdos709.midpoint_band_bound
#print axioms Erdos709.erdos709_upper_bound
#print axioms Erdos709.erdos709_distinct_multiples
