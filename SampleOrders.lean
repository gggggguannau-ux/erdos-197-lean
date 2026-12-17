import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Statement

/-! ## Circle Powers -/

noncomputable section
namespace Erdos197.Sampling

/-- Distance of the j-th power of a unit complex number from 1. -/
def gap (z : ℂ) (j : ℕ) : ℝ := ‖z ^ j - 1‖

variable {z : ℂ}

theorem gap_nonneg (z : ℂ) (j : ℕ) : 0 ≤ gap z j := norm_nonneg _

theorem gap_shift (hz : ‖z‖ = 1) (i j : ℕ) :
    ‖z ^ (i+j) - z ^ i‖ = gap z j := by
  rw [pow_add, ← mul_sub_one, norm_mul, norm_pow, hz, one_pow, one_mul]
  rfl

theorem gap_difference (hz : ‖z‖ = 1) (i j : ℕ) :
    gap z j ≤ gap z (i+j) + gap z i := by
  rw [← gap_shift hz i j]
  simpa only [gap, norm_sub_rev (1 : ℂ) (z^i)] using norm_sub_le_norm_sub_add_norm_sub
    (z ^ (i+j)) 1 (z ^ i)

theorem gap_add (hz : ‖z‖ = 1) (i j : ℕ) :
    gap z (i+j) ≤ gap z i + gap z j := by
  rw [add_comm (gap z i), ← gap_shift hz i j]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem gap_mul (hz : ‖z‖ = 1) (i j : ℕ) :
    gap z (i*j) ≤ (j : ℝ) * gap z i := by
  induction j with
  | zero => simp [gap]
  | succ j ih =>
    rw [Nat.mul_succ, Nat.cast_succ]
    exact (gap_add hz _ _).trans (by linarith)

/-- A quadratic bound for the error in the linear approximation to u^n. -/
private theorem linear_error (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(z ^ n - 1) - (n : ℂ) * (z - 1)‖ ≤ ((n : ℝ) * ‖z - 1‖) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    have id : z^(n+1) - 1 - ((n : ℂ) + 1) * (z-1) =
        (z^n - 1 - (n : ℂ) * (z-1)) + (z^n - 1) * (z-1) := by ring
    rw [id]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have h := gap_mul hz 1 n
    simp only [Nat.one_mul, gap, pow_one] at h
    have h1 := mul_le_mul_of_nonneg_right h (norm_nonneg (z-1))
    have h2 : 0 ≤ (n : ℝ) * ‖z - 1‖ ^ 2 := by positivity
    linarith [sq_nonneg ‖z-1‖]

theorem gap_lower (hz : ‖z‖ = 1) (i j : ℕ)
    (h : (j : ℝ) * gap z i ≤ 1 / 2) :
    (j : ℝ) * gap z i / 2 ≤ gap z (i*j) := by
  have hu : ‖z ^ i‖ = 1 := by rw [norm_pow, hz, one_pow]
  have ht := norm_sub_norm_le ((j : ℂ) * (z^i - 1)) ((z^i)^j - 1)
  rw [norm_sub_rev ((j : ℂ) * (z^i - 1)), norm_mul, Complex.norm_natCast] at ht
  have he := ht.trans (linear_error hu j)
  have h0 : 0 ≤ (j : ℝ) * gap z i := mul_nonneg (by positivity) (gap_nonneg _ _)
  have ht' := mul_le_mul_of_nonneg_left h h0
  unfold gap at ht' ⊢
  rw [pow_mul]
  linarith

end Erdos197.Sampling

end

/-! ## Returns -/

section
namespace Erdos197.Sampling
variable {z : ℂ}

/-- Two sufficiently good coprime returns control the entire frequency
on a bounded interval. Use Chinese remainders to control coefficients. -/
theorem two_returns (hz : ‖z‖ = 1) {l D M : ℕ} (hl : 0 < l) (hd : 0 < D)
    (hdm : D ≤ M) (co : Nat.Coprime l D) (j : ℕ) (hj : j ≤ M) :
    gap z j ≤ (l : ℝ) * gap z D + 2 * M * gap z l := by
  let k := (Nat.chineseRemainder co j 0).val
  have cap : k < l * D := Nat.chineseRemainder_lt_mul co j 0 hl.ne' hd.ne'
  have r : k % l = j % l := (Nat.chineseRemainder co j 0).property.1
  have d : D ∣ k := Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder co j 0).property.2
  have hu : k / D < l := (Nat.div_lt_iff_lt_mul hd).mpr cap
  have hv : k / l < D := (Nat.div_lt_iff_lt_mul hl).mpr (by rwa [mul_comm])
  have ht : j / l ≤ M := (Nat.div_le_self _ _).trans hj
  have gk : gap z k ≤ (l : ℝ) * gap z D := by
    have h := gap_mul hz D (k / D)
    rw [Nat.mul_div_cancel' d] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hu.le) (gap_nonneg _ _))
  have gr := gap_difference hz (l * (k/l)) (k%l)
  rw [Nat.div_add_mod, r] at gr
  have gb : gap z (l * (k/l)) ≤ (M : ℝ) * gap z l :=
    (gap_mul hz _ _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hv.le.trans hdm) (gap_nonneg _ _))
  have gc : gap z (l * (j/l)) ≤ (M : ℝ) * gap z l :=
    (gap_mul hz _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (gap_nonneg _ _))
  have gj := gap_add hz (l * (j/l)) (j%l)
  rw [Nat.div_add_mod] at gj
  linarith

/-- If a return is small but not negligible, pass to a multiple with
a controlled gap. The first R multiples of the new gap cannot be small. -/
theorem separated_stride (hz : ‖z‖ = 1) {l R : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (small : (R : ℝ) * (10 * δ) ≤ 1 / 2)
    (pos : 0 < gap z l) (cap : gap z l ≤ 2 * δ) :
    ∃ k : ℕ, (k : ℝ) * gap z l ≤ 10 * δ ∧
      ∀ j : ℕ, 0 < j → j ≤ R → 2 * δ < gap z (l * (k*j)) := by
  let k := ⌈(8 * δ) / gap z l⌉₊
  have lower : 8 * δ ≤ (k : ℝ) * gap z l :=
    (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have upper : (k : ℝ) * gap z l ≤ 10 * δ := by
    have eq : (k : ℝ) < 8 * δ / gap z l + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh : (k : ℝ) - 1 < 8 * δ / gap z l := by linarith
    have := (lt_div_iff₀ pos).mp hh
    linarith
  refine ⟨k, upper, ?_⟩
  intro j hj hr
  have lb := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ j by exact_mod_cast hj)
    (show 0 ≤ (k : ℝ) * gap z l by positivity)
  have ub := mul_le_mul (show (j : ℝ) ≤ R by exact_mod_cast hr) upper
    (show 0 ≤ (k : ℝ) * gap z l by positivity) (by positivity)
  have size : ((k * j : ℕ) : ℝ) * gap z l ≤ 1 / 2 := by
    rw [Nat.cast_mul]
    linarith
  have far := gap_lower hz l (k*j) size
  rw [Nat.cast_mul] at far
  linarith

end Erdos197.Sampling

end

/-! ## Rare -/

section
namespace Erdos197.Sampling
open Finset

theorem count_by_shifts (S : Finset ℕ) (H R s : ℕ) (h : ∀ i ∈ S, i < H)
    (size : s * R ≤ H)
    (apart : ∀ i ∈ S, ∀ j : ℕ, 0 < j → j ≤ R → i + s*j ∉ S) :
    S.card * R ≤ 2 * H := by
  have bound : (S ×ˢ range R).card ≤ (range (2*H)).card := by
    apply card_le_card_of_injOn (fun x ↦ x.1 + s * x.2)
    · rintro ⟨i,j⟩ hij
      obtain ⟨hi, hj⟩ := mem_product.mp hij
      have hx := h i hi
      have hy := Nat.mul_le_mul_left s (mem_range.mp hj).le
      apply mem_range.mpr
      dsimp at hy ⊢
      omega
    · rintro ⟨i,j⟩ hij ⟨a,b⟩ hab eq
      obtain ⟨hi, hj⟩ := mem_product.mp hij
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      have hj' := mem_range.mp hj
      have hb' := mem_range.mp hb
      dsimp at eq hj' hb'
      rcases lt_trichotomy j b with lt | same | gt
      · have e : a + s * (b-j) = i := by rw [Nat.mul_sub]; have := Nat.mul_le_mul_left s lt.le; omega
        exact (apart a ha (b-j) (by omega) (by omega) (by rw [e]; exact hi)).elim
      · subst b
        exact Prod.ext (by dsimp; omega) rfl
      · have e : i + s * (j-b) = a := by rw [Nat.mul_sub]; have := Nat.mul_le_mul_left s gt.le; omega
        exact (apart i hi (j-b) (by omega) (by omega) (by rw [e]; exact ha)).elim
  simpa only [card_product, card_range] using bound

def stride (Q A i : ℕ) := 1 + Q * (A + i)

theorem stride_add (Q A i j : ℕ) : stride Q A (i+j) = stride Q A i + Q*j := by
  unfold stride
  rw [← Nat.add_assoc A, Nat.mul_add, Nat.add_assoc]

/-- A uniform return estimate for the finite sampling argument. H indexes
possible strides, M bounds their size and U bounds M/H. The coprimality
condition only concerns small gaps between indices. -/
theorem rare_returns {z : ℂ} (hz : ‖z‖ = 1) {Q A H R M U : ℕ}
    (hQ : 0 < Q) (hR : 0 < R) (hH : R ≤ H) (hM : M ≤ U * H)
    (step : ∀ i < H, stride Q A i ≤ M)
    (coprime : ∀ g : ℕ, 0 < g → g ≤ R → g ∣ Q)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (small : (R : ℝ) * (10 * δ) ≤ 1 / 2)
    (small' : ((Q : ℝ) * R) * δ ≤ ρ)
    (small'' : 20 * δ * U * R * R ≤ ρ)
    (witness : ∃ t ≤ M, 2 * ρ < gap z t)
    (S : Finset ℕ) (h : ∀ i ∈ S, i < H ∧ gap z (stride Q A i) ≤ δ) :
    S.card * R ≤ 2 * H := by
  have inside (i) (hi : i ∈ S) := (h i hi).1
  have close (i) (hi : i ∈ S) (j) (hj : i+j ∈ S) : gap z (Q*j) ≤ 2 * δ := by
    have e := gap_difference hz (stride Q A i) (Q*j)
    rw [← stride_add] at e
    linarith [(h i hi).2, (h _ hj).2]
  by_cases near : ∃ i ∈ S, ∃ g : ℕ, 0 < g ∧ g ≤ R ∧ i+g ∈ S
  · obtain ⟨i, hi, g, hg, hr, hi'⟩ := near
    let l := Q*g
    let D := stride Q A i
    have hl : 0 < l := Nat.mul_pos hQ hg
    have hd : 0 < D := Nat.add_pos_left (by decide) _
    have coQ : Nat.Coprime Q D := by
      rw [show D = 1 + Q * (A + i) by rfl, Nat.coprime_add_mul_left_right]
      exact Nat.coprime_one_right _
    have co : Nat.Coprime l D := coQ.mul_left (coQ.of_dvd_left (coprime g hg hr))
    obtain ⟨t, ht, ht'⟩ := witness
    have ret := two_returns hz hl hd (step i (inside i hi)) co t ht
    have g1 : (l : ℝ) * gap z D ≤ ρ := by
      have le : (l : ℝ) ≤ (Q : ℝ) * R := by exact_mod_cast Nat.mul_le_mul_left Q hr
      exact (mul_le_mul le (h i hi).2 (gap_nonneg _ _) (by positivity)).trans small'
    have g2 : ρ < 2 * (M : ℝ) * gap z l := by linarith
    have gp : 0 < gap z l := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2*M by positivity) hn
      linarith
    obtain ⟨k, ku, sep⟩ := separated_stride hz hδ small gp (close i hi g hi')
    have size : g*k*R ≤ H := by
      have e1 := mul_le_mul_of_nonneg_right
        (show (M : ℝ) ≤ (U : ℝ) * H by exact_mod_cast hM) gp.le
      have e2 : ρ ≤ 2 * ((U : ℝ) * H) * gap z l := by linarith
      have e3 := mul_le_mul_of_nonneg_right e2 (show (0 : ℝ) ≤ (R : ℝ)*k*R by positivity)
      have e4 := mul_le_mul_of_nonneg_right ku
        (show (0 : ℝ) ≤ 2 * U * (H : ℝ) * R * R by positivity)
      have e5 := mul_le_mul_of_nonneg_right small'' (Nat.cast_nonneg H)
      have e6 : (R : ℝ)*k*R ≤ H := by
        apply (mul_le_mul_iff_right₀ hρ).mp
        linarith only [e3, e4, e5]
      have e7 : R*k*R ≤ H := by exact_mod_cast e6
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)).trans e7
    apply count_by_shifts S H R (g*k) inside size
    intro a ha j hj hj' he
    have hh := close a ha (g*k*j) he
    simp only [Nat.mul_assoc] at hh
    apply (not_lt_of_ge hh)
    simpa only [l, Nat.mul_assoc] using sep j hj hj'
  · apply count_by_shifts S H R 1 inside (by omega)
    intro i hi j hj hj' he
    rw [Nat.one_mul] at he
    exact near ⟨i, hi, j, hj, hj', he⟩

end Erdos197.Sampling

end

/-! ## Kernel -/

noncomputable section
namespace Erdos197.Sampling
open Finset

def kernel (k : ℕ) (z : ℂ) := (k : ℂ)⁻¹ * ∑ i ∈ range k, z^i

def multiplier (k D : ℕ) (z : ℂ) := kernel k (z^D) * (1 - kernel D z)

variable {z : ℂ} {k : ℕ}

theorem kernel_norm (hk : 0 < k) (hz : ‖z‖ = 1) : ‖kernel k z‖ ≤ 1 := by
  rw [kernel, norm_mul, norm_inv, Complex.norm_natCast]
  have h := norm_sum_le (range k) (fun i ↦ z ^ i)
  simp only [norm_pow, hz, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  apply (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < k)).mpr
  simpa only [mul_one] using h

theorem kernel_return (hk : 0 < k) (hz : ‖z‖ = 1) :
    (k : ℝ) * ‖kernel k z‖ * ‖z-1‖ ≤ 2 := by
  have eq : (k : ℂ) * kernel k z * (z-1) = z^k-1 := by
    rw [kernel, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0), one_mul,
      geom_sum_mul]
  have e := congrArg norm eq
  simp only [norm_mul, Complex.norm_natCast] at e
  rw [e]
  have h := norm_sub_le (z^k) 1
  rw [norm_pow, hz, one_pow, norm_one] at h
  linarith

theorem kernel_close (hk : 0 < k) {b : ℝ} (h : ∀ i < k, gap z i ≤ b) :
    ‖1 - kernel k z‖ ≤ b := by
  have eq : kernel k z - 1 = (k : ℂ)⁻¹ * ∑ i ∈ range k, (z^i - 1) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, mul_sub,
      inv_mul_cancel₀ (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0)]
    rfl
  rw [norm_sub_rev, eq, norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < k)).mpr
  apply (norm_sum_le _ _).trans
  have hh : ∑ i ∈ range k, ‖z^i - 1‖ ≤ ∑ _i ∈ range k, b :=
    sum_le_sum (fun i hi ↦ h i (mem_range.mp hi))
  simpa only [sum_const, card_range, nsmul_eq_mul] using hh

theorem multiplier_norm (hk : 0 < k) {D : ℕ} (hd : 0 < D) (hz : ‖z‖ = 1) :
    ‖multiplier k D z‖ ≤ 2 := by
  have e : ‖z^D‖ = 1 := by rw [norm_pow, hz, one_pow]
  rw [multiplier, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (kernel_norm hk e)).trans
  have h := norm_sub_le (1 : ℂ) (kernel D z)
  rw [norm_one] at h
  linarith [kernel_norm hd hz]

theorem multiplier_away (hk : 0 < k) {D : ℕ} (hd : 0 < D) (hz : ‖z‖ = 1)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (big : 2 ≤ (k : ℝ) * ρ * δ) (away : δ < gap z D) :
    ‖multiplier k D z‖ ≤ 2 * ρ := by
  have e : ‖z^D‖ = 1 := by rw [norm_pow, hz, one_pow]
  have h : ‖kernel k (z^D)‖ ≤ ρ := by
    by_contra! he
    have h1 := mul_lt_mul_of_pos_left he (show (0 : ℝ) < k by positivity)
    have h2 := mul_lt_mul_of_pos_right h1 hδ
    have h3 := mul_le_mul_of_nonneg_left away.le
      (show 0 ≤ (k : ℝ) * ‖kernel k (z^D)‖ by positivity)
    unfold gap at h3
    linarith [kernel_return hk e]
  have h' : ‖1 - kernel D z‖ ≤ 2 := by
    have u := norm_sub_le (1 : ℂ) (kernel D z)
    rw [norm_one] at u
    linarith [kernel_norm hd hz]
  rw [multiplier, norm_mul, mul_comm 2]
  exact mul_le_mul h h' (norm_nonneg _) hρ.le

end Erdos197.Sampling

end

/-! ## Fourier -/

noncomputable section
namespace Erdos197.Sampling
open Finset ZMod
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

theorem parseval (f : ZMod N → ℂ) :
    ∑ t : ZMod N, ‖dft f t‖ ^ 2 = (N : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have inner (x : ZMod N) :
      ∑ t : ZMod N, stdAddChar (-(x * t)) * conj (dft f t) =
        (N : ℂ) * conj (f x) := by
    have a := congrFun (dft_dft f) (-x)
    simp only [neg_neg, smul_eq_mul] at a
    rw [dft_apply] at a
    have e := congrArg (starRingEnd ℂ) a
    simp only [map_sum, smul_eq_mul, map_mul, map_natCast, mul_neg, neg_neg] at e
    simpa only [mul_comm x, AddChar.map_neg_eq_conj] using e
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj']
  calc
    _ = ∑ t : ZMod N, ∑ x : ZMod N,
        f x * (stdAddChar (-(x*t)) * conj (dft f t)) := by
      apply sum_congr rfl
      intro t _
      conv_lhs => lhs; rw [dft_apply]
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [smul_eq_mul]
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum, inner]
      ring

def translate (j : ℕ) (f : ZMod N → ℂ) : ZMod N → ℂ := fun x ↦ f (x + (j : ZMod N))

theorem dft_translate (j : ℕ) (f : ZMod N → ℂ) (t : ZMod N) :
    dft (translate j f) t = stdAddChar t ^ j * dft f t := by
  simp only [dft_apply, translate, smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.addRight (j : ZMod N))
    (fun x ↦ stdAddChar (-(x*t)) * f x), mul_sum]
  apply sum_congr rfl
  intro x _
  change stdAddChar (-(x*t)) * f (x+(j : ZMod N)) =
    stdAddChar t ^ j * (stdAddChar (-((x+(j : ZMod N))*t)) * f (x+(j : ZMod N)))
  rw [← mul_assoc, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul,
    show (j : ZMod N) * t + -((x+(j : ZMod N))*t) = -(x*t) by ring]

def avg (k D : ℕ) (f : ZMod N → ℂ) : ZMod N → ℂ :=
  (k : ℂ)⁻¹ • ∑ i ∈ range k, translate (D*i) f

def discrepancy (k D : ℕ) (f : ZMod N → ℂ) := avg k D (f - avg D 1 f)

theorem dft_avg (k D : ℕ) (f : ZMod N → ℂ) (t : ZMod N) :
    dft (avg k D f) t = kernel k (stdAddChar t ^ D) * dft f t := by
  simp only [avg, _root_.map_smul, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, dft_translate,
    kernel, pow_mul, ← sum_mul, mul_assoc]

theorem dft_discrepancy (k D : ℕ) (f : ZMod N → ℂ) (t : ZMod N) :
    dft (discrepancy k D f) t = multiplier k D (stdAddChar t) * dft f t := by
  rw [discrepancy, dft_avg, map_sub, Pi.sub_apply, dft_avg, pow_one, multiplier]
  ring

theorem energy (f : ZMod N → ℂ) {k H : ℕ} (D : ℕ → ℕ) {B : ℝ}
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ∑ i ∈ range H, ‖multiplier k (D i) z‖ ^ 2 ≤ B) :
    ∑ i ∈ range H, ∑ x, ‖discrepancy k (D i) f x‖ ^ 2 ≤ B * ∑ x, ‖f x‖ ^ 2 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply (mul_le_mul_iff_right₀ n0).mp
  rw [mul_sum, mul_left_comm (N : ℝ) B, ← parseval]
  simp_rw [← parseval, dft_discrepancy, norm_mul, mul_pow]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro t _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (bound _ (AddChar.norm_apply _ _)) (sq_nonneg _)

end Erdos197.Sampling

end

/-! ## Averages -/

noncomputable section
namespace Erdos197.Sampling
open Finset

variable {N : ℕ}

theorem sum_blocks (g : ℕ → ℂ) (k D : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range D, g (D*i+j) = ∑ x ∈ range (D*k), g x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

theorem avg_apply (k D : ℕ) (f : ZMod N → ℂ) (x : ℕ) :
    avg k D f (x : ZMod N) = (k : ℂ)⁻¹ * ∑ i ∈ range k, f (↑(x + D*i) : ZMod N) := by
  simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, translate, Nat.cast_add]

theorem discrepancy_apply (k D : ℕ) (f : ZMod N → ℂ) (x : ℕ) :
    discrepancy k D f (x : ZMod N) =
      avg k D f (x : ZMod N) - avg (D*k) 1 f (x : ZMod N) := by
  have h (i : ℕ) : avg D 1 f (↑(x + D*i) : ZMod N) =
      (D : ℂ)⁻¹ * ∑ j ∈ range D, f (↑(x + (D*i + j)) : ZMod N) := by
    rw [avg_apply]
    simp only [Nat.one_mul, Nat.add_assoc]
  rw [discrepancy, avg_apply, avg_apply, avg_apply]
  simp only [Pi.sub_apply, h, sum_sub_distrib, ← mul_sum, Nat.one_mul]
  rw [sum_blocks (fun j ↦ f (↑(x+j) : ZMod N)) k D, Nat.cast_mul, mul_inv_rev, mul_sub,
    mul_assoc]

variable [NeZero N]

def mark (N : ℕ) [NeZero N] (S : Finset ℕ) (x : ZMod N) : ℂ :=
  if x.val ∈ S then 1 else 0

def hits (S : Finset ℕ) (x D k : ℕ) :=
  ((range k).filter fun i ↦ x + D*i ∈ S).card

theorem mark_norm (S : Finset ℕ) : ∑ x, ‖mark N S x‖ ^ 2 ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ _x : ZMod N, (1 : ℝ) := by
      apply sum_le_sum
      intro x _
      unfold mark
      split <;> simp
    _ = _ := by simp [ZMod.card]

theorem avg_mark (S : Finset ℕ) (x D k : ℕ) (hd : 0 < D) (fit : x + D*k ≤ N) :
    avg k D (mark N S) (x : ZMod N) = (k : ℂ)⁻¹ * (hits S x D k : ℂ) := by
  rw [avg_apply]
  congr 1
  have e : (hits S x D k : ℂ) =
      ∑ i ∈ range k, if x+D*i ∈ S then (1 : ℂ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [e]
  apply sum_congr rfl
  intro i hi
  have lt : x + D*i < N := by
    have := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hd
    omega
  simp only [mark, ZMod.val_natCast, Nat.mod_eq_of_lt lt]

theorem discrepancy_mark (S : Finset ℕ) (x D k : ℕ) (hd : 0 < D) (fit : x + D*k ≤ N) :
    ‖discrepancy k D (mark N S) (x : ZMod N)‖ =
      |(hits S x D k : ℝ) / k - (hits S x 1 (D*k) : ℝ) / (D*k : ℕ)| := by
  rw [discrepancy_apply, avg_mark S x D k hd fit,
    avg_mark S x 1 (D*k) (by decide) (by simpa only [Nat.one_mul] using fit)]
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_inv_mul]

end Erdos197.Sampling

end

/-! ## Energy -/

section
namespace Erdos197.Sampling
open Finset

/-- A completely finite version of the mean-square multiplier estimate.
R controls the number of disjoint translates of the exceptional indices. -/
theorem multiplier_energy {Q A H R M U k : ℕ}
    (hQ : 0 < Q) (hR : 0 < R) (hH : R ≤ H) (hM : M ≤ U * H) (hk : 0 < k)
    (step : ∀ i < H, stride Q A i ≤ M)
    (coprime : ∀ g : ℕ, 0 < g → g ≤ R → g ∣ Q)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (small : (R : ℝ) * (10 * δ) ≤ 1 / 2)
    (small' : ((Q : ℝ) * R) * δ ≤ ρ)
    (small'' : 20 * δ * U * R * R ≤ ρ)
    (big : 2 ≤ (k : ℝ) * ρ * δ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ i ∈ range H, ‖multiplier k (stride Q A i) z‖ ^ 2 ≤
      (H : ℝ) * ((2 * ρ)^2 + 8 / R) := by
  classical
  let bad (i : ℕ) := gap z (stride Q A i) ≤ δ
  have pos (i : ℕ) : 0 < stride Q A i := Nat.add_pos_left (by decide) _
  by_cases ex : ∃ t ≤ M, 2 * ρ < gap z t
  · let S := (range H).filter bad
    have hs : S.card * R ≤ 2 * H := by
      apply rare_returns hz hQ hR hH hM step coprime hδ hρ small small' small'' ex
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact ⟨mem_range.mp hi, he⟩
    have err : (S.card : ℝ) * 4 ≤ (H : ℝ) * (8 / R) := by
      have hh : (S.card : ℝ) * R ≤ 2 * H := by exact_mod_cast hs
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    have h1 : ∑ i ∈ range H, ‖multiplier k (stride Q A i) z‖ ^ 2 ≤
        ∑ i ∈ range H, ((2 * ρ)^2 + if bad i then (4 : ℝ) else 0) := by
      apply sum_le_sum
      intro i _
      split
      · have hn := multiplier_norm hk (pos i) hz
        nlinarith [norm_nonneg (multiplier k (stride Q A i) z), sq_nonneg ρ]
      · rename_i good
        have g := multiplier_away hk (pos i) hz hδ hρ big (lt_of_not_ge good)
        nlinarith [norm_nonneg (multiplier k (stride Q A i) z)]
    apply h1.trans
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range, nsmul_eq_mul,
      nsmul_eq_mul, mul_add]
    exact add_le_add le_rfl err
  · have h2 : ∑ i ∈ range H, ‖multiplier k (stride Q A i) z‖ ^ 2 ≤
        ∑ _i ∈ range H, (2 * ρ)^2 := by
      apply sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ (norm_nonneg _)
      have e : ‖z ^ stride Q A i‖ = 1 := by rw [norm_pow, hz, one_pow]
      rw [multiplier, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (kernel_norm hk e)).trans
      apply kernel_close (pos i)
      intro j hj
      exact le_of_not_gt fun gt ↦ ex ⟨j, hj.le.trans (step i (mem_range.mp hi)), gt⟩
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    apply h2.trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end Erdos197.Sampling

end

/-! ## Bad Sample -/

noncomputable section
namespace Erdos197.Sampling
open Finset

theorem window_hits (S : Finset ℕ) {N : ℕ} (sub : S ⊆ range N)
    {x L : ℕ} (fit : x + L ≤ N) :
    S.card ≤ hits S x 1 L + (N - L) := by
  let W := (range L).image (fun j ↦ x+j)
  have hw : W ⊆ range N := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have := mem_range.mp hj
    exact mem_range.mpr (by omega)
  have cw : W.card = L := by
    unfold W
    rw [card_image_of_injective _ (fun i j e ↦ Nat.add_left_cancel e), card_range]
  have hi : (S ∩ W).card ≤ hits S x 1 L := by
    apply card_le_card_of_injOn (fun i ↦ i-x)
    · intro i hi
      obtain ⟨hS, hw'⟩ := mem_inter.mp hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hw'
      apply mem_filter.mpr
      simpa only [Nat.add_sub_cancel_left, Nat.one_mul] using And.intro hj hS
    · intro i hi j hj he
      obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_inter.mp hi).2
      obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_inter.mp hj).2
      dsimp at he
      omega
  have hh := card_union_add_card_inter S W
  have hu : (S ∪ W).card ≤ N := by simpa using card_le_card (union_subset sub hw)
  omega

theorem bad_sample_gap {N : ℕ} [NeZero N] {B k P D x : ℕ} (S : Finset ℕ)
    (sub : S ⊆ range N) (many : 8*P ≤ S.card)
    (hb : 0 < B) (hd : 0 < D) (hk : 0 < k)
    (scale : N ≤ (B+1)*P) (cover : N ≤ D*k + 4*P) (fit : x + D*k ≤ N)
    (few : B * hits S x D k ≤ k) :
    1 ≤ (B : ℝ)^2 * ‖discrepancy k D (mark N S) (x : ZMod N)‖^2 := by
  rw [discrepancy_mark S x D k hd fit]
  have w := window_hits S sub fit
  have low : 4*P ≤ hits S x 1 (D*k) := by omega
  have less : P ≤ B*P := Nat.le_mul_of_pos_left P hb
  have a : 2 * (D*k) ≤ B * hits S x 1 (D*k) := by
    have := Nat.mul_le_mul_left B low
    rw [Nat.add_mul, Nat.one_mul] at scale
    rw [Nat.mul_left_comm B 4] at this
    omega
  have h1 : (B : ℝ) * ((hits S x D k : ℝ) / k) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast few
  have h2 : 2 ≤ (B : ℝ) * ((hits S x 1 (D*k) : ℝ) / (D*k : ℕ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast a
  rw [sq_abs, ← mul_pow]
  nlinarith [sq_nonneg ((B : ℝ) *
    ((hits S x D k : ℝ) / k - (hits S x 1 (D*k) : ℝ) / (D*k : ℕ)) + 1)]

end Erdos197.Sampling

end

/-! ## Count -/

section
namespace Erdos197.Sampling
open Finset

/-- Each possible starting point has a distinct cyclic image for its own
stride. Bound all bad starts by the total discrepancy energy. -/
theorem bad_count {N : ℕ} [NeZero N] {B k P H : ℕ}
    (S : Finset ℕ) (D offset : ℕ → ℕ)
    (sub : S ⊆ range N) (many : 8*P ≤ S.card)
    (hb : 0 < B) (hk : 0 < k) (scale : N ≤ (B+1)*P)
    (hd : ∀ i < H, 0 < D i)
    (cover : ∀ i < H, N ≤ D i*k + 4*P)
    (fit : ∀ i < H, P + offset i + D i*k ≤ N)
    {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ∑ i ∈ range H, ‖multiplier k (D i) z‖^2 ≤ C)
    (tolerance : 16 * (B : ℝ)^2 * C * N ≤ (H : ℝ) * P) :
    16 * (((range H) ×ˢ (range P)).filter fun a ↦
      B * hits S (a.2 + offset a.1) (D a.1) k ≤ k).card ≤ H * P := by
  let X := ((range H) ×ˢ (range P)).filter fun a ↦
    B * hits S (a.2 + offset a.1) (D a.1) k ≤ k
  let f := mark N S
  let F (a : ℕ × ZMod N) := ‖discrepancy k (D a.1) f a.2‖^2
  let liftStart (a : ℕ × ℕ) : ℕ × ZMod N := (a.1, ↑(a.2 + offset a.1))
  have get {i y : ℕ} (h : (i,y) ∈ X) :
      i < H ∧ y < P ∧ y + offset i < N ∧ y + offset i + D i * k ≤ N := by
    obtain ⟨hm, _⟩ := mem_filter.mp h
    obtain ⟨hi, hy⟩ := mem_product.mp hm
    have ih : i < H := mem_range.mp hi
    have yh : y < P := mem_range.mp hy
    have := fit i ih
    omega
  have inj : Set.InjOn liftStart ↑X := by
    rintro ⟨i,y⟩ ha ⟨j,x⟩ hb' e
    have hij : i = j := congrArg Prod.fst e
    subst j
    have eq : (↑(y + offset i) : ZMod N) = ↑(x + offset i) := congrArg Prod.snd e
    have ev := congrArg ZMod.val eq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (get ha).2.2.1,
      Nat.mod_eq_of_lt (get hb').2.2.1] at ev
    exact Prod.ext rfl (Nat.add_right_cancel ev)
  have sub' : X.image liftStart ⊆ range H ×ˢ (univ : Finset (ZMod N)) := by
    intro a ha
    obtain ⟨⟨i,y⟩, hy, rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_range.mpr (get hy).1, mem_univ _⟩
  have agg : (X.card : ℝ) ≤ (B : ℝ)^2 * (C * N) := by
    calc
      _ = ∑ _a ∈ X, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ X, (B : ℝ)^2 * F (liftStart a) := by
        apply sum_le_sum
        rintro ⟨i,y⟩ ha
        obtain ⟨hi, _, _, ok⟩ := get ha
        exact bad_sample_gap S sub many hb (hd i hi) hk scale (cover i hi) ok (mem_filter.mp ha).2
      _ = (B : ℝ)^2 * ∑ a ∈ X.image liftStart, F a := by
        rw [sum_image inj, mul_sum]
      _ ≤ (B : ℝ)^2 * ∑ a ∈ range H ×ˢ (univ : Finset (ZMod N)), F a := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact sum_le_sum_of_subset_of_nonneg sub' (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ _ := by
        rw [sum_product]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (energy f D bound).trans (mul_le_mul_of_nonneg_left (mark_norm S) hc)
  have out : 16 * (X.card : ℝ) ≤ (H : ℝ)*P := by linarith
  exact_mod_cast out

end Erdos197.Sampling

end

/-! ## Parity -/

section
namespace Erdos197

/-- A total order on an initial interval satisfying the midpoint rule.
Ranks need not be contiguous. -/
structure Segment (p : ℕ → ℕ) (N : ℕ) : Prop where
  inj : ∀ {x y}, x < N → y < N → p x = p y → x = y
  flip : ∀ {x z y}, x < N → z < N → y < N → x + y = 2 * z → (p x < p z ↔ p y < p z)

namespace Segment
variable {p : ℕ → ℕ} {N : ℕ} (w : Segment p N)
include w

theorem turn {x z y : ℕ} (hx : x < N) (hz : z < N) (hy : y < N) (eq : x + y = 2 * z) :
    p z < p x ↔ p z < p y := by
  have h := w.flip hx hz hy eq
  by_cases e : x = z
  · have e' : y = z := by omega
    rw [e, e']
  · have e1 : p x ≠ p z := fun he ↦ e (w.inj hx hz he)
    have e2 : p y ≠ p z := fun he ↦ e (by have := w.inj hy hz he; omega)
    omega

theorem parallel (x d k : ℕ) (h : x + 2 * k * d + d < N) :
    p x < p (x + d) ↔ p (x + 2 * k * d) < p (x + 2 * k * d + d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_mul] at h ⊢
    apply (ih (by omega)).trans
    apply (w.flip (y := x + (2 * k * d + 2 * d)) (by omega) (by omega) (by omega)
      (by omega)).trans
    exact w.turn (by omega) (by omega) (by omega) (by omega)

/-- Sharma's odd-step comparison, proved by sliding the two outer
endpoints inwards. The intervening step-2 edges have the same orientation. -/
theorem odd_step (x d k : ℕ) (h : x + 2 * ((2 * k + 1) * d) < N) :
    p x < p (x + (2 * k + 1) * d) ↔ p x < p (x + d) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let b := x + 2 * d
    let z := x + (2 * k.succ + 1) * d
    let y := x + 2 * ((2 * k.succ + 1) * d)
    let c := b + 2 * ((2 * k + 1) * d)
    have hn : y < N := h
    have e1 : z = b + (2 * k + 1) * d := by
      dsimp [z, b]
      simp only [Nat.mul_succ, Nat.add_mul]
      omega
    have e2 : c = x + 2 * (k + 1) * (2 * d) := by
      dsimp [c, b]
      simp only [Nat.mul_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm k 2]
      omega
    have e3 : y = c + 2 * d := by
      dsimp [y, c, b]
      simp only [Nat.mul_succ, Nat.add_mul]
      omega
    have e4 : x + y = 2 * z := by dsimp [y, z]; omega
    have e5 : b + c = 2 * z := by dsimp [c]; omega
    have e6 : b = x + 2 * d := rfl
    have ha := w.flip (x := x) (y := y) (z := z) (by omega) (by omega) hn e4
    have hb := w.flip (x := b) (y := c) (z := z) (by omega) (by omega) (by omega) e5
    have hc : p x < p b ↔ p c < p y := by
      rw [e3, e2, e6]
      exact w.parallel _ _ _ (by omega)
    have inner : p b < p z ↔ p b < p (b + d) := by
      rw [e1]
      exact ih b (by change c < N; omega)
    have outer : p x < p (x + d) ↔ p b < p (b + d) := by
      have := w.parallel x d 1 (by simp only [Nat.mul_one]; omega)
      simpa only [Nat.mul_one, e6] using this
    change p x < p z ↔ _
    omega

theorem opposite (x k : ℕ) (h : x + (2 * k + 1) < N)
    (ext : x + 2 * (2 * k + 1) < N ∨ 2 * k + 1 ≤ x) :
    p x < p (x + (2 * k + 1)) ↔ p x < p (x + 1) := by
  rcases ext with hr | hl
  · simpa only [Nat.mul_one] using w.odd_step x 1 k (by simpa only [Nat.mul_one])
  · let a := x - (2 * k + 1)
    have ea : a + (2 * k + 1) = x := Nat.sub_add_cancel hl
    have hm := w.turn (x := a) (z := x) (y := x + (2 * k + 1))
      (by omega) (by omega) h (by omega)
    have ho := w.odd_step a 1 k (by simp only [Nat.mul_one]; omega)
    simp only [Nat.mul_one, ea] at ho
    have hp := w.parallel a 1 k (by simp only [Nat.mul_one]; omega)
    simp only [Nat.mul_one, show a + 2 * k = x - 1 by omega,
      show x - 1 + 1 = x by omega] at hp
    have he := w.flip (x := x - 1) (z := x) (y := x + 1)
      (by omega) (by omega) (by omega) (by omega)
    have hx : p a ≠ p x := fun e ↦ by
      have := w.inj (x := a) (y := x) (by omega) (by omega) e
      omega
    have hx' : p (x+1) ≠ p x := fun e ↦ by
      have := w.inj (x := x+1) (y := x) (by omega) (by omega) e
      omega
    omega

end Segment
end Erdos197

end

/-! ## Packing -/

section
namespace Erdos197.Segment
open Finset
variable {p : ℕ → ℕ} {n : ℕ}

private theorem odd_hit (y d n : ℕ) (hy : y < n) (hd : 0 < d) :
    ∃ k : ℕ, n ≤ y + (2 * k + 1) * d ∧ y + (2 * k + 1) * d < n + 2 * d := by
  have ex : ∃ k : ℕ, n ≤ y + (2 * k + 1) * d := by
    refine ⟨n, ?_⟩
    have := Nat.le_mul_of_pos_right (2 * n + 1) hd
    omega
  let k := Nat.find ex
  refine ⟨k, Nat.find_spec ex, ?_⟩
  by_cases hk : k = 0
  · rw [hk]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    omega
  · have e : k - 1 < Nat.find ex := by change k - 1 < k; omega
    have hl := Nat.find_min ex e
    have eq : (2 * k + 1) * d = (2 * (k - 1) + 1) * d + 2 * d := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega

/-- Two nearby low-half entries must have an earlier high-half witness.
The bound depends on the gap, not on the length of the interval. -/
theorem cross (w : Segment p (2 * n)) {x y d : ℕ}
    (hy : y < n) (hd : 0 < d) (far : 4 * d ≤ y)
    (dist : x + d = y ∨ y + d = x) (early : p x < p y) :
    ∃ z, n ≤ z ∧ z < 2 * n ∧ p z < p y ∧ (x % 2 = y % 2 → z % 2 = y % 2) := by
  have step : p (y + d) < p y := by
    rcases dist with h | h
    · exact (w.flip (x := x) (z := y) (y := y + d) (by omega) (by omega)
        (by omega) (by omega)).mp early
    · exact h.symm ▸ early
  obtain ⟨k, lo, hi⟩ := odd_hit y d n hy hd
  have cap : y + 2 * ((2 * k + 1) * d) < 2 * n := by omega
  have e := w.odd_step y d k cap
  refine ⟨y + (2 * k + 1) * d, lo, by omega, ?_, ?_⟩
  swap
  · intro hxy
    have he : d = 2 * (d / 2) := by omega
    rw [he, Nat.mul_left_comm (2 * k + 1) 2, Nat.add_mul_mod_self_left]
  have eq : p y ≠ p (y + (2 * k + 1) * d) := fun h ↦ by
    have := w.inj (x := y) (y := y + (2 * k + 1) * d) (by omega) (by omega) h
    omega
  omega

/-- If all early entries of one parity lie in the lower half, their
number is sublinear. The free scale D will be taken near the square root. -/
theorem confined (w : Segment p (2 * n)) (r T D : ℕ) (hd : 0 < D)
    (low : ∀ x < 2 * n, x % 2 = r → p x < T → x < n) :
    ((range (2 * n)).filter fun x ↦ x % 2 = r ∧ p x < T).card ≤
      4 * D + (n / D + 1) := by
  let S := (range (2 * n)).filter fun x ↦ x % 2 = r ∧ p x < T
  let A := S.filter fun x ↦ 4 * D ≤ x
  have sm : (S.filter fun x ↦ ¬4 * D ≤ x).card ≤ 4 * D := by
    have sub : (S.filter fun x ↦ ¬4 * D ≤ x) ⊆ range (4 * D) := by
      intro x hx
      exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hx).2)
    simpa using card_le_card sub
  have get {x} (hx : x ∈ A) :
      4 * D ≤ x ∧ x < n ∧ x % 2 = r ∧ p x < T := by
    obtain ⟨hx, hl⟩ := mem_filter.mp hx
    obtain ⟨hx, hr, hp⟩ := mem_filter.mp hx
    exact ⟨hl, low x (mem_range.mp hx) hr hp, hr, hp⟩
  have sep {x y} (hx : x ∈ A) (hy : y ∈ A) (hxy : p x < p y)
      (e : x / D = y / D) : False := by
    obtain ⟨_, hx', hr, _⟩ := get hx
    obtain ⟨far, hy', hs, hp⟩ := get hy
    have ne : x ≠ y := fun h ↦ hxy.ne (congrArg p h)
    have h1 := Nat.mod_add_div x D
    rw [e] at h1
    have h2 := Nat.mod_add_div y D
    have h3 := Nat.mod_lt x hd
    have h4 := Nat.mod_lt y hd
    let d := x - y + (y - x)
    have small : 0 < d ∧ d ≤ D ∧ (x + d = y ∨ y + d = x) := by dsimp [d]; omega
    obtain ⟨z, hz, hz', hp', he⟩ := w.cross hy' small.1 (by omega) small.2.2 hxy
    exact (not_lt_of_ge hz) (low z hz' ((he (hr.trans hs.symm)).trans hs) (hp'.trans hp))
  have big : A.card ≤ (range (n / D + 1)).card := by
    apply card_le_card_of_injOn (fun x ↦ x / D)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (get hx).2.1.le))
    · intro x hx y hy e
      rcases lt_trichotomy (p x) (p y) with he | he | he
      · exact (sep hx hy he e).elim
      · exact w.inj (by have := (get hx).2.1; omega) (by have := (get hy).2.1; omega) he
      · exact (sep hy hx he e.symm).elim
  rw [card_range] at big
  have split : A.card + (S.filter fun x ↦ ¬4 * D ≤ x).card = S.card :=
    card_filter_add_card_filter_not _
  change S.card ≤ _
  omega

end Erdos197.Segment

end

/-! ## Cut -/

section
namespace Erdos197.Segment
open Finset
variable {p : ℕ → ℕ} {n : ℕ}

theorem local_orientation (w : Segment p (2 * n)) (hn : 0 < n) :
    ∃ b : ℕ, b < 2 ∧ ∀ x, x + 1 < 2 * n → (p x < p (x+1) ↔ x % 2 = b) := by
  let b := if p 0 < p 1 then 0 else 1
  refine ⟨b, by unfold b; split <;> decide, ?_⟩
  intro x hx
  by_cases h : x % 2 = 0
  · have e : 0 + 2 * (x / 2) * 1 = x := by rw [Nat.mul_one]; omega
    have he := w.parallel 0 1 (x / 2) (by omega)
    rw [e] at he
    simp only [Nat.zero_add] at he
    unfold b
    split <;> omega
  · have e : 1 + 2 * (x / 2) * 1 = x := by rw [Nat.mul_one]; omega
    have he := w.parallel 1 1 (x / 2) (by omega)
    rw [e] at he
    have hf := w.flip (x := 0) (z := 1) (y := 1+1)
      (by omega) (by omega) (by omega) (by decide)
    have ne : p (1 + 1) ≠ p 1 := fun h' ↦ by
      have := w.inj (x := 1+1) (y := 1) (by omega) (by omega) h'
      omega
    unfold b
    split <;> omega

theorem half_orientation (w : Segment p (2 * n)) (hn : 0 < n) :
    ∃ b : ℕ, b < 2 ∧ ∀ x y, x < 2 * n → y < 2 * n → x % 2 = b → y % 2 ≠ b →
      (x < n ↔ y < n) → p x < p y := by
  obtain ⟨b, hb, loc⟩ := w.local_orientation hn
  have asc (x y : ℕ) (hxy : x < y) (hy : y < 2*n) (he : x%2 ≠ y%2)
      (same : x < n ↔ y < n) : p x < p y ↔ x%2 = b := by
    let k := (y-x)/2
    have e : x + (2*k+1) = y := by unfold k; omega
    have h := w.opposite x k (by omega) (by omega)
    rw [e] at h
    exact h.trans (loc x (by omega))
  refine ⟨b, hb, ?_⟩
  intro x y hx hy ex ey same
  by_cases hxy : x < y
  · exact (asc x y hxy hy (by omega) same).mpr ex
  · have := asc y x (by omega) hx (by omega) same.symm
    have ne : p x ≠ p y := fun h ↦ by have := w.inj hx hy h; omega
    omega

theorem reflect (w : Segment p (2 * n)) :
    Segment (fun x ↦ p (2*n - 1 - x)) (2*n) where
  inj := by
    intro x y hx hy e
    have := w.inj (x := 2*n-1-x) (y := 2*n-1-y) (by omega) (by omega) e
    omega
  flip := by
    intro x z y hx hz hy e
    exact w.flip (x := 2*n-1-x) (z := 2*n-1-z) (y := 2*n-1-y)
      (by omega) (by omega) (by omega) (by omega)

theorem upper_confined (w : Segment p (2 * n)) (r T D : ℕ) (hd : 0 < D)
    (high : ∀ x < 2 * n, x % 2 = r → p x < T → n ≤ x) :
    ((range (2 * n)).filter fun x ↦ x % 2 = r ∧ p x < T).card ≤
      4 * D + (n / D + 1) := by
  by_cases hr : r < 2
  · have inv : ∀ x < 2*n, x%2 = 1-r → p (2*n-1-x) < T → x < n := by
      intro x hx e ht
      have := high (2*n-1-x) (by omega) (by omega) ht
      omega
    apply le_trans _ (w.reflect.confined (1-r) T D hd inv)
    apply card_le_card_of_injOn (fun x ↦ 2*n-1-x)
    · intro x hx
      obtain ⟨h1, he, hp⟩ := mem_filter.mp hx
      have hx' := mem_range.mp h1
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by dsimp; omega), ?_, ?_⟩
      · dsimp
        omega
      · dsimp
        rwa [show 2*n-1-(2*n-1-x) = x by omega]
    · intro x hx y hy e
      have hx' := mem_range.mp (mem_filter.mp hx).1
      have hy' := mem_range.mp (mem_filter.mp hy).1
      dsimp at e
      omega
  · have e : ((range (2*n)).filter fun x ↦ x%2 = r ∧ p x < T) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := (mem_filter.mp hx).2.1
      omega
    simp [e]

/-- At every cut one of the two exceptional cells is empty or sublinear.
In applications D can be chosen freely after the desired tolerance. -/
theorem parity_cut (w : Segment p (2 * n)) (hn : 0 < n) :
    ∃ b : ℕ, b < 2 ∧ ∀ T D : ℕ, 0 < D →
      (∀ x < 2 * n, x % 2 = b → p x < T) ∨
      ((range (2 * n)).filter fun x ↦ x % 2 = 1-b ∧ p x < T).card ≤
        4 * D + (n / D + 1) := by
  obtain ⟨b, hb, order⟩ := w.half_orientation hn
  refine ⟨b, hb, ?_⟩
  intro T D hd
  by_cases h : ∀ x < 2*n, x % 2 = b → p x < T
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨x, hx, ex, hp⟩ := h
  by_cases lo : x < n
  · apply w.upper_confined _ _ _ hd
    intro y hy ey ht
    by_contra! low
    have := order x y hx hy ex (by omega) (by omega)
    omega
  · apply w.confined _ _ _ hd
    intro y hy ey ht
    by_contra! high
    have := order x y hx hy ex (by omega) (by omega)
    omega

end Erdos197.Segment

end

/-! ## Sample -/

section
namespace Erdos197
namespace Avoiding
open Finset

theorem segment (w : Avoiding) (N : ℕ) (c : Bool)
    (h : ∀ i < N, w.color i = c) : Segment w.pos N where
  inj := fun hx hy e ↦ w.inj ((h _ hx).trans (h _ hy).symm) e
  flip := fun hx hz hy e ↦ w.before ((h _ hx).trans (h _ hz).symm)
    ((h _ hy).trans (h _ hz).symm) e

/-- One of the four parity / rank cells is small on any complete
monochromatic arithmetic sample. This statement is uniform in the cut. -/
theorem sample_cut (w : Avoiding) (a d k : ℕ) (hd : 0 < d) (hk : 0 < k)
    (c : Bool) (h : ∀ i < 2*k, w.color (a + d*i) = c)
    (T D : ℕ) (hD : 0 < D) :
    ∃ r : ℕ, r < 2 ∧
      (((range (2*k)).filter fun i ↦ i%2 = r ∧ w.pos (a + d*i) < T).card ≤
          4*D + (k/D+1) ∨
       ((range (2*k)).filter fun i ↦ i%2 = r ∧ T ≤ w.pos (a + d*i)).card ≤
          4*D + (k/D+1)) := by
  obtain ⟨b, hb, cut⟩ := ((w.restrict a d hd).segment (2*k) c h).parity_cut hk
  rcases cut T D hD with all | few
  · refine ⟨b, hb, Or.inr ?_⟩
    have e : ((range (2*k)).filter fun i ↦ i%2 = b ∧ T ≤ w.pos (a + d*i)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hm, hr, hp⟩ := mem_filter.mp hi
      exact (not_lt_of_ge hp) (all i (mem_range.mp hm) hr)
    simp [e]
  · exact ⟨1-b, by omega, Or.inl few⟩

/-- On 2s² points the smaller cell has at most 5s+1 points.
For s large this is smaller than any fixed positive fraction of s². -/
theorem square_sample (w : Avoiding) (a d s : ℕ) (hd : 0 < d) (hs : 0 < s)
    (c : Bool) (h : ∀ i < 2*(s*s), w.color (a + d*i) = c) (T : ℕ) :
    ∃ r : ℕ, r < 2 ∧
      (((range (2*(s*s))).filter fun i ↦ i%2 = r ∧ w.pos (a + d*i) < T).card ≤
          5*s+1 ∨
       ((range (2*(s*s))).filter fun i ↦ i%2 = r ∧ T ≤ w.pos (a + d*i)).card ≤
          5*s+1) := by
  have lim := w.sample_cut a d (s*s) hd (Nat.mul_pos hs hs) c h T s hs
  rw [Nat.mul_div_cancel _ hs, show 4*s + (s + 1) = 5*s+1 by omega] at lim
  exact lim

end Avoiding
end Erdos197

end

/-! ## Cells -/

section
namespace Erdos197.Sampling
open Finset

/-- Parity r and side b of a rank cut. Indices are compressed by a factor of two. -/
def cell (w : Avoiding) (m T r : ℕ) (b : Bool) :=
  (range m).filter fun j ↦ decide (w.pos (2*j + r) < T) = b

def missing (w : Avoiding) (m : ℕ) (c : Bool) :=
  (range (2*m)).filter fun x ↦ w.color x ≠ c

def offset (r D : ℕ) := if r = 0 then 0 else D / 2

theorem parity_index (y i r D : ℕ) (hr : r < 2) (odd : D % 2 = 1) :
    2 * (y + offset r D + D*i) + r = 2*y + D*(2*i+r) := by
  rw [Nat.mul_add D, Nat.mul_left_comm D 2]
  rcases (show r = 0 ∨ r = 1 by omega) with e | e <;> rw [e] <;>
    simp only [offset, if_true, Nat.one_ne_zero, if_false, Nat.mul_zero, Nat.mul_one] <;> omega

def spoiled (H k : ℕ) (D : ℕ → ℕ) (E : Finset ℕ) :=
  (range H ×ˢ (range (2*k) ×ˢ E)).image fun a ↦ (a.1, (a.2.2 - D a.1 * a.2.1) / 2)

theorem spoiled_size (H k : ℕ) (D : ℕ → ℕ) (E : Finset ℕ) :
    (spoiled H k D E).card ≤ H * (2*k * E.card) := by
  unfold spoiled
  apply card_image_le.trans
  simp only [card_product, card_range, le_refl]

theorem clean (w : Avoiding) {H m k P i y : ℕ} {D : ℕ → ℕ} {c : Bool}
    (hi : i < H) (hy : y < P) (fit : P + D i * k ≤ m)
    (ok : (i,y) ∉ spoiled H k D (missing w m c)) :
    ∀ j < 2*k, w.color (2*y + D i * j) = c := by
  intro j hj
  by_contra ne
  have h := Nat.mul_le_mul_left (D i) hj.le
  rw [Nat.mul_left_comm (D i) 2] at h
  have hm : 2*y + D i*j ∈ missing w m c :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), ne⟩
  apply ok
  apply mem_image.mpr
  refine ⟨(i, j, 2*y + D i*j), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr hi, mem_product.mpr ⟨mem_range.mpr hj, hm⟩⟩
  · dsimp
    rw [Nat.add_sub_cancel_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Remove four small exceptional sets as well as the samples meeting a hole. -/
theorem simultaneous {P H : ℕ} (hp : 0 < P) (hh : 0 < H)
    (Z : Finset (ℕ × ℕ)) (bad : ℕ → Bool → Finset (ℕ × ℕ))
    (hz : 4 * Z.card ≤ H * P) (hbad : ∀ r < 2, ∀ b, 16 * (bad r b).card ≤ H * P) :
    ∃ i < H, ∃ y < P, (i,y) ∉ Z ∧ ∀ r < 2, ∀ b, (i,y) ∉ bad r b := by
  let A := bad 0 false ∪ bad 0 true
  let B := bad 1 false ∪ bad 1 true
  have h0 := card_union_le (bad 0 false) (bad 0 true)
  have h1 := card_union_le (bad 1 false) (bad 1 true)
  have h2 := card_union_le A B
  have h3 := card_union_le Z (A ∪ B)
  have lt : (Z ∪ (A ∪ B)).card < (range H ×ˢ range P).card := by
    rw [card_product, card_range, card_range]
    have b0 := hbad 0 (by decide) false
    have b1 := hbad 0 (by decide) true
    have b2 := hbad 1 (by decide) false
    have b3 := hbad 1 (by decide) true
    have := Nat.mul_pos hh hp
    unfold A B at *
    omega
  obtain ⟨⟨i,y⟩, h, h'⟩ := not_subset.mp (fun sub ↦ (not_le_of_gt lt) (card_le_card sub))
  obtain ⟨hi, hy⟩ := mem_product.mp h
  simp only [A, B, mem_union, not_or] at h'
  refine ⟨i, mem_range.mp hi, y, mem_range.mp hy, h'.1, ?_⟩
  intro r hr b
  rcases (show r = 0 ∨ r = 1 by omega) with e | e <;> rw [e] <;> cases b
  · exact h'.2.1.1
  · exact h'.2.1.2
  · exact h'.2.2.1
  · exact h'.2.2.2

end Erdos197.Sampling

end

/-! ## Assemble -/

section
namespace Erdos197.Sampling
open Finset

theorem cell_hits (w : Avoiding) (m T y D k r : ℕ) (b : Bool)
    (hr : r < 2) (odd : D % 2 = 1) :
    hits (cell w m T r b) (y + offset r D) D k ≤
      ((range (2*k)).filter fun j ↦ j%2 = r ∧ decide (w.pos (2*y+D*j) < T) = b).card := by
  apply card_le_card_of_injOn (fun i ↦ 2*i+r)
  · intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    have hh := (mem_filter.mp h).2
    rw [parity_index _ _ _ _ hr odd] at hh
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), by dsimp; omega, hh⟩
  · intro i _ j _ e
    dsimp at e
    omega

theorem small_sample_cell (w : Avoiding) (m T y D s : ℕ) (hd : 0 < D) (hs : 0 < s)
    (odd : D%2 = 1) (c : Bool)
    (mono : ∀ j < 2*(s*s), w.color (2*y+D*j) = c) :
    ∃ r < 2, ∃ b, hits (cell w m T r b) (y + offset r D) D (s*s) ≤ 5*s+1 := by
  obtain ⟨r, hr, low | high⟩ := w.square_sample (2*y) D s hd hs c mono T
  · refine ⟨r, hr, true, (cell_hits _ _ _ _ _ _ _ _ hr odd).trans ?_⟩
    simpa using low
  · refine ⟨r, hr, false, (cell_hits _ _ _ _ _ _ _ _ hr odd).trans ?_⟩
    simpa using high

/-- An explicit finite stability estimate. The holes need not be random. -/
theorem near_parity (w : Avoiding) (T : ℕ) (c : Bool) {m B s P H : ℕ}
    (D : ℕ → ℕ) (hm : 0 < m) (hb : 0 < B) (hs : 0 < s) (hp : 0 < P) (hh : 0 < H)
    (size : B * (5*s+1) ≤ s*s)
    (scale : m ≤ (B+1)*P)
    (odd : ∀ i < H, D i % 2 = 1)
    (cover : ∀ i < H, m ≤ D i * (s*s) + 4*P)
    (fit : ∀ i < H, P + D i / 2 + D i * (s*s) ≤ m)
    {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ∑ i ∈ range H, ‖multiplier (s*s) (D i) z‖^2 ≤ C)
    (tol : 16 * (B : ℝ)^2 * C * m ≤ (H : ℝ) * P)
    (few : 8 * (s*s) * (missing w m c).card ≤ P) :
    ∃ r < 2, ∃ b, (cell w m T r b).card < 8 * P := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  have dk : 0 < s*s := Nat.mul_pos hs hs
  have pos (i : ℕ) (hi : i < H) : 0 < D i := by have := odd i hi; omega
  by_contra! dense
  let bad (r : ℕ) (b : Bool) := ((range H) ×ˢ (range P)).filter fun a ↦
    B * hits (cell w m T r b) (a.2 + offset r (D a.1)) (D a.1) (s*s) ≤ s*s
  have count (r : ℕ) (hr : r < 2) (b : Bool) : 16 * (bad r b).card ≤ H * P := by
    have fit' (i : ℕ) (hi : i < H) : P + offset r (D i) + D i * (s*s) ≤ m := by
      have := fit i hi
      unfold offset
      split <;> omega
    exact bad_count (cell w m T r b) D (fun i ↦ offset r (D i))
      (filter_subset _ _) (dense r hr b) hb dk scale pos cover fit' hc bound tol
  let Z := spoiled H (s*s) D (missing w m c)
  have badZ : 4 * Z.card ≤ H * P := by
    have h := spoiled_size H (s*s) D (missing w m c)
    have h1 := Nat.mul_le_mul_left H few
    change 4 * (spoiled H (s*s) D (missing w m c)).card ≤ _
    apply (Nat.mul_le_mul_left 4 h).trans
    rw [show 4 * (H * (2 * (s*s) * (missing w m c).card)) =
      H * (8 * (s*s) * (missing w m c).card) by ring]
    exact h1
  obtain ⟨i, hi, y, hy, ok, good⟩ := simultaneous hp hh Z bad badZ count
  have mono := clean w hi hy (by have := fit i hi; omega : P + D i * (s*s) ≤ m) ok
  obtain ⟨r, hr, b, small⟩ := small_sample_cell w m T y (D i) s (pos i hi) hs (odd i hi) c mono
  apply good r hr b
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hy⟩,
    (Nat.mul_le_mul_left B small).trans size⟩

end Erdos197.Sampling

end

/-! ## Config -/

section
namespace Erdos197.Sampling

structure Config (B : ℕ) where
  R : ℕ
  Q : ℕ
  s : ℕ
  δ : ℝ
  ρ : ℝ
  large : B ≤ R
  posR : 0 < R
  posQ : 0 < Q
  posS : 0 < s
  even : 2 ∣ Q
  coprime : ∀ g : ℕ, 0 < g → g ≤ R → g ∣ Q
  size : B * (5*s+1) ≤ s*s
  hδ : 0 < δ
  hρ : 0 < ρ
  small : (R : ℝ) * (10 * δ) ≤ 1 / 2
  small' : ((Q : ℝ) * R) * δ ≤ ρ
  small'' : 20 * δ * ↑(B*Q) * R * R ≤ ρ
  big : 2 ≤ ((s*s : ℕ) : ℝ) * ρ * δ
  loss : 16 * (B : ℝ)^2 * ((2 * ρ)^2 + 8 / R) * (B+1) ≤ 1

theorem config_exists {B : ℕ} (hb : 16 ≤ B) : Nonempty (Config B) := by
  have bp : 0 < B := by omega
  let ρ : ℝ := 1 / (32 * B^2)
  let R := 1024 * B^3
  let Q := R.factorial
  have hp : 0 < ρ := by unfold ρ; positivity
  have large : B ≤ R := by
    have h1 : B ≤ B^3 := Nat.le_self_pow (by decide) _
    unfold R
    omega
  have hr : 0 < R := by omega
  have hq := Nat.factorial_pos R
  let δ := min (1 / (20 * (R : ℝ)))
      (min (ρ / ((Q : ℝ) * R)) (ρ / (20 * ↑(B*Q) * R * R)))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨t, ht⟩ := exists_nat_gt (2 / (ρ * δ))
  let s := t + 6*B + 1
  have hs : 0 < s := Nat.succ_pos _
  refine ⟨⟨R, Q, s, δ, ρ, large, hr, hq, hs, Nat.dvd_factorial (by decide) (by omega),
    fun _ h1 h2 ↦ Nat.dvd_factorial h1 h2, ?_, hd, hp, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h1 : 6*B ≤ s := by unfold s; omega
    have h2 : 5*s+1 ≤ 6*s := by omega
    exact (Nat.mul_le_mul_left B h2).trans (by
      rw [← Nat.mul_assoc, Nat.mul_comm B 6]
      exact Nat.mul_le_mul_right _ h1)
  · have h : δ ≤ 1 / (20 * (R : ℝ)) := min_le_left _ _
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 * R)).mp h
    linarith
  · have h : δ ≤ ρ / ((Q : ℝ) * R) := (min_le_right _ _).trans (min_le_left _ _)
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h
  · have h : δ ≤ ρ / (20 * ↑(B*Q) * (R : ℝ) * R) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 * ↑(B*Q) * (R : ℝ) * R)).mp h
    linarith
  · have h : t ≤ s*s := (show t ≤ s by unfold s; omega).trans (Nat.le_mul_of_pos_right s hs)
    have h1 : (t : ℝ) ≤ ↑(s*s : ℕ) := by exact_mod_cast h
    rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp (ht.le.trans h1)
  · unfold R ρ
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h : (16 : ℝ) ≤ B := by exact_mod_cast hb
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (B : ℝ) - 16 by linarith)
      (show 0 ≤ (B : ℝ) + 1 by positivity)]

end Erdos197.Sampling

end

/-! ## Geometry -/

section
namespace Erdos197.Sampling
open Finset

theorem window_scale {B Q k : ℕ} (hb : 16 ≤ B) (hq : 0 < Q) (hk : 0 < k)
    (m R : ℕ) (hr : B ≤ R) (hm : R * (B*Q*k) ≤ m) :
    ∃ H P : ℕ, R ≤ H ∧ 0 < P ∧ P = Q*H*k ∧ B*P ≤ m ∧ m ≤ (B+1)*P := by
  have bp : 0 < B := by omega
  let L := B*Q*k
  have hl : 0 < L := by unfold L; positivity
  let H := m / L
  have hh : R ≤ H := (Nat.le_div_iff_mul_le hl).mpr hm
  have hp : 0 < H := by omega
  refine ⟨H, Q*H*k, hh, by positivity, rfl, ?_, ?_⟩
  · have e : B * (Q*H*k) = H * L := by unfold L; ring
    rw [e]
    exact Nat.div_mul_le_self _ _
  · have lo : B*Q*k ≤ Q*H*k := by
      rw [Nat.mul_comm B Q]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have u : m < (H+1)*L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
    have e : (H+1)*L = B * (Q*H*k) + B*Q*k := by unfold L; ring
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem interval_geometry {B Q k H P m : ℕ} (hb : 16 ≤ B) (hq : 0 < Q)
    (hk : B ≤ k) (hP : P = Q*H*k) (hl : B*P ≤ m) (hu : m ≤ (B+1)*P)
    (i : ℕ) (hi : i < H) :
    let D := stride Q ((B-3)*H) i
    D ≤ (B*Q)*H ∧ m ≤ D*k + 4*P ∧ P + D/2 + D*k ≤ m := by
  let D := stride Q ((B-3)*H) i
  have low : (B-3)*(Q*H) ≤ D := by
    have h := Nat.mul_le_mul_left Q (show (B-3)*H ≤ (B-3)*H+i by omega)
    unfold D stride
    rw [Nat.mul_left_comm Q (B-3)] at h
    omega
  have high : D ≤ (B-2)*(Q*H) := by
    have hi' : (B-3)*H+i < (B-2)*H := by
      rw [show B-2 = B-3+1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have h := Nat.mul_lt_mul_of_pos_left hi' hq
    rw [Nat.mul_left_comm Q (B-2)] at h
    unfold D stride
    omega
  have cap : D ≤ B*Q*H := by
    rw [Nat.mul_assoc]
    exact high.trans (Nat.mul_le_mul_right _ (by omega))
  have cap' : D ≤ P := by
    rw [hP]
    apply cap.trans
    rw [Nat.mul_assoc, Nat.mul_comm B]
    exact Nat.mul_le_mul_left _ hk
  have top := Nat.mul_le_mul_right k high
  have bot := Nat.mul_le_mul_right k low
  rw [Nat.mul_assoc (B-2), ← hP] at top
  rw [Nat.mul_assoc (B-3), ← hP] at bot
  have e2 : (B-2)*P + 2*P = B*P := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e3 : (B-3)*P + 3*P = B*P := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  rw [Nat.add_mul, Nat.one_mul] at hu
  exact ⟨cap, by change m ≤ D*k + 4*P; omega, by change P + D/2 + D*k ≤ m; omega⟩

theorem Config.error_budget {B : ℕ} (cfg : Config B) {m H P : ℕ} (hu : m ≤ (B+1)*P) :
    16 * (B : ℝ)^2 * ((H : ℝ) * ((2 * cfg.ρ)^2 + 8 / cfg.R)) * m ≤ (H : ℝ) * P := by
  have h : (m : ℝ) ≤ ((B : ℝ)+1)*P := by exact_mod_cast hu
  have h1 := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 16 * (B : ℝ)^2 * ((H : ℝ) * ((2 * cfg.ρ)^2 + 8 / cfg.R)) by positivity)
  have h2 := mul_le_mul_of_nonneg_right cfg.loss (show (0 : ℝ) ≤ (H : ℝ)*P by positivity)
  linarith only [h1, h2]

end Erdos197.Sampling

end

/-! ## Stability -/

section
namespace Erdos197.Sampling

/-- For every tolerance, one numerical threshold works simultaneously for all
orders, all rank cuts and all progressions. Missing positions may have arbitrary
ranks. Applying this to a restriction of w gives the same result there. -/
theorem stable_parity {B : ℕ} (hb : 16 ≤ B) :
    ∃ K : ℕ, 0 < K ∧ ∀ (w : Avoiding) (T : ℕ) (c : Bool) (m : ℕ), K ≤ m →
      K * (missing w m c).card ≤ m →
      ∃ r < 2, ∃ b, B * (cell w m T r b).card < 8*m := by
  obtain ⟨cfg⟩ := config_exists hb
  let k := cfg.s * cfg.s
  have bp : 0 < B := by omega
  have kp : 0 < k := Nat.mul_pos cfg.posS cfg.posS
  have kB : B ≤ k := (Nat.le_mul_of_pos_right B (by omega : 0 < 5*cfg.s+1)).trans cfg.size
  let K := max (cfg.R * (B * cfg.Q * k)) ((B+1)*(8*k))
  have Kp : 0 < K := lt_of_lt_of_le (by positivity : 0 < (B+1)*(8*k)) (le_max_right _ _)
  refine ⟨K, Kp, ?_⟩
  intro w T c m hm few
  obtain ⟨H, P, hR, hp, hP, hl, hu⟩ := window_scale hb cfg.posQ kp m cfg.R cfg.large
    ((le_max_left _ _).trans hm)
  let A := (B-3)*H
  let D := stride cfg.Q A
  have geom := interval_geometry hb cfg.posQ kB hP hl hu
  have odd (i : ℕ) (_hi : i < H) : D i % 2 = 1 := by
    obtain ⟨q, hq⟩ := cfg.even
    unfold D stride
    rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have loss := cfg.error_budget (H := H) hu
  have step (i : ℕ) (hi : i < H) : D i ≤ B * cfg.Q * H := (geom i hi).1
  have bound := multiplier_energy (U := B*cfg.Q) (A := A) cfg.posQ cfg.posR hR le_rfl kp step cfg.coprime
    cfg.hδ cfg.hρ cfg.small cfg.small' cfg.small'' cfg.big
  have small : 8 * k * (missing w m c).card ≤ P := by
    have h1 : (B+1)*(8*k) ≤ K := le_max_right _ _
    have h2 := (Nat.mul_le_mul_right (missing w m c).card h1).trans (few.trans hu)
    rw [Nat.mul_assoc (B+1)] at h2
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  obtain ⟨r, hr, b, h⟩ := near_parity w T c D (Kp.trans_le hm) bp cfg.posS hp
    (cfg.posR.trans_le hR) cfg.size hu odd (fun i hi ↦ (geom i hi).2.1)
    (fun i hi ↦ (geom i hi).2.2) (by positivity) bound loss small
  refine ⟨r, hr, b, ?_⟩
  have h1 := Nat.mul_lt_mul_of_pos_left h bp
  rw [Nat.mul_left_comm B 8] at h1
  exact h1.trans_le (Nat.mul_le_mul_left 8 hl)

end Erdos197.Sampling

end

/-! ## Median -/

section
namespace Erdos197.Sampling
open Finset

theorem cell_compl (w : Avoiding) (m T r : ℕ) :
    (cell w m T r true).card + (cell w m T r false).card = m := by
  simpa only [cell, decide_eq_true_eq, decide_eq_false_iff_not, card_range] using
    (card_filter_add_card_filter_not (s := range m) (fun i ↦ w.pos (2*i+r) < T))

/-- Each rank occurs at most once in each colour. -/
theorem cell_growth (w : Avoiding) (m T r : ℕ) :
    (cell w m (T+1) r true).card ≤ (cell w m T r true).card + 2 := by
  let F := (range m).filter fun i ↦ w.pos (2*i+r) = T
  have cnt : F.card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun i ↦ w.color (2*i+r))
    · intro _ _
      exact mem_univ _
    · intro x hx y hy e
      have h1 : w.pos (2*x+r) = T := (mem_filter.mp hx).2
      have h2 : w.pos (2*y+r) = T := (mem_filter.mp hy).2
      have := w.inj (x := 2*x+r) (y := 2*y+r) e (h1.trans h2.symm)
      omega
  have sub : cell w m (T+1) r true ⊆ cell w m T r true ∪ F := by
    intro x hx
    simp only [cell, F, mem_union, mem_filter, mem_range, decide_eq_true_eq] at hx ⊢
    omega
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [show (univ : Finset Bool).card = 2 by decide] at cnt
  omega

theorem median (w : Avoiding) (m : ℕ) :
    ∃ T : ℕ, let a := (cell w m T 0 true).card + (cell w m T 1 true).card
             m ≤ a ∧ a ≤ m + 3 := by
  let f (t : ℕ) := (cell w m t 0 true).card + (cell w m t 1 true).card
  have ex : ∃ t, m ≤ f t := by
    have h : ∀ k, ∃ t, ∀ i < k, w.pos (2*i) < t := by
      intro k
      induction k with
      | zero => exact ⟨0, by intros; omega⟩
      | succ k ih =>
        obtain ⟨t, ht⟩ := ih
        refine ⟨max t (w.pos (2*k) + 1), ?_⟩
        intro i hi
        by_cases e : i = k
        · rw [e]
          omega
        · have := ht i (by omega)
          omega
    obtain ⟨t, ht⟩ := h m
    have eq : cell w m t 0 true = range m := by
      ext i
      simp only [cell, mem_filter, mem_range, decide_eq_true_eq, Nat.add_zero]
      exact and_iff_left_of_imp (ht i)
    refine ⟨t, ?_⟩
    unfold f
    rw [eq, card_range]
    omega
  let t := Nat.find ex
  refine ⟨t, Nat.find_spec ex, ?_⟩
  by_cases h : t = 0
  · simp [h, cell]
  · have lt : t-1 < Nat.find ex := by change t-1 < t; omega
    have e := Nat.find_min ex lt
    have h0 := cell_growth w m (t-1) 0
    have h1 := cell_growth w m (t-1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h0 h1
    unfold f at e
    omega

end Erdos197.Sampling

end

/-! ## Binary -/

section
namespace Erdos197.Sampling
open Finset

/-- A rank threshold separates the two parity classes with at most m/L
mistakes, uniformly on nearly monochromatic blocks of length 2m. -/
theorem binary_separation (L : ℕ) (hl : 0 < L) :
    ∃ K : ℕ, 0 < K ∧ ∀ (w : Avoiding) (c : Bool) (m : ℕ), K ≤ m →
      K * (missing w m c).card ≤ m →
      ∃ r < 2, ∃ T : ℕ,
        L * ((cell w m T r false).card + (cell w m T (1-r) true).card) ≤ m := by
  obtain ⟨k, hk, h⟩ := stable_parity (B := 32*L) (by omega)
  refine ⟨max k (6*L), by omega, ?_⟩
  intro w c m hm few
  obtain ⟨T, lo, hi⟩ := median w m
  have few' : k * (missing w m c).card ≤ m :=
    (Nat.mul_le_mul_right _ (le_max_left _ _)).trans few
  obtain ⟨a, ha, b, hb⟩ := h w T c m (by omega) few'
  have h0 := cell_compl w m T 0
  have h1 := cell_compl w m T 1
  have combine (u v : ℕ) (e : 32*L*u < 8*m) (cap : v ≤ u+3) : L*(u+v) ≤ m := by
    rw [Nat.mul_assoc] at e
    have vv := Nat.mul_le_mul_left L cap
    rw [Nat.mul_add, Nat.mul_comm L 3] at vv
    rw [Nat.mul_add]
    omega
  rcases (show a = 0 ∨ a = 1 by omega) with ae | ae <;> subst a <;> cases b
  · exact ⟨0, by decide, T, combine _ _ hb (by simp; omega)⟩
  · refine ⟨1, by decide, T, ?_⟩
    rw [Nat.add_comm]
    exact combine _ _ hb (by simp; omega)
  · exact ⟨1, by decide, T, combine _ _ hb (by simp; omega)⟩
  · refine ⟨0, by decide, T, ?_⟩
    rw [Nat.add_comm]
    exact combine _ _ hb (by simp; omega)

/-- The same separation, presented by deleting one explicit set of indices. -/
theorem binary_order (L : ℕ) (hl : 0 < L) :
    ∃ K : ℕ, 0 < K ∧ ∀ (w : Avoiding) (c : Bool) (m : ℕ), K ≤ m →
      K * (missing w m c).card ≤ m →
      ∃ r < 2, ∃ E : Finset ℕ, L * E.card ≤ m ∧
        ∀ x < 2*m, x ∉ E → x%2 = r →
          ∀ y < 2*m, y ∉ E → y%2 ≠ r → w.pos x < w.pos y := by
  obtain ⟨K, hk, h⟩ := binary_separation L hl
  refine ⟨K, hk, ?_⟩
  intro w c m hm few
  obtain ⟨r, hr, T, lim⟩ := h w c m hm few
  let A := cell w m T r false
  let B := cell w m T (1-r) true
  let f (j : ℕ) := 2*j+r
  let g (j : ℕ) := 2*j+(1-r)
  refine ⟨r, hr, A.image f ∪ B.image g, ?_, ?_⟩
  · have e : (A.image f ∪ B.image g).card ≤ A.card + B.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    exact (Nat.mul_le_mul_left _ e).trans lim
  intro x hx ex xr y hy ey yr
  have xx : 2*(x/2)+r = x := by omega
  have yy : 2*(y/2)+(1-r) = y := by omega
  have lo : w.pos x < T := by
    by_contra h
    apply ex
    apply mem_union.mpr
    left
    refine mem_image.mpr ⟨x/2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, xx⟩
    rw [xx, decide_eq_false_iff_not]
    exact h
  have hi : ¬w.pos y < T := by
    intro h
    apply ey
    apply mem_union.mpr
    right
    refine mem_image.mpr ⟨y/2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, yy⟩
    rw [yy, decide_eq_true_eq]
    exact h
  omega

end Erdos197.Sampling

end

/-! ## Double Density -/

section
namespace Erdos197
open Finset Sampling

/-- At most two parameter values are spoiled by each excluded point. -/
theorem escape_two (E : Finset ℕ) (f g : ℕ → ℕ) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    ∃ t ≤ 2*E.card, f t ∉ E ∧ g t ∉ E := by
  let S := range (2*E.card + 1)
  have h (u : ℕ → ℕ) (hu : Function.Injective u) :
      (S.filter fun t ↦ u t ∈ E).card ≤ E.card :=
    card_le_card_of_injOn u (fun _ e ↦ (mem_filter.mp e).2) hu.injOn
  let F := S.filter fun t ↦ f t ∈ E
  let G := S.filter fun t ↦ g t ∈ E
  have e : (F ∪ G).card ≤ E.card + E.card :=
    (card_union_le _ _).trans (Nat.add_le_add (h _ hf) (h _ hg))
  have lt : (F ∪ G).card < S.card := by
    unfold S
    rw [card_range]
    omega
  obtain ⟨t, ht, miss⟩ := not_subset.mp (fun sub ↦ (not_le_of_gt lt) (card_le_card sub))
  have h1 := mem_range.mp ht
  exact ⟨t, by omega, fun he ↦ miss (mem_union.mpr (Or.inl (mem_filter.mpr ⟨ht, he⟩))),
    fun he ↦ miss (mem_union.mpr (Or.inr (mem_filter.mpr ⟨ht, he⟩)))⟩

namespace Avoiding

theorem anchors (w : Avoiding) (c : Bool) :
    ∃ N, ∀ a ≥ N, ∀ r < 2, ∃ f ≤ a, w.color f = c ∧ (a-f)%2 ≠ r ∧
      ∀ x ≥ a, w.color x = c → w.pos f < w.pos x := by
  obtain ⟨u, _, hu⟩ := w.recurrent c 0 2 (by decide) 0
  obtain ⟨v, _, hv⟩ := w.recurrent c 1 2 (by decide) 0
  obtain ⟨M, hm⟩ := w.early (0+2*u)
  obtain ⟨N, hn⟩ := w.early (1+2*v)
  refine ⟨M+N+2*u+2*v+1, ?_⟩
  intro a ha r hr
  by_cases h : (a-(0+2*u))%2 = r
  · refine ⟨1+2*v, by omega, hv, by omega, ?_⟩
    intro x hx hc
    exact hn x (by omega) (hc.trans hv.symm)
  · refine ⟨0+2*u, by omega, hu, h, ?_⟩
    intro x hx hc
    exact hm x (by omega) (hc.trans hu.symm)

/-- A nearly pure interval cannot be so long that it contains a sizable
set of points together with their doubles. K is uniform over progressions
because we can apply the theorem to any restriction of w. -/
theorem double_density (L : ℕ) (hL : 0 < L) :
    ∃ K : ℕ, 0 < K ∧ ∀ (w : Avoiding) (c : Bool), ∃ N, ∀ a ≥ N, ∀ m ≥ N,
      L*a + m ≤ L*(2*m) → m < K * (missing (w.restrict a 1 (by decide)) m c).card := by
  obtain ⟨k, hk, splitOrder⟩ := binary_order (64*L) (by omega)
  let K := max k (64*L)
  refine ⟨K, by unfold K; omega, ?_⟩
  intro w c
  obtain ⟨N, anchor⟩ := w.anchors c
  refine ⟨max N K, ?_⟩
  intro a ha m hm scale
  let v := w.restrict a 1 (by decide)
  by_contra! bad
  change K * (missing v m c).card ≤ m at bad
  have hK : k ≤ K := le_max_left _ _
  have hK' : 64*L ≤ K := le_max_right _ _
  obtain ⟨r, hr, E, he, order⟩ := splitOrder v c m (by omega)
    ((Nat.mul_le_mul_right _ hK).trans bad)
  obtain ⟨f, hf, hfc, hp, first⟩ := anchor a (by omega) r hr
  let F := E ∪ missing v m c
  have small : 64*L*F.card ≤ 2*m := by
    have h := Nat.mul_le_mul_left (64*L) (card_union_le E (missing v m c))
    rw [Nat.mul_add] at h
    have h1 := (Nat.mul_le_mul_right _ hK').trans bad
    change 64*L*(E ∪ missing v m c).card ≤ _
    omega
  have room : a + 8*F.card + 2 < 2*m := by
    apply (mul_lt_mul_iff_right₀ hL).mp
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm L 8, Nat.mul_comm L 2]
    rw [Nat.mul_assoc] at small
    omega
  obtain ⟨t, ht, ox, oy⟩ := escape_two F (fun t ↦ 2*t+r)
    (fun t ↦ (a-f) + 2*(2*t+r)) (by intro x y e; dsimp at e; omega)
    (by intro x y e; dsimp at e; omega)
  let x := 2*t+r
  let y := (a-f)+2*x
  have hx : x < 2*m := by unfold x; omega
  have hy : y < 2*m := by unfold y x; omega
  have good (i : ℕ) (hi : i < 2*m) (ho : i ∉ F) :
      i ∉ E ∧ w.color (a+i) = c := by
    refine ⟨fun e ↦ ho (mem_union.mpr (Or.inl e)), ?_⟩
    by_contra ne
    apply ho
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr hi, ?_⟩))
    change w.color (a + 1*i) ≠ c
    rwa [Nat.one_mul]
  obtain ⟨ex, cx⟩ := good x hx ox
  obtain ⟨ey, cy⟩ := good y hy oy
  have lt := order x hx ex (by unfold x; omega) y hy ey (by unfold y; omega)
  change w.pos (a+1*x) < w.pos (a+1*y) at lt
  rw [Nat.one_mul, Nat.one_mul] at lt
  exact w.avoid (hfc.trans cx.symm) (cy.trans cx.symm) (by unfold y; omega)
    (first _ (by omega) cx) lt

end Avoiding
end Erdos197

end

/-! ## Code -/

section
namespace Erdos197

/-- The index of a residue in a binary order. A residue is represented by
all integers in its class. The midpoint axiom holds even when indices tie. -/
structure Code (q : ℕ) where
  idx : ℕ → ℕ
  bound : ∀ x, idx x < q
  period : ∀ x, idx (x+q) = idx x
  onto : ∀ b < q, ∃ x < q, idx x = b
  flip : ∀ x z y, x+y = 2*z → (idx x < idx z ↔ idx y < idx z)

namespace Code
variable {q : ℕ}

def unit : Code 1 where
  idx _ := 0
  bound _ := by decide
  period _ := rfl
  onto b hb := ⟨0, by decide, by omega⟩
  flip _ _ _ _ := Iff.rfl

def label (c : ℕ → Code q) (r x : ℕ) : ℕ :=
  if x%2 = r then (c r).idx (x/2) else q + (c (1-r)).idx (x/2)

theorem label_flip (c : ℕ → Code q) (r : ℕ) (hr : r < 2) (x z y : ℕ) (eq : x+y = 2*z) :
    label c r x < label c r z ↔ label c r y < label c r z := by
  have e : x%2 = y%2 := by omega
  unfold label
  by_cases hx : x%2 = r
  · rw [if_pos hx, if_pos (e.symm.trans hx)]
    by_cases hz : z%2 = r
    · rw [if_pos hz]
      exact (c r).flip _ _ _ (by omega)
    · rw [if_neg hz]
      have := (c r).bound (x/2)
      have := (c r).bound (y/2)
      omega
  · rw [if_neg hx, if_neg (by omega : y%2 ≠ r)]
    by_cases hz : z%2 = r
    · rw [if_pos hz]
      have := (c r).bound (z/2)
      omega
    · rw [if_neg hz, Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_left]
      exact (c (1-r)).flip _ _ _ (by omega)

def join (c : ℕ → Code q) (r : ℕ) (hr : r < 2) : Code (2*q) where
  idx := label c r
  bound x := by
    unfold label
    split
    · have := (c r).bound (x/2)
      omega
    · have := (c (1-r)).bound (x/2)
      omega
  period x := by
    unfold label
    rw [Nat.add_mul_mod_self_left, show (x+2*q)/2 = x/2 + q by omega,
      (c r).period, (c (1-r)).period]
  onto b hb := by
    by_cases small : b < q
    · obtain ⟨x, hx, he⟩ := (c r).onto b small
      refine ⟨2*x+r, by omega, ?_⟩
      unfold label
      rw [if_pos (by omega : (2*x+r)%2 = r), show (2*x+r)/2 = x by omega, he]
    · obtain ⟨x, hx, he⟩ := (c (1-r)).onto (b-q) (by omega)
      refine ⟨2*x+(1-r), by omega, ?_⟩
      unfold label
      rw [if_neg (by omega : (2*x+(1-r))%2 ≠ r), show (2*x+(1-r))/2 = x by omega, he]
      omega
  flip := label_flip c r hr

theorem period_mul (c : Code q) (x k : ℕ) : c.idx (x+q*k) = c.idx x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, c.period, ih]

theorem mod_idx (c : Code q) (x : ℕ) : c.idx (x%q) = c.idx x := by
  have h := c.period_mul (x%q) (x/q)
  rw [Nat.mod_add_div] at h
  exact h.symm

end Code
end Erdos197

end

/-! ## Tree -/

section
namespace Erdos197
open Finset

def holes (w : Avoiding) (c : Bool) (n : ℕ) := (range n).filter fun x ↦ w.color x ≠ c

def Respects (w : Avoiding) {q : ℕ} (a : Code q) (N : ℕ) (E : Finset ℕ) : Prop :=
  ∀ x < N, x ∉ E → ∀ y < N, y ∉ E → a.idx x < a.idx y → w.pos x < w.pos y

def child (w : Avoiding) (r : ℕ) := w.restrict r 2 (by decide)

theorem child_holes (w : Avoiding) (c : Bool) (n r : ℕ) (hr : r < 2) :
    (holes (child w r) c n).card ≤ (holes w c (2*n)).card := by
  apply card_le_card_of_injOn (fun x ↦ r + 2*x)
  · intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    have := mem_range.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), he⟩
  · intro x _ y _ e
    dsimp at e
    omega

theorem join_order {q m : ℕ} (w : Avoiding) (r : ℕ) (hr : r < 2)
    (a : ℕ → Code q) (E : Finset ℕ) (F : ℕ → Finset ℕ)
    (root : ∀ x < 2*m, x ∉ E → x%2 = r →
      ∀ y < 2*m, y ∉ E → y%2 ≠ r → w.pos x < w.pos y)
    (kids : ∀ b < 2, Respects (child w b) (a b) m (F b)) :
    Respects w (Code.join a r hr) (2*m)
      (E ∪ ((F 0).image (fun x ↦ 0+2*x) ∪ (F 1).image (fun x ↦ 1+2*x))) := by
  intro x hx ox y hy oy rel
  simp only [mem_union, not_or] at ox oy
  have clear (i : ℕ) (h0 : i ∉ (F 0).image (fun j ↦ 0+2*j))
      (h1 : i ∉ (F 1).image (fun j ↦ 1+2*j)) (b : ℕ) (e : i%2 = b) : i/2 ∉ F b := by
    intro he
    rcases (show b = 0 ∨ b = 1 by omega) with hb | hb <;> rw [hb] at he
    · exact h0 (mem_image.mpr ⟨i/2, he, by omega⟩)
    · exact h1 (mem_image.mpr ⟨i/2, he, by omega⟩)
  have same (b : ℕ) (ex : x%2 = b) (ey : y%2 = b)
      (lt : (a b).idx (x/2) < (a b).idx (y/2)) : w.pos x < w.pos y := by
    have h := kids b (by omega) (x/2) (by omega) (clear x ox.2.1 ox.2.2 b ex)
      (y/2) (by omega) (clear y oy.2.1 oy.2.2 b ey) lt
    change w.pos (b + 2*(x/2)) < w.pos (b + 2*(y/2)) at h
    rwa [show b + 2*(x/2) = x by omega, show b + 2*(y/2) = y by omega] at h
  change Code.label a r x < Code.label a r y at rel
  unfold Code.label at rel
  by_cases ex : x%2 = r
  · by_cases ey : y%2 = r
    · rw [if_pos ex, if_pos ey] at rel
      exact same r ex ey rel
    · exact root x hx ox.1 ex y hy oy.1 ey
  · by_cases ey : y%2 = r
    · rw [if_neg ex, if_pos ey] at rel
      have := (a r).bound (y/2)
      omega
    · rw [if_neg ex, if_neg ey, Nat.add_lt_add_iff_left] at rel
      exact same (1-r) (by omega) (by omega) rel

/-- At any fixed binary depth a nearly full block is ordered by the low
bits, after at most n/L exceptions. The full length of the block is 2^h*n. -/
theorem binary_tree (h L : ℕ) (hl : 0 < L) :
    ∃ K : ℕ, 0 < K ∧ ∀ (w : Avoiding) (c : Bool) (n : ℕ), K ≤ n →
      K * (holes w c (2^h*n)).card ≤ n →
      ∃ (a : Code (2^h)) (E : Finset ℕ), L * E.card ≤ n ∧ Respects w a (2^h*n) E := by
  induction h generalizing L with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    intro w c n _ _
    refine ⟨Code.unit, ∅, by simp, ?_⟩
    intro x _ _ y _ _ e
    exact False.elim ((Nat.lt_irrefl 0) e)
  | succ h ih =>
    let q := 2^h
    have hq : 0 < q := by unfold q; positivity
    obtain ⟨k, hk, recH⟩ := ih (3*L) (by omega)
    obtain ⟨j, hj, base⟩ := Sampling.binary_order (q*(3*L)) (by positivity)
    rw [pow_succ']
    refine ⟨max k j, by omega, ?_⟩
    intro w c n hn few
    rw [Nat.mul_assoc] at few ⊢
    have scale : n ≤ q*n := Nat.le_mul_of_pos_left n hq
    have cap : j * (holes w c (2*(q*n))).card ≤ q*n :=
      ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans few).trans scale
    obtain ⟨r, hr, E, hE, root⟩ := base w c (q*n) (by omega) cap
    have sub (b : ℕ) : ∃ (a : Code q) (F : Finset ℕ),
        b < 2 → 3*L*F.card ≤ n ∧ Respects (child w b) a (q*n) F := by
      by_cases hb : b < 2
      · have bound := (Nat.mul_le_mul (le_max_left k j) (child_holes w c (q*n) b hb)).trans few
        obtain ⟨a, F, e, hold⟩ := recH (child w b) c n (by omega) bound
        exact ⟨a, F, fun _ ↦ ⟨e, hold⟩⟩
      · have bound := (Nat.mul_le_mul (le_max_left k j)
          (child_holes w c (q*n) 0 (by decide))).trans few
        obtain ⟨a, _, _, _⟩ := recH (child w 0) c n (by omega) bound
        exact ⟨a, ∅, fun h' ↦ (hb h').elim⟩
    choose a F hF using sub
    have good := join_order w r hr a E F root (fun b hb ↦ (hF b hb).2)
    refine ⟨Code.join a r hr, _, ?_, good⟩
    have e : 3*L*E.card ≤ n := by
      rw [Nat.mul_assoc] at hE
      exact Nat.le_of_mul_le_mul_left hE hq
    have cu : (E ∪ ((F 0).image (fun x ↦ 0+2*x) ∪ (F 1).image (fun x ↦ 1+2*x))).card ≤
        E.card + ((F 0).card + (F 1).card) :=
      (card_union_le _ _).trans (Nat.add_le_add_left
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _)
    apply (Nat.mul_le_mul_left L cu).trans
    have l := (hF 0 (by decide)).1
    have u := (hF 1 (by decide)).1
    rw [Nat.mul_assoc] at e l u
    rw [Nat.mul_add, Nat.mul_add]
    omega

end Erdos197

end

/-! ## Shift -/

section
namespace Erdos197.Code

variable {q : ℕ} (a : Code q)

include a in
theorem positive : 0 < q := by
  have := a.bound 0
  omega

theorem undo (x t : ℕ) : a.idx (x + t + (q-1)*t) = a.idx x := by
  have h : x + t + (q-1)*t = x + q*t := by
    have e : q*t = (q-1)*t + t := by
      conv_lhs => rw [← Nat.sub_add_cancel a.positive, Nat.succ_mul]
    omega
  rw [h, a.period_mul]

def shift (t : ℕ) : Code q where
  idx x := a.idx (x+t)
  bound _ := a.bound _
  period x := by rw [show x+q+t=x+t+q by omega, a.period]
  onto b hb := by
    obtain ⟨x, _, h⟩ := a.onto b hb
    refine ⟨(x + (q-1)*t)%q, Nat.mod_lt _ a.positive, ?_⟩
    rw [← a.mod_idx (_ + t), Nat.mod_add_mod, a.mod_idx,
      show x+(q-1)*t+t = x+t+(q-1)*t by omega, a.undo, h]
  flip x z y h := a.flip _ _ _ (by omega)

theorem turn {x z y : ℕ} (eq : x+y = 2*z) :
    a.idx z < a.idx x ↔ a.idx z < a.idx y := by
  have first := a.flip x z y eq
  have h (i j : ℕ) (e : a.idx i = a.idx j) : i%q = j%q := by
    let b : Fin q → Fin q := fun t ↦ ⟨a.idx t.val, a.bound _⟩
    have surj : Function.Surjective b := by
      intro k
      obtain ⟨l, hl, he⟩ := a.onto k.val k.isLt
      exact ⟨⟨l, hl⟩, Fin.ext he⟩
    have inj := Finite.injective_iff_surjective.mpr surj
    have ee : b ⟨i%q, Nat.mod_lt _ a.positive⟩ = b ⟨j%q, Nat.mod_lt _ a.positive⟩ := by
      apply Fin.ext
      change a.idx (i%q) = a.idx (j%q)
      rw [a.mod_idx, a.mod_idx, e]
    exact congrArg Fin.val (inj ee)
  have tie (i j : ℕ) (sum : i+j = 2*z) (e : a.idx i = a.idx z) : a.idx j = a.idx z := by
    have h1 : i + j ≡ z + z [MOD q] := by rw [sum, two_mul]
    have h2 : i ≡ z [MOD q] := h i z e
    have h3 := Nat.ModEq.add_left_cancel h2 h1
    rw [← a.mod_idx j, ← a.mod_idx z, show j%q = z%q from h3]
  constructor
  · intro hx
    have h0 : a.idx y ≠ a.idx z := fun e ↦ hx.ne' (tie y x (by omega) e)
    omega
  · intro hy
    have h0 : a.idx x ≠ a.idx z := fun e ↦ hy.ne' (tie x y eq e)
    omega

end Erdos197.Code

end

/-! ## Control -/

section
namespace Erdos197
open Finset

/-- A block [lo,hi) sorted by a binary order away from E. -/
structure SortedBlock (w : Avoiding) (c : Bool) (lo hi : ℕ) {q : ℕ}
    (a : Code q) (E : Finset ℕ) : Prop where
  color : ∀ x, lo ≤ x → x < hi → x ∉ E → w.color x = c
  order : ∀ x, lo ≤ x → x < hi → x ∉ E → ∀ y, lo ≤ y → y < hi → y ∉ E →
    a.idx x < a.idx y → w.pos x < w.pos y

/-- The choice of a binary order can depend on the block. -/
theorem sorted_block (h L : ℕ) (hl : 0 < L) :
    ∃ K : ℕ, 0 < K ∧ ∀ (w : Avoiding) (c : Bool) (lo n : ℕ), K ≤ n →
      K * (holes (w.restrict lo 1 (by decide)) c (2^h*n)).card ≤ n →
      ∃ (a : Code (2^h)) (E : Finset ℕ), L * E.card ≤ n ∧
        SortedBlock w c lo (lo + 2^h*n) a E := by
  obtain ⟨k, hk, htree⟩ := binary_tree h (2*L) (by omega)
  let K := max k (2*L)
  refine ⟨K, by unfold K; omega, ?_⟩
  intro w c lo n hn few
  let v := w.restrict lo 1 (by decide)
  let q := 2^h
  let F := holes v c (q*n)
  change K * F.card ≤ n at few
  have hk' : k ≤ K := le_max_left _ _
  obtain ⟨a, A, small, ord⟩ := htree v c n (by omega)
    ((Nat.mul_le_mul_right F.card hk').trans few)
  let E := (A ∪ F).image (fun x ↦ x + lo)
  have get (x : ℕ) (hx : lo ≤ x) (he : x ∉ E) : x-lo ∉ A ∧ x-lo ∉ F := by
    have miss : x-lo ∉ A ∪ F := fun e ↦ he (mem_image.mpr ⟨x-lo, e, by omega⟩)
    simpa only [mem_union, not_or] using miss
  refine ⟨a.shift ((q-1)*lo), E, ?_, ?_, ?_⟩
  · have cap : 2*L*F.card ≤ n :=
      (Nat.mul_le_mul_right F.card (le_max_right _ _)).trans few
    have bd : E.card ≤ A.card + F.card := card_image_le.trans (card_union_le _ _)
    apply (Nat.mul_le_mul_left L bd).trans
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at small cap
    omega
  · intro x hx hx' ex
    have col : v.color (x-lo) = c := by
      by_contra bad
      apply (get x hx ex).2
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold q; omega), bad⟩
    change w.color (lo + 1*(x-lo)) = c at col
    rwa [Nat.one_mul, show lo + (x-lo) = x by omega] at col
  · intro x hx hx' ex y hy hy' ey lt
    change a.idx (x+(q-1)*lo) < a.idx (y+(q-1)*lo) at lt
    have undo (j : ℕ) (hj : lo ≤ j) : a.idx (j+(q-1)*lo) = a.idx (j-lo) := by
      have e := a.undo (j-lo) lo
      rwa [Nat.sub_add_cancel hj] at e
    rw [undo x hx, undo y hy] at lt
    have e := ord (x-lo) (by omega) (get x hx ex).1 (y-lo) (by omega) (get y hy ey).1 lt
    change w.pos (lo + 1*(x-lo)) < w.pos (lo + 1*(y-lo)) at e
    rwa [Nat.one_mul, Nat.one_mul, show lo+(x-lo)=x by omega,
      show lo+(y-lo)=y by omega] at e

namespace SortedBlock

variable {w : Avoiding} {c : Bool} {lo hi q : ℕ} {a : Code q} {E : Finset ℕ}

def Reach (lo hi q holes x : ℕ) : Prop :=
  ∃ u, lo ≤ u ∧ x + lo ≤ 2*u ∧ u + q*(2*holes+1) ≤ hi ∧
    2*(u + q*(2*holes+1)) ≤ x + hi

theorem witness (h : SortedBlock w c lo hi a E) {x : ℕ} (cx : w.color x = c)
    (reach : Reach lo hi q E.card x) (r : ℕ) (hr : r < q) :
    ∃ z, lo ≤ z ∧ z < hi ∧ z ∉ E ∧ a.idx z = r ∧
      (a.idx x < r → w.pos x < w.pos z) ∧ (r < a.idx x → w.pos z < w.pos x) := by
  obtain ⟨u, hu, hux, lim, lim'⟩ := reach
  obtain ⟨b, hb, he⟩ := (a.shift u).onto r hr
  change a.idx (b+u) = r at he
  let f (t : ℕ) := b+u+q*t
  have inj : Function.Injective f := by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left a.positive (Nat.add_left_cancel e)
  have inj' : Function.Injective (fun t ↦ 2*f t - x) := by
    intro i j eq
    apply inj
    unfold f at *
    dsimp at eq
    omega
  obtain ⟨t, ht, ez, ey⟩ := escape_two E f _ inj inj'
  let z := f t
  let y := 2*z-x
  have zr : a.idx z = r := (a.period_mul (b+u) t).trans he
  have b0 : u ≤ z := by unfold z f; omega
  have b1 : z < u + q*(2*E.card+1) := by
    unfold z f
    rw [Nat.mul_succ]
    have := Nat.mul_le_mul_left q ht
    omega
  have zlo : lo ≤ z := by omega
  have zhi : z < hi := by omega
  have ylo : lo ≤ y := by unfold y; omega
  have yhi : y < hi := by unfold y; omega
  have eq : x+y = 2*z := by unfold y; omega
  have cz := h.color z zlo zhi ez
  have cy := h.color y ylo yhi ey
  have comp := w.before (cx.trans cz.symm) (cy.trans cz.symm) eq
  refine ⟨z, zlo, zhi, ez, zr, ?_, ?_⟩
  · intro lt
    apply comp.mpr
    exact h.order y ylo yhi ey z zlo zhi ez ((a.flip x z y eq).mp (by omega))
  · intro gt
    have lt := h.order z zlo zhi ez y ylo yhi ey ((a.turn eq).mp (by omega))
    have ne : w.pos x ≠ w.pos z := fun e ↦ by
      have ex := w.inj (cx.trans cz.symm) e
      have := congrArg a.idx ex
      omega
    omega

/-- A difference of three bins suffices to control arbitrary individual
points in the expanded block, even when both are exceptional. -/
theorem transfer (h : SortedBlock w c lo hi a E) {x y : ℕ}
    (cx : w.color x = c) (cy : w.color y = c)
    (rx : Reach lo hi q E.card x) (ry : Reach lo hi q E.card y)
    (sep : a.idx x + 3 ≤ a.idx y) : w.pos x < w.pos y := by
  have := a.bound y
  obtain ⟨z, zl, zu, ze, zr, left, _⟩ := h.witness cx rx (a.idx x+1) (by omega)
  obtain ⟨t, tl, tu, te, tr, _, right⟩ := h.witness cy ry (a.idx x+2) (by omega)
  exact (left (by omega)).trans ((h.order z zl zu ze t tl tu te (by omega)).trans
    (right (by omega)))

end SortedBlock
end Erdos197

end
