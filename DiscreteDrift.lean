import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ## Lock -/

section
namespace Erdos197

/-- For two distinct slow frequencies, choose a stride at which the two phase
increments have the same integer part, but their gap is at least 1/16.
The frequency units are half-cycles per point in the sampled progression. -/
theorem sampling_stride {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a ≤ 1 / 64) :
    ∃ h q : ℕ, 1 / 16 ≤ (a - b) * h ∧ (a - b) * h ≤ 1 / 4 ∧
      (q : ℝ) ≤ b * h ∧ a * h < (q : ℝ) + 1 := by
  let d := a - b
  have hd : 0 < d := sub_pos.mpr hba
  have hd' : d ≤ 1 / 64 := by dsimp [d]; linarith
  let k := ⌈(1 / 16 : ℝ) / d⌉₊
  have l : 1 / 16 ≤ d * k := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have u : d * k < 5 / 64 := by
    have z : (k : ℝ) < (1 / 16 : ℝ) / d + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have z' : (k : ℝ) - 1 < (1 / 16 : ℝ) / d := by linarith
    have := (lt_div_iff₀ hd).mp z'
    linarith
  by_cases low : b * k < 1 / 2
  · refine ⟨k, 0, l, by linarith, ?_, ?_⟩
    · rw [Nat.cast_zero]
      positivity
    · rw [Nat.cast_zero]
      dsimp [d] at u
      linarith
  have hb' : 0 < b := lt_of_le_of_ne hb (by
    intro e
    rw [← e, zero_mul] at low
    exact low (by norm_num))
  let q := ⌈b * k⌉₊
  let h := ⌈(q : ℝ) / b⌉₊
  have ql : b * k ≤ (q : ℝ) := Nat.le_ceil _
  have qu : (q : ℝ) < b * k + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl : (q : ℝ) ≤ b * h := by
    rw [mul_comm]
    exact (div_le_iff₀ hb').mp (Nat.le_ceil _)
  have hu : b * h < (q : ℝ) + b := by
    have z : (h : ℝ) < (q : ℝ) / b + 1 := Nat.ceil_lt_add_one (by positivity)
    have z' : (h : ℝ) - 1 < (q : ℝ) / b := by linarith
    have := (lt_div_iff₀ hb').mp z'
    linarith
  have kh : (k : ℝ) ≤ h := (mul_le_mul_iff_right₀ hb').mp (ql.trans hl)
  have hk : (h : ℝ) ≤ 3 * k + 1 := by
    apply (mul_le_mul_iff_right₀ hb').mp
    linarith
  have cap : d * h ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hk hd.le
    linarith
  refine ⟨h, q, l.trans (mul_le_mul_of_nonneg_left kh hd.le), cap, hl, ?_⟩
  dsimp [d] at cap
  linarith

private theorem floor_change {x v : ℝ} {q : ℕ} (hx : 0 ≤ x)
    (hl : (q : ℝ) ≤ v) (hu : v < (q : ℝ) + 1) :
    ⌊x⌋₊ + q ≤ ⌊x + v⌋₊ ∧ ⌊x + v⌋₊ ≤ ⌊x⌋₊ + q + 1 := by
  have hv : 0 ≤ v := le_trans (by positivity) hl
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  have h3 := Nat.floor_le (add_nonneg hx hv)
  have h4 := Nat.lt_floor_add_one (x + v)
  have p : (⌊x⌋₊ : ℝ) + q < (⌊x + v⌋₊ : ℝ) + 1 := by linarith
  have r : (⌊x + v⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) + q + 2 := by linarith
  have p' : ⌊x⌋₊ + q < ⌊x + v⌋₊ + 1 := by exact_mod_cast p
  have r' : ⌊x + v⌋₊ < ⌊x⌋₊ + q + 2 := by exact_mod_cast r
  omega

/-- Square waves cannot agree, up to a fixed sign, on a suitable
33-term progression. Arbitrary nonnegative starting phases are allowed. -/
theorem drift_detected {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a ≤ 1 / 64) :
    ∃ h : ℕ, (a - b) * h ≤ 1 / 4 ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ∀ e : ℕ, ¬∀ i : ℕ, i ≤ 32 →
        (⌊x + a * h * i⌋₊ + e) % 2 = ⌊y + b * h * i⌋₊ % 2 := by
  obtain ⟨h, q, lo, hi, ql, qu⟩ := sampling_stride hb hba ha
  refine ⟨h, hi, ?_⟩
  intro x y hx hy e fit
  have le := mul_le_mul_of_nonneg_right hba.le (show (0 : ℝ) ≤ h by positivity)
  have ha0 := hb.trans hba.le
  have fixed (i : ℕ) (h32 : i ≤ 32) :
      ⌊x + a * h * i⌋₊ + ⌊y⌋₊ = ⌊y + b * h * i⌋₊ + ⌊x⌋₊ := by
    induction i with
    | zero => simp [Nat.add_comm]
    | succ i ih =>
      have h0 := fit i (by omega)
      have h1 := fit (i+1) h32
      have h2 := ih (by omega)
      have h3 := floor_change (show 0 ≤ x + a * h * i by positivity) (ql.trans le) qu
      have h4 := floor_change (show 0 ≤ y + b * h * i by positivity) ql (le.trans_lt qu)
      simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc] at h1 ⊢
      omega
  have f := fixed 32 le_rfl
  have fr := congrArg (fun n : ℕ ↦ (n : ℝ)) f
  simp only [Nat.cast_add, Nat.cast_ofNat] at fr
  have fx := Nat.lt_floor_add_one (x + a * h * 32)
  have fy := Nat.floor_le (show 0 ≤ y + b * h * 32 by positivity)
  linarith [Nat.floor_le hx, Nat.lt_floor_add_one y]

end Erdos197

end

/-! ## Waves -/

noncomputable section
namespace Erdos197
open Finset

/-- The value 0 represents one sign and 1 represents the other. Frequencies
are measured in half-cycles. The right-continuous convention at jumps
does not require a nonintegrality hypothesis. -/
structure Wave where
  m : ℕ
  r : ℕ
  pos : 0 < m
  residue : r < m
  rate : ℝ
  nonneg : 0 ≤ rate
  sign : Bool → ℕ

namespace Wave

def branch (w : Wave) (n : ℕ) := decide (n % w.m = w.r)

def speed (w : Wave) (b : Bool) : ℝ := if b then w.rate else 2 * w.rate

def value (w : Wave) (n : ℕ) : ℕ :=
  (⌊w.speed (w.branch n) * n⌋₊ + w.sign (w.branch n)) % 2

def center (w : Wave) := if w.m ≤ 2 then w.rate else 2 * w.rate

theorem bounds (w : Wave) (b : Bool) : w.rate ≤ w.speed b ∧ w.speed b ≤ 2 * w.rate := by
  cases b <;> simp only [speed, Bool.false_eq_true, ↓reduceIte] <;> constructor <;>
    linarith [w.nonneg]

theorem center_bounds (w : Wave) : w.rate ≤ w.center ∧ w.center ≤ 2 * w.rate := by
  unfold center
  split <;> constructor <;> linarith [w.nonneg]

theorem branch_add (w : Wave) (x k : ℕ) {P : ℕ} (hp : w.m ∣ P) :
    w.branch (x + P * k) = w.branch x := by
  obtain ⟨t, rfl⟩ := hp
  simp [branch, Nat.mul_assoc, Nat.add_mul_mod_self_left]

def errors (w : Wave) (u : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (range N).filter fun x ↦ w.value x ≠ u x

theorem mem_errors {w : Wave} {u : ℕ → ℕ} {x N : ℕ} :
    x ∈ w.errors u N ↔ x < N ∧ w.value x ≠ u x := by
  simp [errors]

def fiber (N m r : ℕ) : Finset ℕ := (range N).filter fun x ↦ x % m = r

theorem fiber_bound (N m r : ℕ) (_hm : 0 < m) : (fiber N m r).card ≤ N / m + 1 := by
  have h : (fiber N m r).card ≤ (range (N / m + 1)).card := by
    apply card_le_card_of_injOn (fun x ↦ x / m)
    · intro x hx
      have hx' := (mem_range.mp (mem_filter.mp hx).1).le
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx'))
    · intro x hx y hy he
      have h1 : x % m = r := (mem_filter.mp hx).2
      have h2 : y % m = r := (mem_filter.mp hy).2
      change x / m = y / m at he
      have e := Nat.mod_add_div x m
      rw [h1, he, ← h2, Nat.mod_add_div] at e
      exact e.symm
  simpa using h

/-- Throw out the starts where the first signal is faster than its
representative. This can cost half the starts only when the modulus is 2. -/
def fast (w : Wave) (N : ℕ) : Finset ℕ :=
  if w.m = 2 then fiber N 2 (1 - w.r) else ∅

def slow (w : Wave) (N : ℕ) : Finset ℕ :=
  if 3 ≤ w.m then fiber N w.m w.r else ∅

theorem fast_bound (w : Wave) (N : ℕ) : (w.fast N).card ≤ N / 2 + 1 := by
  unfold fast
  split
  · exact fiber_bound _ _ _ (by decide)
  · simp

theorem slow_bound (w : Wave) (N : ℕ) : (w.slow N).card ≤ N / 3 + 1 := by
  unfold slow
  split
  · rename_i hm
    exact (fiber_bound _ _ _ w.pos).trans (Nat.add_le_add_right (Nat.div_le_div_left hm
      (by decide)) _)
  · simp

theorem not_fast {w : Wave} {N x : ℕ} (hx : x < N) (h : x ∉ w.fast N) :
    w.speed (w.branch x) ≤ w.center := by
  by_cases hm : w.m ≤ 2
  · have h1 : x % w.m = w.r := by
      have := w.pos
      have hr := w.residue
      have h2 : x % 2 < 2 := Nat.mod_lt x (by decide)
      by_cases e : w.m = 2
      · simp [fast, fiber, e, hx] at h
        rw [e]
        omega
      · have e1 : w.m = 1 := by omega
        rw [e1, Nat.mod_one]
        omega
    simp [center, hm, speed, branch, h1]
  · rw [center, if_neg hm]
    exact (w.bounds _).2

theorem not_slow {w : Wave} {N x : ℕ} (hx : x < N) (h : x ∉ w.slow N) :
    w.center ≤ w.speed (w.branch x) := by
  by_cases hm : w.m ≤ 2
  · rw [center, if_pos hm]
    exact (w.bounds _).1
  · have h3 : 3 ≤ w.m := by omega
    simp [slow, fiber, h3, hx] at h
    simp [center, hm, speed, branch, h]

/-- A residue class of sufficiently large modulus can simply be charged to
the error budget. No compactness in the modulus is needed. -/
def single (w : Wave) : Wave where
  m := 1
  r := 0
  pos := by decide
  residue := by decide
  rate := 2 * w.rate
  nonneg := by have := w.nonneg; positivity
  sign _ := w.sign false

theorem single_errors (w : Wave) (u : ℕ → ℕ) (N : ℕ) :
    (w.single.errors u N).card ≤ (w.errors u N).card + (N / w.m + 1) := by
  have sub : w.single.errors u N ⊆ w.errors u N ∪ fiber N w.m w.r := by
    intro x hx
    obtain ⟨hx, ne⟩ := mem_errors.mp hx
    by_cases h : x % w.m = w.r
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr hx, h⟩))
    · have e : w.single.value x = w.value x := by
        simp [value, speed, single, branch, Nat.mod_one, h]
      exact mem_union.mpr (Or.inl (mem_errors.mpr ⟨hx, e ▸ ne⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (fiber_bound _ _ _ w.pos) _))

theorem mono_errors (w : Wave) (u : ℕ → ℕ) {N M : ℕ} (h : N ≤ M) :
    (w.errors u N).card ≤ (w.errors u M).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hx, e⟩ := mem_errors.mp hx
  exact mem_errors.mpr ⟨lt_of_lt_of_le hx h, e⟩

end Wave
end Erdos197

end

/-! ## Compare -/

section
namespace Erdos197.Wave
open Finset

/-- At most one start is spoiled by each combination of a bad location,
two branch labels and one of the 33 test indices. -/
theorem clean_start {N : ℕ} (hn : 100 ≤ N) (w v : Wave) (bad : Finset ℕ)
    (herr : 4096 * bad.card ≤ N) (step : Bool → Bool → ℕ) :
    ∃ x : ℕ, x < N - N / 16 ∧ w.speed (w.branch x) ≤ w.center ∧
      v.center ≤ v.speed (v.branch x) ∧
      ∀ i : ℕ, i ≤ 32 → x + step (w.branch x) (v.branch x) * i ∉ bad := by
  let choices := bad ×ˢ ((univ : Finset Bool) ×ˢ ((univ : Finset Bool) ×ˢ range 33))
  let start (p : ℕ × Bool × Bool × ℕ) := p.1 - step p.2.1 p.2.2.1 * p.2.2.2
  let forbidden := (w.fast N ∪ v.slow N) ∪ choices.image start
  have nbool : (univ : Finset Bool).card = 2 := by decide
  have ch : choices.card = bad.card * 132 := by
    simp only [choices, card_product, nbool, card_range]
  have bound : forbidden.card < (range (N - N / 16)).card := by
    have es : (choices.image start).card ≤ choices.card := card_image_le
    have h1 := card_union_le (w.fast N) (v.slow N)
    have h2 : forbidden.card ≤ (w.fast N ∪ v.slow N).card + (choices.image start).card :=
      card_union_le _ _
    have := w.fast_bound N
    have h3 := v.slow_bound N
    rw [card_range]
    omega
  obtain ⟨x, hx, ok⟩ := not_subset.mp (fun sub ↦ (not_le_of_gt bound) (card_le_card sub))
  have xr := mem_range.mp hx
  have xn : x < N := by omega
  have fro : x ∉ w.fast N ∪ v.slow N := fun e ↦ ok (mem_union.mpr (Or.inl e))
  refine ⟨x, xr, not_fast xn (fun e ↦ fro (mem_union.mpr (Or.inl e))),
    not_slow xn (fun e ↦ fro (mem_union.mpr (Or.inr e))), ?_⟩
  intro i hi he
  apply ok
  apply mem_union.mpr
  right
  refine mem_image.mpr ⟨(x + step (w.branch x) (v.branch x) * i, w.branch x, v.branch x, i),
    ?_, ?_⟩
  · exact mem_product.mpr ⟨he, mem_product.mpr ⟨mem_univ _,
      mem_product.mpr ⟨mem_univ _, mem_range.mpr (by dsimp; omega)⟩⟩⟩
  · simp [start]

/-- The stride is a multiple of P, so both residue branches stay fixed. -/
private theorem step_exists (P N : ℕ) (hp : 0 < P) (_hn : 100 ≤ N)
    (a b : ℝ) (hb : 0 ≤ b) (ha : a * P ≤ 1 / 64) :
    ∃ s : ℕ, P ∣ s ∧ 32 * s ≤ N / 16 ∧
      (128 < (N : ℝ) * (a - b) → ∀ x e : ℕ, ¬∀ i : ℕ, i ≤ 32 →
        (⌊a * (↑(x + s * i) : ℝ)⌋₊ + e) % 2 = ⌊b * (↑(x + s * i) : ℝ)⌋₊ % 2) := by
  by_cases big : 128 < (N : ℝ) * (a - b)
  · have hab : b < a := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (sub_nonpos.mpr h)
      linarith
    have hpp : (0 : ℝ) < P := by positivity
    obtain ⟨h, cap, drift⟩ := drift_detected (mul_nonneg hb hpp.le)
      (mul_lt_mul_of_pos_right hab hpp) ha
    have size : 512 * (P * h) ≤ N := by
      have g := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      have z := mul_le_mul_of_nonneg_right big.le
        (show (0 : ℝ) ≤ (P : ℝ) * h by positivity)
      have out : 512 * ((P : ℝ) * h) ≤ N := by linarith
      exact_mod_cast out
    refine ⟨P * h, dvd_mul_right _ _, by omega, ?_⟩
    intro _ x e hits
    have ha0 := hb.trans hab.le
    apply drift (a * x) (b * x) (by positivity) (by positivity) e
    intro i hi
    simpa only [Nat.cast_add, Nat.cast_mul, mul_add, mul_assoc] using hits i hi
  · exact ⟨0, dvd_zero _, by omega, fun h ↦ (big h).elim⟩

theorem compare_centers {u : ℕ → ℕ} {N P : ℕ} (hn : 100 ≤ N) (hp : 0 < P)
    (w v : Wave) (hw : w.m ∣ P) (hv : v.m ∣ P)
    (low : 2 * v.rate * P ≤ 1 / 64)
    (err : 4096 * ((w.errors u N).card + (v.errors u N).card) ≤ N) :
    (N : ℝ) * (v.center - w.center) ≤ 128 := by
  by_contra! gap
  have choices (i j : Bool) := step_exists P N hp hn (v.speed j) (w.speed i)
    (w.nonneg.trans (w.bounds i).1)
    ((mul_le_mul_of_nonneg_right (v.bounds j).2 (Nat.cast_nonneg P)).trans low)
  let s (i j : Bool) := (choices i j).choose
  have hs (i j : Bool) := (choices i j).choose_spec
  have herr := card_union_le (w.errors u N) (v.errors u N)
  obtain ⟨x, hx, h1, h2, clean⟩ := clean_start hn w v (w.errors u N ∪ v.errors u N)
    (by omega) s
  let i := w.branch x
  let j := v.branch x
  obtain ⟨hsP, hsN, no⟩ := hs i j
  have hgap : 128 < (N : ℝ) * (v.speed j - w.speed i) :=
    gap.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub h2 h1) (Nat.cast_nonneg N))
  apply no hgap x (v.sign j + w.sign i)
  intro k hk
  let y := x + s i j * k
  have hsize : s i j * k ≤ 32 * s i j := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hk
  have hy : y < N := by
    change 32 * s i j ≤ N / 16 at hsN
    dsimp [y]
    omega
  have cy : y ∉ w.errors u N ∪ v.errors u N := clean k hk
  have val : v.value y = w.value y := by
    have wf : w.value y = u y :=
      Classical.byContradiction fun e ↦ cy (mem_union.mpr (Or.inl (mem_errors.mpr ⟨hy, e⟩)))
    have vf : v.value y = u y :=
      Classical.byContradiction fun e ↦ cy (mem_union.mpr (Or.inr (mem_errors.mpr ⟨hy, e⟩)))
    exact vf.trans wf.symm
  have wb : w.branch y = i := w.branch_add x k (hw.trans hsP)
  have vb : v.branch y = j := v.branch_add x k (hv.trans hsP)
  unfold value at val
  rw [wb, vb] at val
  change (⌊v.speed j * (y : ℝ)⌋₊ + (v.sign j + w.sign i)) % 2 =
    ⌊w.speed i * (y : ℝ)⌋₊ % 2
  omega

end Erdos197.Wave

end

/-! ## Terminal -/

section
open Filter Topology

namespace Erdos197

/-- An eventual assertion may be tested by passing to a further subsequence
on every strictly increasing sequence. -/
theorem eventually_of_extraction {P : ℕ → Prop}
    (h : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᶠ i in atTop, P (s (t i))) :
    ∀ᶠ (n : ℕ) in atTop, P n := by
  by_contra hn
  have hf : ∃ᶠ n in atTop, ¬P n := by
    apply frequently_atTop.mpr
    intro N
    by_contra hbad
    exact hn (eventually_atTop.mpr ⟨N, fun n hn' ↦ Classical.byContradiction fun e ↦ hbad ⟨n, hn', e⟩⟩)
  obtain ⟨s, hs, bad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨t, _, good⟩ := h s hs
  obtain ⟨i, hi⟩ := good.exists
  exact bad (t i) hi

/-- One-sided bounded drift is enough for the last step of Liu's proof.
The compensated quantity is monotone on each chain n, 2n, 4n, ... -/
theorem dyadic_bound (D : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, D n < ε)
    {n : ℕ} (hn : 0 < n) (drift : ∀ m ≥ n, (m : ℝ) * (D m - D (2 * m)) ≤ C) :
    (n : ℝ) * D n ≤ 2 * C := by
  let F (m : ℕ) := D m - 2 * C / m
  have advance (m : ℕ) (hm : n ≤ m) : F m ≤ F (2 * m) := by
    have hpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hn hm)
    have h := drift m hm
    dsimp only [F]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    linarith
  have reach (k : ℕ) : ∃ m ≥ n, k ≤ m ∧ F n ≤ F m := by
    induction k with
    | zero => exact ⟨n, le_rfl, Nat.zero_le _, le_rfl⟩
    | succ k ih =>
      obtain ⟨m, hm, hk, hf⟩ := ih
      exact ⟨2 * m, by omega, by omega, hf.trans (advance m hm)⟩
  by_contra! h
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : 0 < F n := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hpos).mpr
    linarith
  obtain ⟨k, hk⟩ := eventually_atTop.mp (small (F n) hf)
  obtain ⟨m, _, hm, hfm⟩ := reach k
  have upper : F m ≤ D m := sub_le_self _ (by positivity)
  exact (not_lt_of_ge (hfm.trans upper)) (hk m hm)

/-- Only a bounded error in units of inverse length is needed. The same
centre must work at the two scales, but it can depend on the extraction. -/
def PairedPeaks (D : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ s : ℕ → ℕ, StrictMono s →
    ∃ (t : ℕ → ℕ) (b : ℕ → ℝ), StrictMono t ∧
      Tendsto b atTop (𝓝 0) ∧ Tendsto (fun i ↦ (s (t i) : ℝ) * b i) atTop atTop ∧
      ∀ᶠ i in atTop, |(s (t i) : ℝ) * (D (s (t i)) - b i)| ≤ C ∧
        |(s (t i) : ℝ) * (D (2 * s (t i)) - b i)| ≤ C

theorem no_paired_peaks (D : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C) (h : PairedPeaks D C) :
    False := by
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ (n : ℕ) in atTop, D n < ε := by
    apply eventually_of_extraction
    intro s hs
    obtain ⟨t, b, ht, hb, _, fit⟩ := h s hs
    refine ⟨t, ht, ?_⟩
    have grow : Tendsto (fun i ↦ (s (t i) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hs.comp ht).tendsto_atTop
    filter_upwards [fit, (tendsto_order.mp hb).2 (ε / 2) (by linarith),
      grow.eventually (eventually_gt_atTop (2 * C / ε))] with i hi hi' hi''
    have hu := (abs_le.mp hi.1).2
    have hl := (div_lt_iff₀ he).mp hi''
    have hp : (0 : ℝ) ≤ s (t i) := by positivity
    by_contra! hge
    have ha := mul_le_mul_of_nonneg_left (show ε / 2 ≤ D (s (t i)) - b i by linarith) hp
    linarith
  have tail : ∀ᶠ (n : ℕ) in atTop, 4 * C < (n : ℝ) * D n ∧
      (n : ℝ) * (D n - D (2 * n)) ≤ 2 * C := by
    apply eventually_of_extraction
    intro s hs
    obtain ⟨t, b, ht, _, grow, fit⟩ := h s hs
    refine ⟨t, ht, ?_⟩
    filter_upwards [fit, grow.eventually (eventually_gt_atTop (5 * C))] with i hi hg
    have ha := abs_le.mp hi.1
    have hb := abs_le.mp hi.2
    constructor <;> linarith
  obtain ⟨n, hn⟩ := eventually_atTop.mp (tail.and (eventually_gt_atTop 0))
  have bound := dyadic_bound D (show 0 ≤ 2 * C by positivity) small (hn n le_rfl).2
    (fun m hm ↦ (hn m hm).1.2)
  linarith [(hn n le_rfl).1.1]

end Erdos197

end

/-! ## Extraction -/

section
open Filter Topology

namespace Erdos197

/-- An asymptotic model of a word along an extraction of every sequence.
We use zero-based locations. The factors of two in the phase are folded
into the rate, so the square wave uses parity of a floor. -/
def SquareApprox (u : ℕ → ℕ) : Prop :=
  ∀ s : ℕ → ℕ, StrictMono s →
    ∃ (t : ℕ → ℕ) (w : ℕ → Wave), StrictMono t ∧
      Tendsto (fun i ↦ (w i).rate) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ (s (t i) : ℝ) * (w i).rate) atTop atTop ∧
      ∀ᶠ i in atTop, 65536 * ((w i).errors u (s (t i))).card ≤ s (t i)

namespace Wave

structure Fits (u : ℕ → ℕ) (n : ℕ) (w : Wave) : Prop where
  modulus : w.m ≤ 65536
  small : w.rate ≤ 1 / 1000000000000
  many : 300 ≤ (n : ℝ) * w.rate
  few : 16384 * (w.errors u n).card ≤ n

theorem trim {u : ℕ → ℕ} {n : ℕ} (hn : 65536 ≤ n) (w : Wave)
    (low : w.rate ≤ 1 / 2000000000000) (high : 300 ≤ (n : ℝ) * w.rate)
    (err : 65536 * (w.errors u n).card ≤ n) :
    ∃ v : Wave, Fits u n v ∧ v.center ≤ 2 * w.rate := by
  by_cases h : w.m ≤ 65536
  · exact ⟨w, ⟨h, by linarith, high, by omega⟩, w.center_bounds.2⟩
  · refine ⟨w.single, ⟨by change 1 ≤ 65536; decide, ?_, ?_, ?_⟩, ?_⟩
    · change 2 * w.rate ≤ _
      linarith
    · change 300 ≤ (n : ℝ) * (2 * w.rate)
      linarith
    · have := w.single_errors u n
      have hd : n / w.m ≤ n / 65536 := Nat.div_le_div_left (by omega) (by decide)
      omega
    · simp [center, single]

theorem fits_eventually {u : ℕ → ℕ} (h : SquareApprox u) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ w, Fits u n w ∧ w.center < ε := by
  apply eventually_of_extraction
  intro s hs
  obtain ⟨t, w, ht, small, large, err⟩ := h s hs
  refine ⟨t, ht, ?_⟩
  have l := (hs.comp ht).tendsto_atTop.eventually (eventually_ge_atTop 65536)
  have h1 := (tendsto_order.mp small).2 (1 / 2000000000000) (by norm_num)
  have h2 := (tendsto_order.mp small).2 (ε / 2) (by linarith)
  filter_upwards [l, h1, h2, tendsto_atTop.mp large 300, err] with i hi hi' hi'' hg herr
  obtain ⟨v, fit, cap⟩ := trim hi (w i) hi'.le hg herr
  exact ⟨v, fit, cap.trans_lt (by linarith)⟩

theorem fits_drift {u : ℕ → ℕ} {n : ℕ} (hn : 100 ≤ n) {w v : Wave}
    (hw : Fits u n w) (hv : Fits u (2 * n) v) :
    (n : ℝ) * (w.center - v.center) ≤ 128 := by
  have hp := Nat.mul_pos v.pos w.pos
  refine compare_centers (u := u) hn hp v w (dvd_mul_right _ _) (dvd_mul_left _ _) ?_ ?_
  · have hm := Nat.mul_le_mul hv.modulus hw.modulus
    have cap : ((v.m * w.m : ℕ) : ℝ) ≤ (65536 : ℝ) * 65536 := by exact_mod_cast hm
    have h := mul_le_mul (show 2 * w.rate ≤ (2 : ℝ) * (1 / 1000000000000) from
      mul_le_mul_of_nonneg_left hw.small (by norm_num)) cap (by positivity) (by positivity)
    exact h.trans (by norm_num)
  · have h1 := hw.few
    have h2 := hv.few
    have h3 := v.mono_errors u (show n ≤ 2 * n by omega)
    omega

def centers (u : ℕ → ℕ) (n : ℕ) : Set ℝ := {x | ∃ w, Fits u n w ∧ w.center = x}

theorem center_inf_le {u : ℕ → ℕ} {n : ℕ} {w : Wave} (hw : Fits u n w) :
    sInf (centers u n) ≤ w.center := by
  apply csInf_le _ (show w.center ∈ centers u n from ⟨w, hw, rfl⟩)
  refine ⟨0, ?_⟩
  rintro x ⟨v, _, rfl⟩
  exact v.nonneg.trans v.center_bounds.1

end Wave

open Wave

/-- No word has these square-wave approximants. The proof uses only 33-term
progressions, counting and a compensated dyadic inequality. In particular no
assumption about the convergence of an empirically chosen frequency is made. -/
theorem no_square_approx (u : ℕ → ℕ) : ¬ SquareApprox u := by
  intro h
  let D (n : ℕ) := sInf (centers u n)
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, D n < ε := by
    filter_upwards [fits_eventually h he] with n hn
    obtain ⟨w, hw, hc⟩ := hn
    exact (center_inf_le hw).trans_lt hc
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((fits_eventually h (show (0 : ℝ) < 1 by norm_num)).and (eventually_ge_atTop 100))
  have ex (k : ℕ) (hk : n ≤ k) : (centers u k).Nonempty := by
    obtain ⟨w, hw, _⟩ := (hn k hk).1
    exact ⟨w.center, w, hw, rfl⟩
  have n0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 100) (hn n le_rfl).2
  have np : (0 : ℝ) < n := by positivity
  have large : 300 / (n : ℝ) ≤ D n := by
    apply le_csInf (ex n le_rfl)
    rintro x ⟨w, hw, rfl⟩
    apply (div_le_iff₀ np).mpr
    rw [mul_comm]
    exact hw.many.trans (mul_le_mul_of_nonneg_left w.center_bounds.1 np.le)
  have drift (k : ℕ) (hk : n ≤ k) : (k : ℝ) * (D k - D (2 * k)) ≤ 128 := by
    have kp : (0 : ℝ) < k := by exact_mod_cast n0.trans_le hk
    obtain ⟨w, hw, _⟩ := (hn k hk).1
    have main : D k - 128 / (k : ℝ) ≤ D (2 * k) := by
      apply le_csInf (ex (2 * k) (by omega))
      rintro x ⟨v, hv, rfl⟩
      have h1 : w.center - v.center ≤ 128 / (k : ℝ) := by
        rw [le_div_iff₀ kp, mul_comm]
        exact fits_drift (hn k hk).2 hw hv
      have h2 : D k ≤ w.center := center_inf_le hw
      linarith
    have h3 : D k - D (2 * k) ≤ 128 / (k : ℝ) := by linarith
    rw [mul_comm]
    exact (le_div_iff₀ kp).mp h3
  have bound := dyadic_bound D (by norm_num : (0 : ℝ) ≤ 128) small n0 drift
  linarith [(div_le_iff₀ np).mp large]

end Erdos197

end
