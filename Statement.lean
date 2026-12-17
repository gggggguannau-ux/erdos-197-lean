import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Order.OrderIsoNat

/-! ## Model -/

section
/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
The three definitions and the proposition below are adapted from
FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean and
FormalConjectures/ErdosProblems/197.lean. We name the *question*
as a proposition, without postulating either answer.
-/



variable {α : Type*} [AddCommMonoid α]

def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)

namespace Erdos197

def Question : Prop :=
  ∃ A B : Set ℕ, IsCompl A B ∧
    (∃ f : ℕ ≃ A, ¬HasMonotoneAP (Subtype.val ∘ f) 3) ∧
    (∃ g : ℕ ≃ B, ¬HasMonotoneAP (Subtype.val ∘ g) 3)

/-- Positions may be arbitrarily far apart. Both signs of the step are allowed. -/
theorem ap_three (f : ℕ → ℕ) :
    HasMonotoneAP f 3 ↔ ∃ i j k, i < j ∧ j < k ∧ f i + f k = 2 * f j := by
  have r : List.range 3 = [0, 1, 2] := rfl
  constructor
  · rintro ⟨l, ⟨a, d, h⟩, ord⟩
    have hl : l.length = 3 := by
      rcases h with h | h <;> simpa using congrArg List.length h
    obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.mp hl
    simp at ord
    refine ⟨i, j, k, ?_, ?_, ?_⟩
    · omega
    · omega
    · simp [List.IsAPOfLengthWith, r] at h
      omega
  · rintro ⟨i, j, k, hij, hjk, h⟩
    refine ⟨[i, j, k], ?_, by simp [hij, hjk, lt_trans hij hjk]⟩
    by_cases hle : f i ≤ f j
    · refine ⟨f i, f j - f i, Or.inl ?_⟩
      simp [r]
      omega
    · refine ⟨f k, f j - f k, Or.inr ?_⟩
      simp [r]
      omega

/-- The ranks may have gaps. Injectivity is required only within one colour. -/
structure Avoiding where
  color : ℕ → Bool
  pos : ℕ → ℕ
  inj : ∀ {x y}, color x = color y → pos x = pos y → x = y
  avoid : ∀ {x z y}, color x = color z → color y = color z →
    x + y = 2 * z → pos x < pos z → pos z < pos y → False

namespace Avoiding

variable (w : Avoiding)

theorem before {x z y : ℕ} (hx : w.color x = w.color z) (hy : w.color y = w.color z)
    (eq : x + y = 2 * z) : w.pos x < w.pos z ↔ w.pos y < w.pos z := by
  have ne : w.pos y = w.pos z → w.pos x = w.pos z := by
    intro e
    have := w.inj hy e
    exact congrArg w.pos (by omega)
  have ne' : w.pos x = w.pos z → w.pos y = w.pos z := by
    intro e
    have := w.inj hx e
    exact congrArg w.pos (by omega)
  have h := w.avoid hx hy eq
  have g := w.avoid hy hx (by omega)
  constructor
  · intro hlt
    exact lt_of_le_of_ne (le_of_not_gt (h hlt)) (fun e ↦ (ne e).not_lt hlt)
  · intro hlt
    exact lt_of_le_of_ne (le_of_not_gt (g hlt)) (fun e ↦ (ne' e).not_lt hlt)

theorem bounded (c : Bool) (k : ℕ) :
    ∃ N, ∀ x, w.color x = c → w.pos x < k → x < N := by
  induction k with
  | zero => exact ⟨0, by intros; omega⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ t, w.color t = c ∧ w.pos t = k
    · obtain ⟨t, ht, hp⟩ := h
      refine ⟨max N (t + 1), ?_⟩
      intro x hx hpos
      by_cases e : w.pos x = k
      · have := w.inj (hx.trans ht.symm) (e.trans hp.symm)
        omega
      · have := hN x hx (by omega)
        omega
    · refine ⟨N, ?_⟩
      intro x hx hpos
      have : w.pos x ≠ k := fun e ↦ h ⟨x, hx, e⟩
      exact hN x hx (by omega)

theorem early (a : ℕ) : ∃ N, ∀ x ≥ N, w.color x = w.color a → w.pos a < w.pos x := by
  obtain ⟨N, hN⟩ := w.bounded (w.color a) (w.pos a + 1)
  refine ⟨N, ?_⟩
  intro x hx hc
  have := hN x hc
  omega

end Avoiding
end Erdos197

end

/-! ## Ranks -/

section
namespace Erdos197
namespace Avoiding

variable (w : Avoiding)

/-- Reindex from zero on an arbitrary infinite arithmetic progression. -/
def restrict (a d : ℕ) (hd : 0 < d) : Avoiding where
  color n := w.color (a + d * n)
  pos n := w.pos (a + d * n)
  inj := by
    intro x y h e
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (w.inj h e))
  avoid := by
    intro x z y hx hy eq p q
    apply w.avoid hx hy _ p q
    rw [two_mul] at eq
    have h := congrArg (fun t ↦ d * t) eq
    simp only [Nat.mul_add] at h
    omega

theorem not_constant (c : Bool) : ¬ ∀ n, w.color n = c := by
  intro h
  obtain ⟨N, hN⟩ := w.early 0
  have descend (x : ℕ) (hx : N ≤ x) : w.pos (2 * x) < w.pos x :=
    (w.before ((h 0).trans (h x).symm) ((h (2 * x)).trans (h x).symm)
      (by omega)).mp (hN x hx ((h x).trans (h 0).symm))
  have none (k : ℕ) : ∀ x ≥ N, w.pos x = k → False := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx hpos
      exact ih (w.pos (2 * x)) (by rw [← hpos]; exact descend x hx) (2 * x) (by omega) rfl
  exact none (w.pos N) N le_rfl rfl

/-- Every tail of every infinite arithmetic progression contains both colours. -/
theorem recurrent (c : Bool) (a d : ℕ) (hd : 0 < d) (N : ℕ) :
    ∃ n ≥ N, w.color (a + d * n) = c := by
  by_contra h
  apply (w.restrict (a + d * N) d hd).not_constant (!c)
  intro k
  have hne : w.color (a + d * (N + k)) ≠ c :=
    fun e ↦ h ⟨N + k, by omega, e⟩
  rw [Nat.mul_add, ← Nat.add_assoc] at hne
  change w.color (a + d * N + d * k) = !c
  cases c <;> simp at hne ⊢ <;> exact hne

theorem infinite (c : Bool) : Set.Infinite {x | w.color x = c} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, h⟩ := w.recurrent c 0 1 (by decide) (a + 1)
  exact ⟨n, by simpa using h, hn⟩

/-- Sort the occupied ranks in increasing order. Missing ranks are harmless. -/
theorem list_of_class (S : Set ℕ) (c : Bool) (hc : ∀ x, x ∈ S ↔ w.color x = c) :
    ∃ f : ℕ ≃ S, ¬HasMonotoneAP (Subtype.val ∘ f) 3 := by
  have hS : S.Infinite := by
    have : S = {x | w.color x = c} := Set.ext hc
    rw [this]
    exact w.infinite c
  let _ : Infinite S := hS.to_subtype
  let p : S → ℕ := fun x ↦ w.pos x.val
  have col (x : S) : w.color x.val = c := (hc x.val).mp x.property
  have hp : Function.Injective p := by
    intro x y e
    exact Subtype.ext (w.inj ((col x).trans (col y).symm) e)
  let e := Equiv.ofInjective p hp
  let _ : Infinite (Set.range p) := Infinite.of_injective e e.injective
  let o := Nat.Subtype.orderIsoOfNat (Set.range p)
  let f : ℕ ≃ S := o.toEquiv.trans e.symm
  have idx (i : ℕ) : w.pos (f i).val = (o i).val :=
    congrArg Subtype.val (e.apply_symm_apply (o i))
  refine ⟨f, ?_⟩
  rw [ap_three]
  rintro ⟨i, j, k, hij, hjk, eq⟩
  refine w.avoid ((col (f i)).trans (col (f j)).symm)
    ((col (f k)).trans (col (f j)).symm) eq ?_ ?_
  · rw [idx, idx]
    exact o.strictMono hij
  · rw [idx, idx]
    exact o.strictMono hjk

theorem question (w : Avoiding) : Question := by
  let A : Set ℕ := {x | w.color x = true}
  refine ⟨A, Aᶜ, isCompl_compl, w.list_of_class A true (fun _ ↦ Iff.rfl),
    w.list_of_class Aᶜ false ?_⟩
  intro x
  change (¬w.color x = true) ↔ w.color x = false
  simp

end Avoiding

private theorem class_inj {S : Set ℕ} (f : ℕ ≃ S) (p : ℕ → ℕ)
    (hp : ∀ x (hx : x ∈ S), p x = f.symm ⟨x, hx⟩)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (e : p x = p y) : x = y := by
  rw [hp x hx, hp y hy] at e
  exact congrArg Subtype.val (f.symm.injective e)

private theorem class_avoid {S : Set ℕ} (f : ℕ ≃ S) (p : ℕ → ℕ)
    (hp : ∀ x (hx : x ∈ S), p x = f.symm ⟨x, hx⟩)
    (hf : ¬HasMonotoneAP (Subtype.val ∘ f) 3)
    {x z y : ℕ} (hx : x ∈ S) (hz : z ∈ S) (hy : y ∈ S)
    (eq : x + y = 2 * z) (h : p x < p z) (g : p z < p y) : False := by
  apply hf
  rw [ap_three]
  refine ⟨p x, p z, p y, h, g, ?_⟩
  rw [hp x hx, hp y hy, hp z hz]
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using eq

theorem Question.ranks (h : Question) : Nonempty Avoiding := by
  classical
  obtain ⟨A, B, hAB, ⟨f, hf⟩, ⟨g, hg⟩⟩ := h
  obtain rfl := hAB.compl_eq
  let c (x : ℕ) := decide (x ∈ A)
  let p (x : ℕ) := if hx : x ∈ A then f.symm ⟨x, hx⟩ else g.symm ⟨x, hx⟩
  have hp (x) (hx : x ∈ A) : p x = f.symm ⟨x, hx⟩ := dif_pos hx
  have hq (x) (hx : x ∈ Aᶜ) : p x = g.symm ⟨x, hx⟩ := dif_neg hx
  have same {x y} (e : c x = c y) : x ∈ A ↔ y ∈ A := by
    simpa [c] using e
  refine ⟨⟨c, p, ?_, ?_⟩⟩
  · intro x y e r
    by_cases hy : y ∈ A
    · exact class_inj f p hp ((same e).mpr hy) hy r
    · exact class_inj g p hq (mt (same e).mp hy) hy r
  · intro x z y ex ey eq u v
    by_cases hz : z ∈ A
    · exact class_avoid f p hp hf ((same ex).mpr hz) hz ((same ey).mpr hz) eq u v
    · exact class_avoid g p hq hg (mt (same ex).mp hz) hz (mt (same ey).mp hz) eq u v

theorem question_iff_ranks : Question ↔ Nonempty Avoiding :=
  ⟨Question.ranks, fun ⟨w⟩ ↦ w.question⟩

end Erdos197

end
