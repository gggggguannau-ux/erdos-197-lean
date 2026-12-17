import CompactModel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import SampleOrders

/-! ## End Count -/

section
namespace Erdos197.EndWord
open Finset

abbrev Word := ℕ → Bool

def bad (v : Word) (l u a : ℕ) : Finset ℕ :=
  (Ico l u).filter fun x ↦ v x ≠ v (x+a)

def anti (v : Word) (l u : ℕ) : Finset ℕ :=
  (Ico l u).filter fun x ↦ v x = v (2*x)

def D (v : Word) (N a : ℕ) := (bad v N (4*N) a).card

def errors (v : Word) (N a : ℕ) := (bad v N (8*N) a).card

def Change (v : Word) (x : ℕ) := v x ≠ v (x+1)

variable {v : Word} {l u a b x N : ℕ}

theorem mem_bad : x ∈ bad v l u a ↔ l ≤ x ∧ x < u ∧ v x ≠ v (x+a) := by
  simp only [bad,mem_filter,mem_Ico,and_assoc]

theorem mem_anti : x ∈ anti v l u ↔ l ≤ x ∧ x < u ∧ v x = v (2*x) := by
  simp only [anti,mem_filter,mem_Ico,and_assoc]

theorem find_change (h : v x ≠ v (x+a)) :
    ∃ b, x ≤ b ∧ b < x+a ∧ Change v b := by
  induction a with
  | zero => exact False.elim (h rfl)
  | succ a ih =>
    by_cases c : v x = v (x+a)
    · exact ⟨x+a,by omega,by omega,fun e ↦ h (c.trans e)⟩
    obtain ⟨b,l,r,e⟩ := ih c
    exact ⟨b,l,by omega,e⟩

def entries (v : Word) (N : ℕ) (c : Bool) :=
  (Ico N (4*N)).filter fun x ↦ v x = c

theorem many_entries (e : 4 * (anti v N (2*N)).card ≤ N) (c : Bool) :
    N ≤ 4 * (entries v N c).card := by
  let G := Ico N (2*N) \ anti v N (2*N)
  have many : N ≤ G.card + (anti v N (2*N)).card := by
    have bound := card_le_card_sdiff_add_card (s := Ico N (2*N)) (t := anti v N (2*N))
    rw [Nat.card_Ico] at bound
    unfold G
    omega
  let f (x) := if v x = c then x else 2*x
  have le : G.card ≤ (entries v N c).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨i,o⟩ := mem_sdiff.mp hx
      obtain ⟨l,r⟩ := mem_Ico.mp i
      have ne : v x ≠ v (2*x) := fun eq ↦ o (mem_anti.mpr ⟨l,r,eq⟩)
      have all {a b c : Bool} (h : a ≠ b) (n : a ≠ c) : b = c := by decide +revert
      apply mem_filter.mpr
      unfold f
      split
      · rename_i hc
        exact ⟨mem_Ico.mpr ⟨l,by omega⟩,hc⟩
      · rename_i hc
        exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,all ne hc⟩
    intro x hx y hy eq
    obtain ⟨lx,rx⟩ := mem_Ico.mp (mem_sdiff.mp hx).1
    obtain ⟨ly,ry⟩ := mem_Ico.mp (mem_sdiff.mp hy).1
    unfold f at eq
    split at eq <;> split at eq <;> omega
  omega

end Erdos197.EndWord

end

/-! ## End Large -/

section
namespace Erdos197.EndWord
open Finset
variable {v : Word} {N : ℕ}

/-- Count cross-colour pairs by their smaller endpoint and their distance. -/
theorem cross_pairs (v : Word) (N : ℕ) :
    (entries v N true).card * (entries v N false).card ≤
      ∑ a ∈ range (3*N), D v N a := by
  let U := entries v N true ×ˢ entries v N false
  let B (a) := bad v N (4*N) a
  let g (p : ℕ × ℕ) : Σ _ : ℕ, ℕ :=
    if p.1 < p.2 then ⟨p.2-p.1,p.1⟩ else ⟨p.1-p.2,p.2⟩
  have info (p : ℕ × ℕ) (h : p ∈ U) :
      N ≤ p.1 ∧ p.1 < 4*N ∧ N ≤ p.2 ∧ p.2 < 4*N ∧
      v p.1 = true ∧ v p.2 = false ∧ p.1 ≠ p.2 := by
    obtain ⟨u,w⟩ := mem_product.mp h
    obtain ⟨l,up⟩ := mem_Ico.mp (mem_filter.mp u).1
    obtain ⟨m,vp⟩ := mem_Ico.mp (mem_filter.mp w).1
    have ct := (mem_filter.mp u).2
    have cf := (mem_filter.mp w).2
    exact ⟨l,up,m,vp,ct,cf,fun e ↦ by rw [e,cf] at ct; contradiction⟩
  have count : U.card ≤ ((range (3*N)).sigma (fun a ↦ (B a : Finset ℕ))).card := by
    apply card_le_card_of_injOn g
    · intro p hp
      obtain ⟨l,u,m,w,ct,cf,ne⟩ := info p hp
      unfold g
      split
      · apply mem_sigma.mpr
        exact ⟨mem_range.mpr (by dsimp; omega),mem_bad.mpr
          ⟨l,u,show v p.1 ≠ v (p.1+(p.2-p.1)) by rw [Nat.add_sub_of_le (by omega),ct,cf]; decide⟩⟩
      · apply mem_sigma.mpr
        exact ⟨mem_range.mpr (by dsimp; omega),mem_bad.mpr
          ⟨m,w,show v p.2 ≠ v (p.2+(p.1-p.2)) by rw [Nat.add_sub_of_le (by omega),cf,ct]; decide⟩⟩
    intro p hp q hq eq
    obtain ⟨_,_,_,_,pt,pf,_⟩ := info p hp
    obtain ⟨_,_,_,_,qt,qf,_⟩ := info q hq
    have n₁ : p.1 ≠ q.2 := fun e ↦ by rw [e,qf] at pt; contradiction
    have n₂ : p.2 ≠ q.1 := fun e ↦ by rw [e,qt] at pf; contradiction
    have fst := congrArg Sigma.fst eq
    have snd := congrArg (fun r : Σ _ : ℕ, ℕ ↦ r.2) eq
    by_cases a : p.1 < p.2 <;> by_cases b : q.1 < q.2 <;>
      simp only [g,a,b,if_true,if_false] at fst snd <;> exact Prod.ext (by omega) (by omega)
  simpa only [U,B,D,card_product,card_sigma] using count

theorem large_shift (np : 0 < N) (anti_ok : 4*(anti v N (2*N)).card ≤ N) :
    ∃ a < 3*N, N ≤ 64*D v N a := by
  obtain ⟨a,ha,maximal⟩ := exists_max_image (range (3*N)) (D v N)
    (nonempty_range_iff.mpr (by omega))
  refine ⟨a,mem_range.mp ha,?_⟩
  have le : ∑ d ∈ range (3*N), D v N d ≤ ∑ _d ∈ range (3*N), D v N a :=
    sum_le_sum maximal
  rw [sum_const,card_range,nsmul_eq_mul] at le
  have lo := Nat.mul_le_mul (many_entries anti_ok true) (many_entries anti_ok false)
  have hi := (cross_pairs v N).trans le
  apply Nat.le_of_mul_le_mul_left _ np
  nlinarith [Nat.zero_le (N*D v N a)]

end Erdos197.EndWord

end

/-! ## End Ready -/

section
namespace Erdos197.EndWord
open Finset

/-- The parameter K controls both the smallest relative scale and the
permitted number of errors. -/
structure Ready (v : Word) (N K : ℕ) : Prop where
  big : K ≤ N
  unit : K*K*errors v N 1 ≤ N
  flip : K*K*(anti v (N/K) (8*N)).card ≤ N
  periodic : ∀ b, N/K ≤ b → b < 8*N → Change v b → K*K*errors v N b ≤ N

variable {N K : ℕ} {v : Word}

theorem division_bounds (kp : 0 < K) (big : K ≤ N) :
    0 < N/K ∧ K*(N/K) ≤ N ∧ N < 2*K*(N/K) := by
  have b := (Nat.le_div_iff_mul_le kp).mpr (by simpa using big : 1*K ≤ N)
  have m := Nat.div_add_mod N K
  have e := Nat.mod_lt N kp
  have u := Nat.mul_le_mul_left K b
  rw [Nat.mul_one] at u
  rw [Nat.mul_assoc 2]
  omega

theorem Ready.anti_bound (r : Ready v N K) (k : 4 ≤ K) :
    4*(anti v N (2*N)).card ≤ N := by
  have h : anti v N (2*N) ⊆ anti v (N/K) (8*N) := by
    intro x hx
    obtain ⟨l,u,c⟩ := mem_anti.mp hx
    exact mem_anti.mpr ⟨(Nat.div_le_self N K).trans l,by omega,c⟩
  exact (Nat.mul_le_mul (show 4 ≤ K*K by nlinarith) (card_le_card h)).trans r.flip

theorem Ready.small_change (r : Ready v N K) (k : 4 ≤ K) :
    ∃ b, N ≤ K*b ∧ K*b ≤ 8*N ∧ K*K*errors v N b ≤ N := by
  obtain ⟨p,d,u⟩ := division_bounds (by omega : 0 < K) r.big
  let L := N/K
  have nl : L ≤ N := Nat.div_le_self N K
  have ex : ∃ x ∈ Ico (2*L) (4*L), v x ≠ v (2*x) := by
    by_contra! fail
    have h : Ico (2*L) (4*L) ⊆ anti v (N/K) (8*N) := by
      intro x hx
      obtain ⟨a,b⟩ := mem_Ico.mp hx
      exact mem_anti.mpr ⟨show L ≤ x by omega,by omega,fail x hx⟩
    have bound := (Nat.mul_le_mul_left (K*K) (card_le_card h)).trans r.flip
    rw [Nat.card_Ico,show 4*L - 2*L = 2*L by omega] at bound
    have le : 2*K*L ≤ K*K*(2*L) := by
      have m := Nat.le_mul_of_pos_left (K*(2*L)) (by omega : 0 < K)
      nlinarith
    exact (not_le.mpr u) (le.trans bound)
  obtain ⟨x,hx,ne⟩ := ex
  obtain ⟨l,m⟩ := mem_Ico.mp hx
  rw [two_mul] at ne
  obtain ⟨b,xp,up,cb⟩ := find_change ne
  have lo : 2*L ≤ b := by omega
  have hi : b < 8*L := by omega
  refine ⟨b,?_,?_,r.periodic b (show L ≤ b by omega) (by omega) cb⟩
  · apply u.le.trans
    rw [Nat.mul_right_comm, Nat.mul_comm (2*L) K]
    exact Nat.mul_le_mul_left K lo
  calc
    K*b ≤ K*(8*L) := Nat.mul_le_mul_left K hi.le
    _ = 8*(K*L) := Nat.mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ d

end Erdos197.EndWord

end

/-! ## End Step -/

section
namespace Erdos197.EndWord
open Finset
variable {v : Word} {N a b d x : ℕ}

/-- Extend a shift by one copy of a period. -/
theorem shift_step (h : a ≤ 3*N) (b : ℕ) :
    D v N (a+b) ≤ D v N a + errors v N b := by
  let E := bad v N (4*N) (a+b)
  let T := bad v N (4*N) a
  have le : (E \ T).card ≤ errors v N b := by
    apply card_le_card_of_injOn (fun x ↦ x+a)
    · intro x hx
      change x+a ∈ bad v N (8*N) b
      obtain ⟨i,j⟩ := mem_sdiff.mp hx
      obtain ⟨l,u,c⟩ := mem_bad.mp i
      have eq : v x = v (x+a) := by
        by_contra wrong
        exact j (mem_bad.mpr ⟨l,u,wrong⟩)
      exact mem_bad.mpr ⟨by omega,by omega,by rwa [← eq,Nat.add_assoc]⟩
    intro x hx y hy eq
    exact Nat.add_right_cancel eq
  have z := card_le_card_sdiff_add_card (s := E) (t := T)
  change E.card ≤ T.card + _
  omega

theorem shift_repeat (hb : a ≤ 3*N) (d : ℕ) (k : ℕ) (eq : a = d+b*k) :
    D v N a ≤ D v N d + k*errors v N b := by
  induction k generalizing a with
  | zero => simp [eq]
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at eq
    rw [eq,Nat.succ_mul]
    have u := ih (a := d+b*k) (by omega) rfl
    have s := shift_step (v := v) (a := d+b*k) (N := N) (by omega) b
    omega

/-- Translate by b=x+d from n-d, losing at most d initial values. -/
theorem shift_back (h : x+d = b) : D v N x ≤ D v N d + d + errors v N b := by
  let E := bad v N (4*N) x
  let I := Ico N (N+d)
  let T := bad v N (4*N) d ∪ bad v N (8*N) b
  have le : (E \ I).card ≤ T.card := by
    apply card_le_card_of_injOn (fun n ↦ n-d)
    · intro n hn
      change n-d ∈ T
      obtain ⟨i,j⟩ := mem_sdiff.mp hn
      obtain ⟨l,u,c⟩ := mem_bad.mp i
      have hi : N+d ≤ n := le_of_not_gt fun g ↦ j (mem_Ico.mpr ⟨l,g⟩)
      by_cases eq : v (n-d) = v n
      · refine mem_union_right _ (mem_bad.mpr ⟨by omega,by omega,?_⟩)
        rwa [eq,show n-d+b = n+x by omega]
      exact mem_union_left _ (mem_bad.mpr
        ⟨by omega,by omega,by rwa [Nat.sub_add_cancel (by omega : d ≤ n)]⟩)
    intro n hn m hm eq
    change n-d = m-d at eq
    have bnd (i) (a : i ∈ E \ I) : N+d ≤ i :=
      le_of_not_gt fun e ↦ (mem_sdiff.mp a).2 (mem_Ico.mpr
        ⟨(mem_bad.mp (mem_sdiff.mp a).1).1,e⟩)
    have := bnd n hn
    have := bnd m hm
    omega
  have hi : T.card ≤ D v N d + errors v N b := card_union_le _ _
  have s := card_le_card_sdiff_add_card (s := E) (t := I)
  have size : I.card = d := by unfold I; rw [Nat.card_Ico]; omega
  change E.card ≤ _
  omega

end Erdos197.EndWord

end

/-! ## End First -/

section
namespace Erdos197.EndWord
open Finset

variable {N K : ℕ} {v : Word}

theorem Ready.short_shift (r : Ready v N K) (k : 32768 ≤ K) :
    ∃ d, N ≤ 128*D v N d ∧ K*d ≤ 8*N := by
  have np := r.big
  obtain ⟨a,ha,da⟩ := large_shift (by omega : 0 < N) (r.anti_bound (by omega))
  obtain ⟨b,bn,bs,be⟩ := r.small_change (by omega)
  have bp : 0 < b := Nat.pos_of_ne_zero (fun eq ↦ by rw [eq,mul_zero] at bn; omega)
  have p : a/b ≤ 3*K := by
    apply Nat.le_of_mul_le_mul_left _ bp
    rw [show b*(3*K) = 3*(K*b) by ring]
    exact (Nat.mul_div_le a b).trans (by omega)
  have step := shift_repeat (v := v) ha.le (a%b) (a/b) (Nat.mod_add_div a b).symm
  have err : 128*(a/b*errors v N b) ≤ N := by
    rw [← Nat.mul_assoc]
    apply le_trans _ be
    exact Nat.mul_le_mul_right _ (by nlinarith)
  exact ⟨a%b,by omega,(Nat.mul_le_mul_left K (Nat.mod_lt a bp).le).trans bs⟩

theorem Ready.shift_witnesses (r : Ready v N K) (k : 32768 ≤ K) :
    ∃ (h : ℕ) (X : Finset ℕ), N ≤ 128*D v N h ∧ K*h ≤ 8*N ∧
      N ≤ 1024*X.card ∧ X ⊆ Ico N (4*N) ∧ ∀ x ∈ X, 512*D v N x ≤ N := by
  obtain ⟨h,hh,hs⟩ := r.short_shift k
  have ex : ∃ d, N ≤ 1024*D v N d := ⟨h,by omega⟩
  let d := Nat.find ex
  have hd : N ≤ 1024*D v N d := Nat.find_spec ex
  have dh : d ≤ h := Nat.find_min' ex (by omega)
  have sh : 4096*h ≤ N := by
    have m := Nat.mul_le_mul_right h k
    omega
  refine ⟨h,bad v N (4*N) d,hh,hs,hd,filter_subset _ _,?_⟩
  intro x hx
  obtain ⟨l,u,diff⟩ := mem_bad.mp hx
  obtain ⟨b,bx,bd,ch⟩ := find_change diff
  have er := r.periodic b ((Nat.div_le_self N K).trans (l.trans bx)) (by omega) ch
  have small : 4096*errors v N b ≤ N :=
    (Nat.mul_le_mul_right _ (show 4096 ≤ K*K by nlinarith)).trans er
  have m : b-x < Nat.find ex := show b-x < d by omega
  have sa : ¬ N ≤ 1024*D v N (b-x) := Nat.find_min ex m
  have step := shift_back (v := v) (N := N) (x := x) (d := b-x) (b := b) (by omega)
  omega

end Erdos197.EndWord

end

/-! ## End Sign -/

noncomputable section
namespace Erdos197.EndWord
open Finset

def sign (v : Word) (n : ℕ) : ℂ := if v n then 1 else -1

theorem sign_norm (v : Word) (n : ℕ) : ‖sign v n‖ = 1 := by
  unfold sign
  split <;> simp

def localCorr (v : Word) (N h x : ℕ) :=
  ∑ n ∈ Ico N (4*N), (sign v n - sign v (n+h)) * sign v (n+x)

private theorem corr_point (v : Word) (n h x : ℕ) :
    2*(if v n ≠ v (n+h) then (1 : ℝ) else 0) -
      4*(if v n ≠ v (n+x) then (1 : ℝ) else 0) ≤
      ((sign v n-sign v (n+h)) * sign v (n+x)).re := by
  unfold sign
  cases v n <;> cases v (n+h) <;> cases v (n+x) <;> norm_num

theorem corr_lower (v : Word) (N h x : ℕ) :
    2*(D v N h : ℝ)-4*(D v N x : ℝ) ≤ (localCorr v N h x).re := by
  have e (a : ℕ) :
      (D v N a : ℝ) = ∑ n ∈ Ico N (4*N), if v n ≠ v (n+a) then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [D,bad]
  rw [localCorr,Complex.re_sum,e h,e x,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun n _ ↦ corr_point v n h x

theorem signed_sum {v : Word} {N h : ℕ} {X : Finset ℕ}
    (dh : N ≤ 128*D v N h)
    (large : N ≤ 1024*X.card) (small : ∀ x ∈ X, 512*D v N x ≤ N) :
    (N : ℝ)^2 ≤ 131072*‖∑ x ∈ X, localCorr v N h x‖ := by
  have all : ∑ _x ∈ X, (N : ℝ) ≤ ∑ x ∈ X, 128*(localCorr v N h x).re := by
    apply sum_le_sum
    intro x hx
    have a : (N : ℝ) ≤ 128*D v N h := by exact_mod_cast dh
    have b : 512*(D v N x : ℝ) ≤ N := by exact_mod_cast small x hx
    linarith [corr_lower v N h x]
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Complex.re_sum] at all
  have L : (N : ℝ) ≤ 1024*X.card := by exact_mod_cast large
  have lt := mul_le_mul_of_nonneg_right L (Nat.cast_nonneg N)
  linarith [Complex.re_le_norm (∑ x ∈ X, localCorr v N h x)]

end Erdos197.EndWord

end

/-! ## End Sums -/

noncomputable section
namespace Erdos197.EndWord
open Finset

def block (f : ℕ → ℂ) (N a : ℕ) := ∑ n ∈ Ico N (4*N), f (n+a)

theorem block_step (f : ℕ → ℂ) (N a : ℕ) :
    block f N (a+1) - block f N a = f (4*N+a)-f (N+a) := by
  have tel (k : ℕ) : (∑ n ∈ range k, (f (n+(a+1)) - f (n+a))) = f (k+a)-f a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,show k+1+a = k+(a+1) by omega]
      ring
  unfold block
  rw [← sum_sub_distrib,sum_Ico_eq_sub _ (by omega : N ≤ 4*N),tel,tel]
  ring

theorem block_dist {f : ℕ → ℂ} {C : ℝ} (bound : ∀ n, ‖f n‖ ≤ C) (N a d : ℕ) :
    ‖block f N (a+d) - block f N a‖ ≤ 2*C*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc,Nat.cast_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (block f N (a+d)) _).trans
    rw [block_step]
    have e := norm_sub_le (f (4*N+(a+d))) (f (N+(a+d)))
    linarith [bound (4*N+(a+d)),bound (N+(a+d))]

def oscSum (v : Word) (N : ℕ) (z : ℂ) (a : ℕ) :=
  block (fun n ↦ sign v n*z^n) N a

variable {z : ℂ}

theorem osc_bound (v : Word) (N : ℕ) (hz : ‖z‖ = 1) (a : ℕ) :
    ‖oscSum v N z a‖ ≤ 3*(N : ℝ) := by
  unfold oscSum block
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,sign_norm,norm_pow,hz,one_pow,sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Ico,show 4*N-N = 3*N by omega]
  exact_mod_cast (show 3*N ≤ 3*N from le_rfl)

theorem osc_dist (v : Word) (N : ℕ) (hz : ‖z‖ = 1) (a d : ℕ) :
    ‖oscSum v N z (a+d) - oscSum v N z a‖ ≤ 2*(d : ℝ) := by
  have e := block_dist (f := fun n ↦ sign v n * z^n)
    (C := 1) (fun n ↦ by simp [sign_norm,norm_pow,hz]) N a d
  rwa [mul_one] at e

theorem osc_between (v : Word) (N : ℕ) (hz : ‖z‖ = 1)
    {a b d : ℕ} (l : a ≤ b+d) (u : b ≤ a+d) :
    ‖oscSum v N z a - oscSum v N z b‖ ≤ 2*(d : ℝ) := by
  rcases le_total a b with h|h
  · have e := osc_dist v N hz a (b-a)
    rw [Nat.add_sub_of_le h,norm_sub_rev] at e
    exact e.trans (by exact_mod_cast (show 2*(b-a) ≤ 2*d by omega))
  have e := osc_dist v N hz b (a-b)
  rw [Nat.add_sub_of_le h] at e
  exact e.trans (by exact_mod_cast (show 2*(a-b) ≤ 2*d by omega))

end Erdos197.EndWord

end

/-! ## End Mask -/

noncomputable section
namespace Erdos197.EndWord
open Finset ZMod

variable {M : ℕ} [NeZero M]

def mask (A : Finset ℕ) (g : ℕ → ℂ) (t : ZMod M) : ℂ :=
  if t.val ∈ A then g t.val else 0

theorem mask_sum {A : Finset ℕ} (bound : ∀ n ∈ A, n < M) (g : ℕ → ℂ) (w : ZMod M → ℂ) :
    ∑ t : ZMod M, mask A g t * w t = ∑ n ∈ A, g n * w (n : ZMod M) := by
  have eq (t : ZMod M) :
      mask A g t * w t = if t.val ∈ A then g t.val * w t else 0 := by
    unfold mask
    split <;> simp
  simp_rw [eq]
  rw [← sum_filter]
  symm
  refine sum_bij (fun n _ ↦ (n : ZMod M)) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_univ _,by rwa [val_natCast_of_lt (bound n hn)]⟩
  · intro n hn k hk e
    have h := congrArg ZMod.val e
    rwa [val_natCast_of_lt (bound n hn),val_natCast_of_lt (bound k hk)] at h
  · intro t ht
    exact ⟨t.val,(mem_filter.mp ht).2,natCast_zmod_val t⟩
  · intro n hn
    rw [val_natCast_of_lt (bound n hn)]

theorem dft_mask {A : Finset ℕ} (bound : ∀ n ∈ A, n < M) (g : ℕ → ℂ) (t : ZMod M) :
    dft (mask A g) t = ∑ n ∈ A, g n * stdAddChar (-t)^n := by
  rw [dft_apply]
  simp only [smul_eq_mul]
  conv_lhs =>
    enter [2,x]
    rw [mul_comm]
  rw [mask_sum bound g (fun x ↦ stdAddChar (-(x*t)))]
  apply sum_congr rfl
  intro n _
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_neg]

theorem char_unit (t : ZMod M) : ‖stdAddChar t‖ = 1 := by
  rw [Limits.tone_zmod,Limits.tone_norm]

end Erdos197.EndWord

end

/-! ## End Fourier -/

noncomputable section
namespace Erdos197.EndWord
open Finset ZMod

variable {M : ℕ} [NeZero M]

def corr (f g u : ZMod M → ℂ) :=
  ∑ n : ZMod M, ∑ x : ZMod M, f n * g x * u (n+x)

theorem corr_dft (f g u : ZMod M → ℂ) :
    (M : ℂ)*corr f g u = ∑ t : ZMod M, dft f t * dft g t * dft u (-t) := by
  have recover (n x : ZMod M) :
      (M : ℂ)*(f n*g x*u (n+x)) =
        ∑ t : ZMod M, (stdAddChar (-(n*t))*f n)*(stdAddChar (-(x*t))*g x)*dft u (-t) := by
    have e := congrFun (dft_dft u) (-(n+x))
    simp only [neg_neg,smul_eq_mul] at e
    rw [dft_apply] at e
    rw [mul_left_comm,← e, mul_sum]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod M))]
    apply sum_congr rfl
    intro t _
    simp only [smul_eq_mul,Equiv.neg_apply]
    rw [show -(-t * -(n+x)) = -(n*t)+ -(x*t) by ring,AddChar.map_add_eq_mul]
    ring
  unfold corr
  rw [mul_sum]
  simp_rw [mul_sum,recover]
  conv_rhs =>
    enter [2,t]
    rw [dft_apply,dft_apply]
  simp only [smul_eq_mul,sum_mul,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]

theorem corr_bound {g u : ZMod M → ℂ} (f : ZMod M → ℂ) {B : ℝ} (bp : 0 ≤ B)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ 1) (hf : ∀ t, ‖dft f t‖ ≤ B) :
    ‖corr f g u‖ ≤ B*M := by
  have eu : ∑ t : ZMod M, ‖dft u (-t)‖ ^ 2 ≤ (M : ℝ)^2 :=
    (Equiv.sum_comp (Equiv.neg (ZMod M)) (fun t ↦ ‖dft u t‖^2)).le.trans
      (Limits.energy_le hu)
  have C : ∑ t, ‖dft g t‖ * ‖dft u (-t)‖ ≤ (M : ℝ)^2 := by
    have e : 2*(∑ t, ‖dft g t‖*‖dft u (-t)‖) ≤
        (∑ t, ‖dft g t‖^2) + (∑ t : ZMod M, ‖dft u (-t)‖^2) := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro t _
      linarith [sq_nonneg (‖dft g t‖ - ‖dft u (-t)‖)]
    linarith [Limits.energy_le hg]
  have pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply (mul_le_mul_iff_right₀ pos).mp
  conv_lhs => lhs; rw [← Complex.norm_natCast M]
  rw [← norm_mul,corr_dft]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := B * ∑ t, ‖dft g t‖ * ‖dft u (-t)‖)
  · rw [mul_sum]
    apply sum_le_sum
    intro t _
    rw [norm_mul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf t) (by positivity)
  exact (mul_le_mul_of_nonneg_left C bp).trans_eq (by ring)

end Erdos197.EndWord

end

/-! ## End Peak -/

noncomputable section
namespace Erdos197.EndWord
open Finset ZMod

def diff (v : Word) (h n : ℕ) := sign v n - sign v (n+h)
def burst (v : Word) (N h : ℕ) (z : ℂ) :=
  ∑ n ∈ Ico N (4*N), diff v h n * z^n

variable {M N : ℕ} {X : Finset ℕ} [NeZero M]

theorem corr_mask (s : 8*N ≤ M) (xsub : X ⊆ Ico N (4*N)) (v : Word) (h : ℕ) :
    corr (mask (Ico N (4*N)) (diff v h)) (mask X (fun _ ↦ 1))
        (fun t : ZMod M ↦ sign v t.val) = ∑ x ∈ X, localCorr v N h x := by
  have b (n : ℕ) (hn : n ∈ Ico N (4*N)) : n < M := by
    have := (mem_Ico.mp hn).2
    omega
  let f : ZMod M → ℂ := mask (Ico N (4*N)) (diff v h)
  let g : ZMod M → ℂ := mask X (fun _ ↦ 1)
  let u (t : ZMod M) := sign v t.val
  change ∑ n, ∑ x, f n*g x*u (n+x) = _
  rw [sum_comm]
  have e (x : ZMod M) : (∑ n, f n*g x*u (n+x)) = g x * ∑ n, f n*u (n+x) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  simp_rw [e]
  rw [show g = mask X (fun _ ↦ 1) from rfl,
    mask_sum (fun i hi ↦ b i (xsub hi)) _ (fun x ↦ ∑ n, f n*u (n+x))]
  apply sum_congr rfl
  intro x hx
  rw [one_mul,show f = mask (Ico N (4*N)) (diff v h) from rfl,
    mask_sum b _ (fun n ↦ u (n+(x : ZMod M)))]
  apply sum_congr rfl
  intro n hn
  have xn := (mem_Ico.mp (xsub hx)).2
  have nn := (mem_Ico.mp hn).2
  unfold u
  rw [← Nat.cast_add,val_natCast_of_lt (by omega : n+x < M)]
  rfl

theorem burst_peak {K : ℕ} {v : Word} (r : Ready v N K) (k : 32768 ≤ K) :
    ∃ (h : ℕ) (z : ℂ), K*h ≤ 8*N ∧ ‖z‖ = 1 ∧
      (N : ℝ) ≤ 1310720*‖burst v N h z‖ := by
  obtain ⟨h,X,dh,small,many,sub,all⟩ := r.shift_witnesses k
  let M := 10*N
  have pos : 0 < N := lt_of_lt_of_le (by omega) r.big
  have np : 0 < (N : ℝ) := by positivity
  let _ : NeZero M := ⟨by unfold M; omega⟩
  let f : ZMod M → ℂ := mask (Ico N (4*N)) (diff v h)
  let g : ZMod M → ℂ := mask X (fun _ ↦ 1)
  let u (t : ZMod M) := sign v t.val
  have gb (x : ZMod M) : ‖g x‖ ≤ 1 := by unfold g mask; split <;> simp
  have ub (x : ZMod M) : ‖u x‖ ≤ 1 := (sign_norm _ _).le
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun t ↦ ‖dft f t‖) univ_nonempty
  have bound := corr_bound f (norm_nonneg (dft f t)) gb ub (fun i ↦ ht i (mem_univ _))
  have lo : (N : ℝ)^2 ≤ 131072*‖corr f g u‖ := by
    rw [show corr f g u = _ from corr_mask (M := M) (N := N)
      (by unfold M; omega) sub v h]
    exact signed_sum dh many all
  have b (n : ℕ) (hn : n ∈ Ico N (4*N)) : n < M := by
    have := (mem_Ico.mp hn).2
    unfold M
    omega
  refine ⟨h,_,small,char_unit (-t),?_⟩
  have e : dft f t = burst v N h (stdAddChar (-t)) := dft_mask b _ _
  rw [← e]
  apply (mul_le_mul_iff_right₀ np).mp
  unfold M at bound
  push_cast at bound
  linarith

end Erdos197.EndWord

end

/-! ## End Gap -/

noncomputable section
namespace Erdos197.EndWord
open Finset

def gap (z : ℂ) (i : ℕ) := ‖z^i - 1‖

variable {z : ℂ} {ε : ℝ} {h : ℕ}

theorem gap_dist (hz : ‖z‖ = 1) (n d : ℕ) :
    ‖z^(n+d)-z^n‖ = gap z d := by
  rw [show z^(n+d)-z^n = z^n*(z^d-1) by rw [pow_add]; ring,
    norm_mul,norm_pow,hz,one_pow,one_mul,gap]

theorem gap_two (hz : ‖z‖ = 1) (d : ℕ) : gap z d ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_pow,hz,one_pow]
  norm_num

theorem first_gap (big : ε ≤ gap z h) :
    ∃ d ≤ h, ε ≤ gap z d ∧ ∀ i < d, gap z i < ε := by
  classical
  have ex : ∃ d, ε ≤ gap z d := ⟨h,big⟩
  exact ⟨Nat.find ex,Nat.find_min' ex big,Nat.find_spec ex,
    fun _ hi ↦ not_le.mp (Nat.find_min ex hi)⟩

theorem levels (hz : ‖z‖ = 1) {J : ℕ} (ep : 0 < ε)
    (big : 8*J*ε ≤ gap z h) (small : gap z 1 ≤ ε) :
    ∃ k : Fin J → ℕ, (∀ i, k i ≤ h) ∧
      ∀ i j, i < j → 7*ε ≤ gap z (k j) - gap z (k i) := by
  have hit (i : Fin J) : 8*(i.val : ℝ)*ε ≤ gap z h := by
    have le : (i.val : ℝ) ≤ J := Nat.cast_le.mpr i.isLt.le
    exact (mul_le_mul_of_nonneg_right (by linarith : 8*(i.val : ℝ) ≤ 8*J) ep.le).trans big
  choose k bound reached prior using fun i ↦ first_gap (hit i)
  refine ⟨k,bound,?_⟩
  intro i j ij
  have above : gap z (k i) ≤ 8*(i.val : ℝ)*ε+ε := by
    cases e : k i with
    | zero =>
      have zero : gap z 0 = 0 := by simp [gap]
      rw [zero]
      positivity
    | succ n =>
      have near := prior i n (by omega)
      have tr := norm_sub_le_norm_sub_add_norm_sub (z^(n+1)) (z^n) 1
      rw [gap_dist hz] at tr
      change gap z (n+1) ≤ gap z 1 + gap z n at tr
      linarith
  have inc : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ij)
  nlinarith [reached j,mul_le_mul_of_nonneg_right inc ep.le]

theorem collide {x y i j : ℕ} (hz : ‖z‖ = 1) (e : x+i = y+j) :
    gap z j - gap z i ≤ ‖z^x-z^y‖ := by
  have le := norm_sub_le_norm_sub_add_norm_sub (z^j) (z^i) 1
  have eq : ‖z^j-z^i‖ = ‖z^x-z^y‖ := by
    have a : z^y*(z^j-z^i) = z^i*(z^x-z^y) := by
      have b : z^x*z^i = z^y*z^j := by rw [← pow_add,← pow_add,e]
      linear_combination -b
    have b := congrArg norm a
    simpa only [norm_mul,norm_pow,hz,one_pow,one_mul] using b
  rw [eq] at le
  unfold gap
  linarith

end Erdos197.EndWord

end

/-! ## End Spin -/

noncomputable section
namespace Erdos197.EndWord
open Finset

def peak (v : Word) (N : ℕ) (z : ℂ) := oscSum v N z 0

variable {v : Word} {N : ℕ} {z : ℂ}

theorem shifted_burst (v : Word) (N : ℕ) (z : ℂ) (d : ℕ) :
    burst v N d z * z^d = peak v N z * z^d - oscSum v N z d := by
  unfold burst peak oscSum block
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [Nat.add_zero,pow_add]
  unfold diff
  ring

theorem peak_gap (hz : ‖z‖ = 1) (v : Word) (N d : ℕ) :
    |‖burst v N d z‖ - ‖peak v N z‖ * gap z d| ≤ 2*(d : ℝ) := by
  have dist : ‖(peak v N z * z^d - oscSum v N z d) - peak v N z * (z^d - 1)‖ ≤ 2*(d : ℝ) := by
    rw [show (peak v N z * z^d - oscSum v N z d) - peak v N z * (z^d - 1) =
      peak v N z - oscSum v N z d by ring]
    exact osc_between v N hz (by omega) (by omega)
  have h := (abs_norm_sub_norm_le (peak v N z * z^d - oscSum v N z d)
    (peak v N z * (z^d-1))).trans dist
  rw [← shifted_burst,norm_mul,norm_pow,hz,one_pow,mul_one,norm_mul] at h
  exact h

theorem peak_error (hz : ‖z‖ = 1) (v : Word) (N d : ℕ) :
    ‖oscSum v N z d - peak v N z * z^d‖ ≤ 2*(errors v N d : ℝ) := by
  rw [norm_sub_rev,← shifted_burst,norm_mul,norm_pow,hz,one_pow,mul_one]
  have le : bad v N (4*N) d ⊆ bad v N (8*N) d := by
    intro x hx
    obtain ⟨l,r,h⟩ := mem_bad.mp hx
    exact mem_bad.mpr ⟨l,by omega,h⟩
  unfold burst
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ n ∈ Ico N (4*N), if v n ≠ v (n+d) then (2 : ℝ) else 0)
  · apply sum_le_sum
    intro n _
    rw [norm_mul,norm_pow,hz,one_pow,mul_one]
    split
    · unfold diff
      exact (norm_sub_le _ _).trans (by rw [sign_norm,sign_norm]; norm_num)
    · rename_i e
      simp [diff,sign,not_ne_iff.mp e]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card le)) (by norm_num)

end Erdos197.EndWord

end

/-! ## End Parts -/

noncomputable section
namespace Erdos197.EndWord
open Finset

theorem osc_parts {z : ℂ} (hz : ‖z‖ = 1) (v : Word) (N d : ℕ) :
    ‖∑ n ∈ Ico N (4*N), (sign v n-sign v (n+d)) * oscSum v N z n‖ ≤
      12*(d : ℝ)*N := by
  let A := oscSum v N z
  let f (n) := sign v n * A n
  have bounded (n) : ‖f n‖ ≤ 3*(N : ℝ) := by
    rw [show f n = sign v n*A n by rfl,norm_mul,sign_norm,one_mul]
    exact osc_bound v N hz n
  have tel := block_dist bounded N 0 d
  rw [Nat.zero_add,norm_sub_rev] at tel
  let g (n) := sign v (n+d) * (A (n+d)-A n)
  have rest : ‖∑ n ∈ Ico N (4*N), g n‖ ≤ 3*(N : ℝ)*(2*d) := by
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _n ∈ Ico N (4*N), 2*(d : ℝ))
    · apply sum_le_sum
      intro n _
      unfold g
      rw [norm_mul,sign_norm,one_mul]
      exact osc_dist v N hz n d
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 4*N-N = 3*N by omega]
    push_cast
    exact le_rfl
  have eq : (∑ n ∈ Ico N (4*N), (sign v n-sign v (n+d)) * oscSum v N z n) =
      (block f N 0 - block f N d) + ∑ n ∈ Ico N (4*N), g n := by
    unfold block
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    simp only [f,g,A,Nat.add_zero]
    ring
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add tel rest).trans_eq (by ring))

end Erdos197.EndWord

end

/-! ## End Tracks -/

noncomputable section
namespace Erdos197.EndWord
open Finset

variable {v : Word} {N h d : ℕ} {z : ℂ} {ε : ℝ}

def Tracks (v : Word) (N d : ℕ) (z : ℂ) (ε : ℝ) : Prop :=
  ∀ n ∈ bad v N (4*N) d,
    ‖oscSum v N z n - peak v N z*z^n‖ ≤ 2*ε*‖peak v N z‖

theorem Tracks.close (tr : Tracks v N d z ε) (hz : ‖z‖ = 1)
    (hs : 2*(h : ℝ) < ε*‖peak v N z‖) {x y : ℕ}
    (hx : x ∈ bad v N (4*N) d) (hy : y ∈ bad v N (4*N) d)
    (l : x ≤ y+h) (u : y ≤ x+h) : ‖z^x-z^y‖ < 7*ε := by
  let S := peak v N z
  let F := oscSum v N z
  have a := norm_sub_le_norm_sub_add_norm_sub (S*z^x) (F x) (S*z^y)
  have b := norm_sub_le_norm_sub_add_norm_sub (F x) (F y) (S*z^y)
  have first := tr x hx
  rw [norm_sub_rev] at first
  have pos : 0 < ‖S‖ := by
    by_contra! no
    have e := le_antisymm no (norm_nonneg S)
    change 2*(h : ℝ) < ε*‖S‖ at hs
    rw [e,mul_zero] at hs
    linarith [Nat.cast_nonneg (α := ℝ) h]
  apply (mul_lt_mul_iff_right₀ pos).mp
  rw [← norm_mul,mul_sub]
  unfold S F at *
  linarith [osc_between v N hz l u,tr y hy,Nat.cast_nonneg (α := ℝ) h]

theorem Tracks.weighted (tr : Tracks v N d z ε) (hz : ‖z‖ = 1) :
    ‖burst v N d z‖ * ‖peak v N z‖ ≤
      12*(d : ℝ)*N + (bad v N (4*N) d).card*(4*ε*‖peak v N z‖) := by
  let F := oscSum v N z
  let S := peak v N z
  let R (n : ℕ) := diff v d n * (F n-S*z^n)
  have err : ‖∑ n ∈ Ico N (4*N), R n‖ ≤ (bad v N (4*N) d).card*(4*ε*‖S‖) := by
    have eq : ∑ n ∈ bad v N (4*N) d, R n = ∑ n ∈ Ico N (4*N), R n := by
      apply sum_subset (filter_subset _ _)
      intro n hn no
      have e : v n = v (n+d) := by
        by_contra ne
        exact no (mem_filter.mpr ⟨hn,ne⟩)
      simp [R,diff,sign,e]
    rw [← eq]
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _n ∈ bad v N (4*N) d, 4*ε*‖S‖)
    · apply sum_le_sum
      intro n hn
      have bound : ‖diff v d n‖ ≤ 2 := by
        unfold diff
        exact (norm_sub_le _ _).trans (by rw [sign_norm,sign_norm]; norm_num)
      unfold R
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans
      have e : ‖F n-S*z^n‖ ≤ 2*ε*‖S‖ := tr n hn
      linarith
    rw [sum_const,nsmul_eq_mul]
  have eq : burst v N d z*S = (∑ n ∈ Ico N (4*N), diff v d n * F n) -
      ∑ n ∈ Ico N (4*N), R n := by
    rw [burst,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    unfold R
    ring
  change ‖burst v N d z‖*‖S‖ ≤ _
  rw [← norm_mul,eq]
  exact (norm_sub_le _ _).trans (add_le_add (osc_parts hz v N d) err)

end Erdos197.EndWord

end

/-! ## End Pack -/

noncomputable section
namespace Erdos197.EndWord
open Finset

/-- Distinct phase levels give disjoint translates of a set whose nearby
points have nearly equal phases. -/
theorem pack_levels {N h J : ℕ} {T : Finset ℕ} {z : ℂ} {ε : ℝ}
    (hz : ‖z‖ = 1) (ep : 0 < ε) (big : 8*J*ε ≤ gap z h) (small : gap z 1 ≤ ε)
    (hn : h ≤ N) (sub : T ⊆ Ico N (4*N))
    (close : ∀ x ∈ T, ∀ y ∈ T, x ≤ y+h → y ≤ x+h → ‖z^x-z^y‖ < 7*ε) :
    J * T.card ≤ 4*N := by
  obtain ⟨k,bound,far⟩ := levels hz ep big small
  have clash (i j : Fin J) (ij : i < j) (x y : ℕ) (hx : x ∈ T) (hy : y ∈ T)
      (e : x+k i = y+k j) : False := by
    have := bound i
    have := bound j
    exact (not_le.mpr (close x hx y hy (by omega) (by omega)))
      ((far i j ij).trans (collide hz e))
  let f (p : Fin J × ℕ) := p.2 + k p.1
  have le : (univ ×ˢ T : Finset (Fin J × ℕ)).card ≤ (Ico N (5*N)).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨l,u⟩ := mem_Ico.mp (sub (mem_product.mp hp).2)
      have := bound p.1
      unfold f
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    intro p hp q hq eq
    have m := (mem_product.mp hp).2
    have n := (mem_product.mp hq).2
    unfold f at eq
    rcases lt_trichotomy p.1 q.1 with lt | e | gt
    · exact False.elim (clash _ _ lt _ _ m n eq)
    · rw [e] at eq
      exact Prod.ext e (Nat.add_right_cancel eq)
    · exact False.elim (clash _ _ gt _ _ n m eq.symm)
  simpa only [card_product,card_univ,Fintype.card_fin,Nat.card_Ico,
    show 5*N-N = 4*N by omega] using le

end Erdos197.EndWord

end

/-! ## End Conflict -/

noncomputable section
namespace Erdos197.EndWord
open Finset

variable {v : Word} {N h d : ℕ} {z : ℂ} {ε : ℝ}

theorem track_bound (hz : ‖z‖ = 1) (dh : d ≤ h) (hn : h ≤ N)
    (width : 4*(h : ℝ) ≤ ε*‖peak v N z‖)
    (past : ∀ i < d, gap z i < ε)
    (per : ∀ b, N ≤ b → b < 8*N → Change v b →
      4*(errors v N b : ℝ) ≤ ε*‖peak v N z‖) : Tracks v N d z ε := by
  intro x hx
  obtain ⟨l,u,ne⟩ := mem_bad.mp hx
  obtain ⟨b,xb,bd,ch⟩ := find_change ne
  have small := per b (l.trans xb) (by omega) ch
  have pd : ‖z^b-z^x‖ < ε := by
    have e := gap_dist hz x (b-x)
    rw [Nat.add_sub_of_le xb] at e
    exact e.trans_lt (past _ (by omega))
  have ph : ‖peak v N z*z^b-peak v N z*z^x‖ ≤ ε*‖peak v N z‖ := by
    rw [← mul_sub,norm_mul,mul_comm ε]
    exact mul_le_mul_of_nonneg_left pd.le (norm_nonneg _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (oscSum v N z b) _).trans
  apply (add_le_add (osc_between v N hz (d := h) (by omega : x ≤ b+h)
    (by omega : b ≤ x+h)) (norm_sub_le_norm_sub_add_norm_sub _ (peak v N z*z^b) _)).trans
  linarith [peak_error hz v N b]

theorem conflict_numbers {p a b n x ε : ℝ} (p₀ : 0 < p) (ep : 0 < ε)
    (a₀ : 0 ≤ a) (np : n ≤ 10000000*p) (few : 1000000000*x ≤ 4*n)
    (short : 10000000000*a ≤ ε*p)
    (lo : ε*p ≤ b+2*a) (hi : b*p ≤ 12*a*n+x*(4*ε*p)) : False := by
  have xp : 100*x ≤ 4*p := by linarith
  have g := mul_le_mul_of_nonneg_left np a₀
  have f := mul_le_mul_of_nonneg_right xp (mul_pos ep p₀).le
  have t := mul_le_mul_of_nonneg_right short p₀.le
  have l := mul_le_mul_of_nonneg_right lo p₀.le
  linarith [mul_pos (mul_pos ep p₀) p₀]

theorem conflict (hz : ‖z‖ = 1) (ep : 0 < ε)
    (pp : 0 < ‖peak v N z‖) (np : (N : ℝ) ≤ 10000000*‖peak v N z‖)
    (hn : h ≤ N) (short : 10000000000*(h : ℝ) ≤ ε*‖peak v N z‖)
    (big : 8*1000000000*ε ≤ gap z h) (small : gap z 1 ≤ ε)
    (per : ∀ b, N ≤ b → b < 8*N → Change v b →
      4*(errors v N b : ℝ) ≤ ε*‖peak v N z‖) : False := by
  obtain ⟨d,dh,reached,past⟩ := first_gap (show ε ≤ gap z h by linarith)
  have tr := track_bound hz dh hn (by linarith [Nat.cast_nonneg (α := ℝ) h]) past per
  have width : 2*(h : ℝ) < ε*‖peak v N z‖ := by linarith [mul_pos ep pp]
  have levels' : 8*((1000000000 : ℕ) : ℝ)*ε ≤ gap z h := by push_cast; exact big
  have cnt := pack_levels hz ep levels' small hn
    (show bad v N (4*N) d ⊆ Ico N (4*N) from filter_subset _ _)
    (fun _ hx _ hy ↦ tr.close hz width hx hy)
  have bd := (abs_le.mp (peak_gap hz v N d)).1
  have low := mul_le_mul_of_nonneg_left reached pp.le
  apply conflict_numbers pp ep (Nat.cast_nonneg d) np _ _ _ (tr.weighted hz)
  · exact_mod_cast cnt
  · linarith [show (d : ℝ) ≤ h by exact_mod_cast dh]
  · linarith

end Erdos197.EndWord

end
