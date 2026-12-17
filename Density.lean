import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Zorn
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import SampleOrders
import Statement

/-! ## Scale -/

noncomputable section
namespace Erdos197.Density
open Filter Finset

/-- Keeping both the order and the scale lets the onset of an estimate
depend on the particular order, while the estimate itself stays uniform. -/
structure World where
  w : Avoiding
  n : ℕ

abbrev Scale := Ultrafilter World

def Large (U : Scale) : Prop :=
  ∀ f : Avoiding → ℕ, ∀ᶠ (p : World) in U, f p.w ≤ p.n

def Slim (U : Scale) (g : World → ℕ) : Prop :=
  ∀ L : ℕ, ∀ᶠ (p : World) in U, L * g p ≤ p.n

variable {U : Scale} {f g : World → ℕ}

theorem Large.above (h : Large U) (n : ℕ) : ∀ᶠ (p : World) in U, n ≤ p.n :=
  h (fun _ ↦ n)

theorem Large.real (h : Large U) (x : ℝ) : ∀ᶠ (p : World) in U, x < (p.n : ℝ) := by
  obtain ⟨n, hx⟩ := exists_nat_gt x
  filter_upwards [h.above n] with p hp
  exact hx.trans_le (by exact_mod_cast hp)

theorem Large.mult (h : Large U) (x y : ℝ) (hy : 0 < y) :
    ∀ᶠ (p : World) in U, x < y * p.n := by
  filter_upwards [h.real (x/y)] with p hp
  exact (div_lt_iff₀' hy).mp hp

theorem Large.slim (h : Large U) (f : Avoiding → ℕ) :
    Slim U (fun p ↦ f p.w) := fun k ↦ h (fun w ↦ k*f w)

theorem Slim.zero (U : Scale) : Slim U (fun _ ↦ 0) := by
  intro L
  exact Eventually.of_forall (fun _ ↦ by simp)

theorem Slim.mono (hg : Slim U g) (h : ∀ᶠ (p : World) in U, f p ≤ g p) : Slim U f := by
  intro L
  filter_upwards [h, hg L] with p hp h'
  exact (Nat.mul_le_mul_left L hp).trans h'

theorem Slim.add (hf : Slim U f) (hg : Slim U g) : Slim U (fun p ↦ f p + g p) := by
  intro L
  filter_upwards [hf (2*L), hg (2*L)] with p h1 h2
  rw [Nat.mul_assoc] at h1 h2
  rw [Nat.mul_add]
  omega

theorem Slim.mul (hf : Slim U f) (k : ℕ) : Slim U (fun p ↦ k * f p) := by
  intro L
  filter_upwards [hf (L*k)] with p h
  rwa [Nat.mul_assoc] at h

theorem Slim.lt_fraction (hf : Slim U f) (hu : Large U) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ (p : World) in U, (f p : ℝ) < ε * p.n := by
  obtain ⟨L, hL⟩ := exists_nat_gt (1/ε)
  have h1 := (div_lt_iff₀ he).mp hL
  have h0 : 0 < (L : ℝ) := (by positivity : (0 : ℝ) < 1/ε).trans hL
  filter_upwards [hf L, hu.above 1] with p hp hn
  have h2 : (L : ℝ) * f p ≤ p.n := by exact_mod_cast hp
  have h3 : 0 < (p.n : ℝ) := by exact_mod_cast hn
  apply (mul_lt_mul_iff_right₀ h0).mp
  linarith [mul_lt_mul_of_pos_right h1 h3]

theorem not_slim {g : World → ℕ} (h : ¬ Slim U g) :
    ∃ L : ℕ, ∀ᶠ (p : World) in U, p.n < L * g p := by
  obtain ⟨L, hL⟩ := not_forall.mp h
  refine ⟨L, Ultrafilter.frequently_iff_eventually.mp ?_⟩
  intro no
  apply hL
  filter_upwards [no] with p hp
  exact le_of_not_gt hp

theorem Slim.find {S T : World → Finset ℕ}
    (hs : Slim U (fun p ↦ (S p).card)) (ht : ¬Slim U (fun p ↦ (T p).card)) :
    ∀ᶠ (p : World) in U, ∃ x ∈ T p, x ∉ S p := by
  apply Ultrafilter.frequently_iff_eventually.mp
  intro fail
  apply ht
  apply hs.mono
  filter_upwards [fail] with p hp
  apply card_le_card
  intro x hx
  by_contra he
  exact hp ⟨x,hx,he⟩

/-- Integer locations in the open scaled interval. -/
def window (p : World) (a b : ℝ) : Finset ℕ :=
  (range ⌈b * p.n⌉₊).filter fun i ↦ a * p.n < (i : ℝ)

def points (p : World) (c : Bool) (a b : ℝ) : Finset ℕ :=
  (window p a b).filter fun i ↦ p.w.color i = c

theorem mem_window {p : World} {a b : ℝ} {i : ℕ} :
    i ∈ window p a b ↔ a * p.n < (i : ℝ) ∧ (i : ℝ) < b * p.n := by
  simp only [window, mem_filter, mem_range, Nat.lt_ceil, and_comm]

theorem mem_points {p : World} {c : Bool} {a b : ℝ} {i : ℕ} :
    i ∈ points p c a b ↔ (a * p.n < (i : ℝ) ∧ (i : ℝ) < b * p.n) ∧ p.w.color i = c := by
  rw [points, mem_filter, mem_window]

def Scarce (U : Scale) (c : Bool) (a b : ℝ) :=
  Slim U (fun p ↦ (points p c a b).card)

def Support (U : Scale) (c : Bool) (x : ℝ) :=
  0 < x ∧ ∀ a b : ℝ, a < x → x < b → ¬ Scarce U c a b

theorem Scarce.sub {c : Bool} {a b u v : ℝ} (h : Scarce U c a b)
    (hu : a ≤ u) (hv : v ≤ b) : Scarce U c u v := by
  apply Slim.mono h
  apply Eventually.of_forall
  intro p
  apply card_le_card
  intro i hi
  obtain ⟨⟨h1,h2⟩,hc⟩ := mem_points.mp hi
  have hp : (0 : ℝ) ≤ p.n := Nat.cast_nonneg _
  exact mem_points.mpr ⟨⟨(mul_le_mul_of_nonneg_right hu hp).trans_lt h1,
    h2.trans_le (mul_le_mul_of_nonneg_right hv hp)⟩,hc⟩

end Erdos197.Density

end

/-! ## Minimal -/

section
namespace Erdos197.Density
open Filter

def Gap (U : Scale) (c : Bool) (a b : ℝ) :=
  ∀ u v : ℝ, a < u → v < b → Scarce U c u v

def profile (U : Scale) : Set (Bool × ℝ × ℝ) :=
  {t | Gap U t.1 t.2.1 t.2.2}

theorem Large.bind {ι : Type} (V : Ultrafilter ι) {u : ι → Scale}
    (h : ∀ i, Large (u i)) : Large (V.bind u) := by
  intro f
  change ∀ᶠ (i : ι) in V, ∀ᶠ (p : World) in u i, f p.w ≤ p.n
  exact Eventually.of_forall (fun i ↦ h i f)

theorem Gap.bind {ι : Type} {V : Ultrafilter ι} {u : ι → Scale}
    {c : Bool} {a b : ℝ} (h : ∀ᶠ (i : ι) in V, Gap (u i) c a b) : Gap (V.bind u) c a b := by
  intro x y ax yb L
  change ∀ᶠ (i : ι) in V, ∀ᶠ (p : World) in u i, L * (points p c x y).card ≤ p.n
  exact h.mono (fun _ hi ↦ hi x y ax yb L)

def Minimal (U : Scale) := Large U ∧ ∀ V, Large V → profile U ⊆ profile V → profile V ⊆ profile U

/-- Enlarge the family of vacant intervals maximally. This permits subsequent
restrictions to individual residue classes without losing any support. -/
theorem minimal_extension {U : Scale} (h : Large U) :
    ∃ V : Scale, Minimal V ∧ profile U ⊆ profile V := by
  classical
  let M := {s : Set (Bool × ℝ × ℝ) | ∃ V : Scale, Large V ∧ profile V = s}
  have chain : ∀ C ⊆ M, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ B ∈ M, ∀ s ∈ C, s ⊆ B := by
    intro C hC hc hn
    let _ : Nonempty C := hn.to_subtype
    let _ : IsDirectedOrder C := ⟨by
      intro a b
      by_cases eq : a.val = b.val
      · exact ⟨a, le_rfl, (Subtype.ext eq).symm.le⟩
      rcases hc a.property b.property eq with e | e
      · exact ⟨b, e, le_rfl⟩
      · exact ⟨a, le_rfl, e⟩⟩
    have each (i : C) : ∃ V : Scale, Large V ∧ profile V = i.val := hC i.property
    choose u hu hEq using each
    let F : Ultrafilter C := Ultrafilter.of atTop
    refine ⟨profile (F.bind u), ⟨F.bind u, Large.bind F hu, rfl⟩, ?_⟩
    intro s hs t ht
    have ev : ∀ᶠ (i : C) in F, t ∈ profile (u i) := by
      apply Eventually.filter_mono (Ultrafilter.of_le _)
      filter_upwards [eventually_ge_atTop (⟨s, hs⟩ : C)] with i hi
      rw [hEq]
      exact hi ht
    exact Gap.bind (c := t.1) (a := t.2.1) (b := t.2.2) ev
  obtain ⟨s, hsub, ⟨V, hv, rfl⟩, maxV⟩ := zorn_subset_nonempty M chain (profile U) ⟨U,h,rfl⟩
  exact ⟨V, ⟨hv, fun W hw sub ↦ maxV ⟨W,hw,rfl⟩ sub⟩, hsub⟩

end Erdos197.Density

end

/-! ## Support -/

section
namespace Erdos197.Density
open Filter Finset

variable {U : Scale} {c : Bool} {a b : ℝ}

theorem Scarce.empty (U : Scale) (c : Bool) {a b : ℝ} (h : b ≤ a) : Scarce U c a b := by
  apply (Slim.zero U).mono
  apply Eventually.of_forall
  intro p
  have e : points p c a b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨⟨h1,h2⟩,_⟩ := mem_points.mp hx
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg p.n)]
  simp [e]

theorem Scarce.glue {x y : ℝ} (h1 : Scarce U c a x) (h2 : Scarce U c y b)
    (h : y < x) : Scarce U c a b := by
  apply (Slim.add h1 h2).mono
  apply Eventually.of_forall
  intro p
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨⟨l,r⟩,e⟩ := mem_points.mp hi
  apply mem_union.mpr
  by_cases hl : (i : ℝ) < x * p.n
  · exact Or.inl (mem_points.mpr ⟨⟨l,hl⟩,e⟩)
  · have hp : 0 < (p.n : ℝ) := by
      by_contra! he
      have hz := le_antisymm he (Nat.cast_nonneg p.n)
      rw [hz, mul_zero] at r
      exact (not_lt_of_ge (Nat.cast_nonneg i)) r
    exact Or.inr (mem_points.mpr ⟨⟨(mul_lt_mul_of_pos_right h hp).trans_le
      (le_of_not_gt hl),r⟩,e⟩)

/-- Compactness of a closed interval, proved directly using the least upper
bound of the right endpoints covered so far. -/
theorem scarce_closed (ha : 0 < a)
    (miss : ∀ x : ℝ, a ≤ x → x ≤ b → ¬Support U c x) : Scarce U c a b := by
  by_cases h : b ≤ a
  · exact Scarce.empty U c h
  let S := {x : ℝ | a ≤ x ∧ x ≤ b ∧ Scarce U c a x}
  have haS : a ∈ S := ⟨le_rfl, le_of_not_ge h, Scarce.empty U c le_rfl⟩
  have sn : S.Nonempty := ⟨a,haS⟩
  have ub : BddAbove S := ⟨b, fun _ hx ↦ hx.2.1⟩
  let z := sSup S
  have az : a ≤ z := le_csSup ub haS
  have zb : z ≤ b := csSup_le sn (fun _ hx ↦ hx.2.1)
  have gap : ∃ u v, u < z ∧ z < v ∧ Scarce U c u v := by
    by_contra! ng
    exact miss z az zb ⟨ha.trans_le az, fun u v hu hv ↦ ng u v hu hv⟩
  obtain ⟨u,v,hu,hv,hs⟩ := gap
  obtain ⟨t,ht,ut⟩ := exists_lt_of_lt_csSup sn hu
  have e := Scarce.glue ht.2.2 hs ut
  have em : Scarce U c a (min v b) := e.sub le_rfl (min_le_left _ _)
  have mem : min v b ∈ S := ⟨le_min (az.trans hv.le) (az.trans zb), min_le_right _ _,em⟩
  have hm : min v b ≤ z := le_csSup ub mem
  have bv := (min_le_iff.mp hm).resolve_left (not_le_of_gt hv)
  exact e.sub le_rfl (bv.trans hv.le)

theorem window_large (hu : Large U) (ha : 0 < a) (hab : a < b) :
    ¬Slim U (fun p ↦ (window p a b).card) := by
  intro slim
  obtain ⟨p, he, hn⟩ := ((slim.lt_fraction hu
    (show 0 < (b-a)/2 by linarith)).and (hu.mult 2 (b-a) (by linarith))).exists
  let j := ⌊a * (p.n : ℝ)⌋₊ + 1
  have jp : a*p.n < (j : ℝ) := by
    unfold j
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have ju : (j : ℝ) ≤ a*p.n+1 := by
    unfold j
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  let W := window p a b
  have bound : (range (W.card + 1)).card ≤ W.card := by
    apply card_le_card_of_injOn (fun i ↦ j+i)
    · intro i hi
      have hlt : i ≤ W.card := Nat.le_of_lt_succ (mem_range.mp hi)
      have hle : (i : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hlt
      apply mem_window.mpr
      dsimp
      rw [Nat.cast_add]
      change (W.card : ℝ) < (b-a)/2 * p.n at he
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    · intro i _ k _ h
      exact Nat.add_left_cancel h
  rw [card_range] at bound
  omega

theorem cover (hu : Large U) {x : ℝ} (hx : 0 < x) :
    Support U false x ∨ Support U true x := by
  by_contra! h
  have aux (c : Bool) (hn : ¬Support U c x) :
      ∃ u v : ℝ, u < x ∧ x < v ∧ Scarce U c u v := by
    by_contra! ng
    exact hn ⟨hx, fun u v hu hv ↦ ng u v hu hv⟩
  obtain ⟨a,b,ax,xb,h0⟩ := aux false h.1
  obtain ⟨c,d,cx,xd,h1⟩ := aux true h.2
  let u := max (x/2) (max a c)
  let v := min b d
  have pos : 0 < u := (by linarith : 0 < x/2).trans_le (le_max_left _ _)
  have less : u < v := (max_lt (by linarith : x/2 < x) (max_lt ax cx)).trans (lt_min xb xd)
  have z := h0.sub (show a ≤ u from (le_max_left _ _).trans (le_max_right _ _))
    (show v ≤ b from min_le_left _ _)
  have o := h1.sub (show c ≤ u from (le_max_right _ _).trans (le_max_right _ _))
    (show v ≤ d from min_le_right _ _)
  apply window_large hu pos less
  apply (Slim.add z o).mono
  apply Eventually.of_forall
  intro p
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  cases e : p.w.color i
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,e⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,e⟩))

end Erdos197.Density

end

/-! ## Boundary -/

noncomputable section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {c : Bool} {a b : ℝ}

def first (p : World) (a : ℝ) := ⌊a * p.n⌋₊ + 1
def stop (p : World) (b : ℝ) := ⌈b * p.n⌉₊

theorem first_bounds (p : World) (ha : 0 ≤ a) :
    a * p.n < (first p a : ℝ) ∧ (first p a : ℝ) ≤ a * p.n + 1 := by
  rw [first, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _, add_le_add_left (Nat.floor_le (by positivity)) _⟩

theorem stop_bounds (p : World) (hb : 0 ≤ b) :
    b * p.n ≤ (stop p b : ℝ) ∧ (stop p b : ℝ) < b * p.n + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

theorem in_block {p : World} {x : ℕ} (ha : 0 ≤ a) :
    x ∈ window p a b ↔ first p a ≤ x ∧ x < stop p b := by
  rw [mem_window, first, stop, Nat.succ_le_iff, Nat.floor_lt (by positivity), Nat.lt_ceil]

theorem window_bound (p : World) (ha : 0 ≤ a) (hab : a ≤ b) :
    ((window p a b).card : ℝ) ≤ (b-a)*p.n + 1 := by
  have e : window p a b = Ico (first p a) (stop p b) := by
    ext i
    rw [in_block ha, mem_Ico]
  rw [e, Nat.card_Ico]
  by_cases le : first p a ≤ stop p b
  · rw [Nat.cast_sub le]
    linarith [(first_bounds p ha).1, (stop_bounds p (ha.trans hab)).2]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge le), Nat.cast_zero]
    have := sub_nonneg.mpr hab
    positivity

theorem Gap.scarce (h : Gap U c a b) (hu : Large U) (ha : 0 ≤ a) :
    Scarce U c a b := by
  by_cases ba : b ≤ a
  · exact Scarce.empty U c ba
  intro L
  let ε : ℝ := 1 / (16 * ((L : ℝ)+1))
  have ep : 0 < ε := by unfold ε; positivity
  have el : 16*((L : ℝ)+1)*ε = 1 := mul_one_div_cancel (by positivity)
  let δ := min ε ((b-a)/4)
  have dp : 0 < δ := lt_min ep (by linarith)
  have de : δ ≤ ε := min_le_left _ _
  have db : δ ≤ (b-a)/4 := min_le_right _ _
  have mid := h (a+δ) (b-δ) (by linarith) (by linarith)
  filter_upwards [hu.mult 1 δ dp, Slim.lt_fraction mid hu dp] with p hn hm
  let X := window p a (a+2*δ)
  let Y := window p (b-2*δ) b
  let M := points p c (a+δ) (b-δ)
  have sub : points p c a b ⊆ X ∪ Y ∪ M := by
    intro i hi
    obtain ⟨⟨l,r⟩,col⟩ := mem_points.mp hi
    simp only [mem_union]
    by_cases x : (i : ℝ) < (a+2*δ) * p.n
    · exact Or.inl (Or.inl (mem_window.mpr ⟨l,x⟩))
    by_cases y : (b-2*δ)*p.n < (i : ℝ)
    · exact Or.inl (Or.inr (mem_window.mpr ⟨y,r⟩))
    exact Or.inr (mem_points.mpr ⟨⟨by linarith,by linarith⟩,col⟩)
  have cnt := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have fc : ((points p c a b).card : ℝ) ≤ (X.card : ℝ) + Y.card + M.card := by
    exact_mod_cast cnt
  have bx : (X.card : ℝ) ≤ (a+2*δ-a)*p.n+1 := window_bound p ha (by linarith)
  have by' : (Y.card : ℝ) ≤ (b-(b-2*δ))*p.n+1 :=
    window_bound p (by linarith) (by linarith)
  change (M.card : ℝ) < δ*p.n at hm
  have bound : ((points p c a b).card : ℝ) ≤ 16*ε*p.n := by
    linarith [mul_le_mul_of_nonneg_right de (Nat.cast_nonneg p.n)]
  have endb : ((L : ℝ)+1) * (points p c a b).card ≤ p.n := by
    apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (L : ℝ)+1)).trans
    linarith [congrArg (fun z : ℝ ↦ z * p.n) el]
  have last : (L : ℝ) * (points p c a b).card ≤ p.n := by
    linarith [Nat.cast_nonneg (α := ℝ) (points p c a b).card]
  exact_mod_cast last

end Erdos197.Density

end

/-! ## Width -/

noncomputable section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {c : Bool} {a b : ℝ} {q : ℕ}

def width (p : World) (a b : ℝ) (q : ℕ) := (stop p b - first p a) / q

theorem fits (hu : Large U) (ha : 0 ≤ a) (hab : a < b)
    {f : World → ℕ} (hf : Slim U f) :
    ∀ᶠ (p : World) in U, first p a + f p ≤ stop p b := by
  filter_upwards [hu.mult 1 ((b-a)/2) (by linarith),
    hf.lt_fraction hu (by linarith : 0 < (b-a)/2)] with p he hf'
  have h : (first p a : ℝ) + f p ≤ stop p b := by
    linarith [(first_bounds p ha).2, (stop_bounds p (ha.trans hab.le)).1]
  exact_mod_cast h

theorem width_lower (hu : Large U) (ha : 0 ≤ a) (hab : a < b)
    (hq : 0 < q) {f : World → ℕ} (hf : Slim U f) :
    ∀ᶠ (p : World) in U, f p ≤ width p a b q := by
  filter_upwards [fits hu ha hab (hf.mul q)] with p hp
  rw [width, Nat.le_div_iff_mul_le hq, Nat.mul_comm]
  omega

theorem width_upper (hu : Large U) (hb : 0 ≤ b) (q : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ (p : World) in U, width p a b q ≤ C * p.n := by
  obtain ⟨C, hc⟩ := exists_nat_gt (b+1)
  have pos : (0 : ℝ) < C := by linarith
  refine ⟨C,by exact_mod_cast pos,?_⟩
  filter_upwards [hu.mult 1 (C-b) (by linarith)] with p hp
  have h : (stop p b : ℝ) ≤ C * (p.n : ℝ) := by linarith [(stop_bounds p hb).2]
  apply (Nat.div_le_self _ _).trans
  exact (Nat.sub_le _ _).trans (by exact_mod_cast h)

theorem width_end (p : World) (a b : ℝ) (hq : 0 < q) :
    stop p b ≤ first p a + q * width p a b q + q := by
  have h := Nat.mod_add_div (stop p b - first p a) q
  have := Nat.mod_lt (stop p b - first p a) hq
  unfold width
  omega

theorem width_holes (p : World) (ha : 0 ≤ a) (c : Bool) (b : ℝ) (q : ℕ) :
    (holes (p.w.restrict (first p a) 1 (by decide)) c (q*width p a b q)).card ≤
      (points p (!c) a b).card := by
  apply card_le_card_of_injOn (fun i ↦ first p a + i)
  · intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    have hl := (mem_range.mp hi).trans_le (Nat.mul_div_le (stop p b - first p a) q)
    apply mem_filter.mpr
    refine ⟨(in_block ha).mpr ⟨Nat.le_add_right _ _, by dsimp; omega⟩,?_⟩
    change p.w.color (first p a + 1*i) ≠ c at hc
    rw [Nat.one_mul] at hc
    cases c <;> simpa using hc
  · exact fun _ _ _ _ e ↦ Nat.add_left_cancel e

end Erdos197.Density

end

/-! ## Best -/

noncomputable section
namespace Erdos197
open Finset Filter

theorem Code.finite (q : ℕ) : Finite (Code q) := by
  let f : Code q → Fin q → Fin q := fun a i ↦ ⟨a.idx i.val, a.bound _⟩
  apply Finite.of_injective f
  intro a b e
  have eq : a.idx = b.idx := by
    funext i
    have g := congrArg Fin.val (congrFun e ⟨i%q, Nat.mod_lt _ a.positive⟩)
    change a.idx (i%q) = b.idx (i%q) at g
    rwa [a.mod_idx, b.mod_idx] at g
  cases a
  cases b
  congr

theorem Code.exists_pow (h : ℕ) : Nonempty (Code (2^h)) := by
  induction h with
  | zero => exact ⟨Code.unit⟩
  | succ h ih =>
    rw [pow_succ']
    obtain ⟨a⟩ := ih
    exact ⟨Code.join (fun _ ↦ a) 0 (by decide)⟩

theorem best_order {q : ℕ} (h : Nonempty (Code q)) (w : Avoiding) (c : Bool) (l r : ℕ) :
    ∃ (a : Code q) (E : Finset ℕ), SortedBlock w c l r a E ∧
      ∀ (b : Code q) (F : Finset ℕ), SortedBlock w c l r b F → E.card ≤ F.card := by
  classical
  have some : ∃ n, ∃ (a : Code q) (E : Finset ℕ), SortedBlock w c l r a E ∧ E.card = n := by
    obtain ⟨a⟩ := h
    exact ⟨_, a, range r, ⟨fun _ _ lt miss ↦ (miss (mem_range.mpr lt)).elim,
      fun _ _ lt miss ↦ (miss (mem_range.mpr lt)).elim⟩, rfl⟩
  obtain ⟨a,E,he,hn⟩ := Nat.find_spec some
  refine ⟨a,E,he,fun b F hF ↦ ?_⟩
  rw [hn]
  exact Nat.find_min' some ⟨b,F,hF,rfl⟩

theorem SortedBlock.fill {w : Avoiding} {c : Bool} {l r s q : ℕ} {a : Code q}
    {E : Finset ℕ} (h : SortedBlock w c l r a E) (hs : s ≤ r+q) :
    ∃ F : Finset ℕ, SortedBlock w c l s a F ∧ F.card ≤ E.card + q := by
  let B := (range q).image fun i ↦ r+i
  have good (x : ℕ) (hx : x < s) (he : x ∉ E ∪ B) : x < r ∧ x ∉ E := by
    simp only [mem_union, not_or] at he
    refine ⟨?_,he.1⟩
    by_contra! hn
    exact he.2 (mem_image.mpr ⟨x-r,mem_range.mpr (by omega),by omega⟩)
  refine ⟨E ∪ B, ⟨?_,?_⟩, (card_union_le _ _).trans (Nat.add_le_add_left
    (card_image_le.trans (card_range q).le) _)⟩
  · intro x hl hx ex
    exact h.color x hl (good x hx ex).1 (good x hx ex).2
  · intro x hl hx ex y hl' hy ey
    exact h.order x hl (good x hx ex).1 (good x hx ex).2 y hl'
      (good y hy ey).1 (good y hy ey).2

namespace Density
theorem fixed_code {q : ℕ} (U : Scale) (a : World → Code q) :
    ∃ A : Code q, ∀ᶠ (p : World) in U, a p = A := by
  let _ := Code.finite q
  by_contra hn
  have no := not_exists.mp hn
  have ev (A : Code q) : ∀ᶠ (p : World) in U, a p ≠ A := by
    apply Ultrafilter.frequently_iff_eventually.mp
    intro he
    exact no A (he.mono fun _ h ↦ not_not.mp h)
  obtain ⟨p,hp⟩ := (eventually_all.mpr ev).exists
  exact hp (a p) rfl

end Density
end Erdos197

end

/-! ## Reference -/

noncomputable section
namespace Erdos197.Density
open Filter Finset

structure Reference (U : Scale) (c : Bool) (a b : ℝ) (q : ℕ) where
  code : Code q
  errors : World → Finset ℕ
  small : Slim U (fun p ↦ (errors p).card)
  sorted : ∀ᶠ (p : World) in U, SortedBlock p.w c (first p a) (stop p b) code (errors p)

variable {U : Scale} {c : Bool} {a b : ℝ}

theorem reference_exists (hu : Large U) (ha : 0 ≤ a) (hab : a < b)
    (hg : Gap U (!c) a b) (h : ℕ) : Nonempty (Reference U c a b (2^h)) := by
  let q := 2^h
  have hq : 0 < q := by unfold q; positivity
  choose A E ord best using fun p : World ↦
    best_order (Code.exists_pow h) p.w c (first p a) (stop p b)
  obtain ⟨B,hB⟩ := fixed_code U A
  refine ⟨⟨B,E,?_,?_⟩⟩
  · obtain ⟨C,hC,cap⟩ := width_upper (a := a) hu (ha.trans hab.le) q
    intro L
    let T := 2*C*(L+1)
    have ht : 0 < T := by unfold T; positivity
    obtain ⟨K,_,block⟩ := sorted_block h T ht
    have scarce : Slim U (fun p ↦ (points p (!c) a b).card) := hg.scarce hu ha
    filter_upwards [cap, width_lower hu ha hab hq (hu.slim (fun _ ↦ K)),
      width_lower hu ha hab hq (scarce.mul K), hu.above (2*L*q)] with p up hn few tail
    have enough := (Nat.mul_le_mul_left K (width_holes p ha c b q)).trans few
    obtain ⟨D,F,err,good⟩ := block p.w c (first p a) (width p a b q) hn enough
    obtain ⟨G,g,hg'⟩ := good.fill (width_end p a b hq)
    have m := (best p D G g).trans hg'
    have m' := Nat.mul_le_mul_left L m
    rw [Nat.mul_add] at m'
    have bd : 2 * (L * F.card) ≤ p.n := by
      apply Nat.le_of_mul_le_mul_left _ hC
      apply le_trans _ (err.trans up)
      unfold T
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      have e : C * (2*(L*F.card)) = 2*C*L*F.card := by ring
      omega
    change 2*L*2^h ≤ p.n at tail
    rw [Nat.mul_assoc] at tail
    omega
  · filter_upwards [hB] with p hp
    rw [← hp]
    exact ord p

structure Guide (U : Scale) (c : Bool) (a b : ℝ) where
  minimal : Minimal U
  pos : 0 < a
  inc : a < b
  gap : Gap U (!c) a b
  ref : ∀ h : ℕ, Reference U c a b (2^h)

def guide (hu : Minimal U) (ha : 0 < a) (hab : a < b) (hg : Gap U (!c) a b) :
    Guide U c a b :=
  ⟨hu,ha,hab,hg,fun h ↦ Classical.choice (reference_exists hu.1 ha.le hab hg h)⟩

end Erdos197.Density

end

/-! ## Zoom -/

noncomputable section
namespace Erdos197.Density
open Filter Finset

/-- Restrict the order to r+dℕ and change the unit of length by λ. -/
def zoom (r d : ℕ) (hd : 0 < d) (s : ℝ) (p : World) : World :=
  ⟨p.w.restrict r d hd, ⌊s * p.n⌋₊⟩

variable {U : Scale} {r d : ℕ} {s : ℝ}

theorem floor_dominates (hs : 0 < s) :
    ∃ k : ℕ, ∀ m n : ℕ, k*m ≤ n → m ≤ ⌊s * n⌋₊ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/s)
  have h := (div_lt_iff₀ hs).mp hk
  refine ⟨k, ?_⟩
  intro m n e
  apply Nat.le_floor
  have e' : (k : ℝ)*m ≤ n := by exact_mod_cast e
  linarith [mul_le_mul_of_nonneg_left e' hs.le, mul_le_mul_of_nonneg_right h.le
    (Nat.cast_nonneg m)]

theorem Large.zoom (hu : Large U) (r d : ℕ) (hd : 0 < d) (hs : 0 < s) :
    Large (U.map (Density.zoom r d hd s)) := by
  obtain ⟨k, hk⟩ := floor_dominates hs
  intro f
  change ∀ᶠ (p : World) in U, f (p.w.restrict r d hd) ≤ ⌊s * p.n⌋₊
  filter_upwards [hu (fun w ↦ k * f (w.restrict r d hd))] with p hp
  exact hk _ _ hp

theorem Slim.zoom {g : World → ℕ} {hd : 0 < d} (hs : 0 < s)
    (h : Slim U (fun p ↦ g (Density.zoom r d hd s p))) :
    Slim (U.map (Density.zoom r d hd s)) g := by
  obtain ⟨k, hk⟩ := floor_dominates hs
  intro L
  change ∀ᶠ (p : World) in U, L * g (Density.zoom r d hd s p) ≤ ⌊s * p.n⌋₊
  filter_upwards [h (k*L)] with p hp
  rw [Nat.mul_assoc] at hp
  exact hk _ _ hp

theorem Large.zoom_points (hu : Large U) (r d : ℕ) (hd : 0 < d) (hs : 0 < s)
    (c : Bool) {a b x y : ℝ}
    (low : a < d * s * x) (high : (d : ℝ) * s * y < b) :
    ∀ᶠ (p : World) in U, ∀ i ∈ points (Density.zoom r d hd s p) c x y,
      r + d*i ∈ points p c a b := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  filter_upwards [hu.mult ((d : ℝ)*|x|) ((d : ℝ)*s*x-a) (sub_pos.mpr low),
    hu.mult (r + (d : ℝ)*|y|) (b - (d : ℝ)*s*y) (sub_pos.mpr high)] with p hl hh
  intro i hi
  obtain ⟨⟨hx, hy⟩, hc⟩ := mem_points.mp hi
  refine mem_points.mpr ⟨?_, hc⟩
  let n := (⌊s*p.n⌋₊ : ℝ)
  change x * n < (i : ℝ) at hx
  change (i : ℝ) < y * n at hy
  have h1 : n ≤ s*p.n := Nat.floor_le (by positivity)
  have h2 : s*p.n < n+1 := Nat.lt_floor_add_one _
  have err (v : ℝ) : |v * (s*p.n - n)| ≤ |v| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact mul_le_of_le_one_right (abs_nonneg v) (by linarith)
  have e1 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (err x)) dp.le
  have e2 := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) (err y)) dp.le
  rw [Nat.cast_add, Nat.cast_mul]
  constructor
  · linarith [mul_lt_mul_of_pos_left hx dp, Nat.cast_nonneg (α := ℝ) r]
  · linarith [mul_lt_mul_of_pos_left hy dp]

theorem Scarce.zoom {c : Bool} {a b x y : ℝ} (h : Scarce U c a b) (hu : Large U)
    (r d : ℕ) (hd : 0 < d) (hs : 0 < s) (low : a < d*s*x) (high : (d : ℝ)*s*y < b) :
    Scarce (U.map (Density.zoom r d hd s)) c x y := by
  apply Slim.zoom hs
  apply Slim.mono h
  filter_upwards [hu.zoom_points r d hd hs c low high] with p hp
  apply card_le_card_of_injOn (fun i ↦ r+d*i)
  · exact fun i hi ↦ hp i hi
  · exact fun _ _ _ _ e ↦ Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel e)

theorem Gap.zoom {c : Bool} {x y : ℝ} (hu : Large U) (r d : ℕ) (hd : 0 < d) (hs : 0 < s)
    (h : Gap U c (d*s*x) (d*s*y)) :
    Gap (U.map (Density.zoom r d hd s)) c x y := by
  intro u v hu' hv'
  have pos : 0 < (d : ℝ)*s := by positivity
  have low := mul_lt_mul_of_pos_left hu' pos
  have high := mul_lt_mul_of_pos_left hv' pos
  obtain ⟨a, ha, ha'⟩ := exists_between low
  obtain ⟨b, hb, hb'⟩ := exists_between high
  exact (h _ _ ha hb').zoom hu r d hd hs ha' hb

theorem Minimal.same {U : Scale} (h : Minimal U) (r d : ℕ) (hd : 0 < d) :
    profile (U.map (Density.zoom r d hd (1/(d : ℝ)))) = profile U := by
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < (1/(d : ℝ)) := by positivity
  have sub : profile U ⊆ profile (U.map (Density.zoom r d hd (1/(d : ℝ)))) := by
    rintro ⟨c,x,y⟩ hxy
    apply Gap.zoom (x := x) (y := y) h.1 r d hd hs
    rwa [mul_one_div_cancel pos.ne', one_mul, one_mul]
  exact Set.Subset.antisymm (h.2 _ (h.1.zoom r d hd hs) sub) sub

end Erdos197.Density

end

/-! ## No Long -/

section
namespace Erdos197.Density
open Avoiding Sampling Filter Finset

theorem no_long_gap {U : Scale} (h : Large U) {c : Bool} {b : ℝ} (hg : Gap U c 1 b) :
    b ≤ 2 := by
  by_contra! hb
  let e := (b-2)/5
  have he : 0 < e := by dsimp [e]; linarith
  let a := 1+e
  let t := (1+2*e)/2
  let u := 2+4*e
  have ha : 1 < a := by dsimp [a]; linarith
  have ht : 1/2 < t := by dsimp [t]; linarith
  have hu : u < b := by dsimp [u,e]; linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (t/e)
  have h1 := (div_lt_iff₀ he).mp hL
  have Lp : 0 < L := by
    by_contra! le
    rw [show L = 0 by omega, Nat.cast_zero, zero_mul] at h1
    linarith
  obtain ⟨K, hp, bound⟩ := double_density L Lp
  let N (w : Avoiding) := (bound w (!c)).choose
  have err := hg a u ha hu (4*K)
  have le : 0 < (L : ℝ)*e-t := sub_pos.mpr h1
  obtain ⟨p, hN, h2, h3, h4⟩ := ((h (fun w ↦ 4*N w + 8)).and
    ((h.mult ((3 : ℝ)*L) _ le).and ((h.mult 1 e he).and err))).exists
  let x := ⌊a*p.n⌋₊+1
  let m := ⌊t*p.n⌋₊
  have pn : (0 : ℝ) < p.n := by exact_mod_cast (by omega : 0 < p.n)
  have nn : (4 : ℝ)*N p.w + 8 ≤ p.n := by exact_mod_cast hN
  have xl : a*p.n < (x : ℝ) := by
    unfold x
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have xh : (x : ℝ) ≤ a*p.n+1 := by
    unfold x
    rw [Nat.cast_add, Nat.cast_one]
    have : 0 < a := by linarith
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have ml : t*p.n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have tp : 0 < t := by linarith
  have mh : (m : ℝ) ≤ t*p.n := Nat.floor_le (by positivity)
  have xN : N p.w ≤ x := by
    have e1 : (N p.w : ℝ) ≤ x := by linarith [mul_lt_mul_of_pos_right ha pn]
    exact_mod_cast e1
  have mn : p.n ≤ 4*m := by
    have e2 : (p.n : ℝ) ≤ 4*m := by
      linarith [mul_lt_mul_of_pos_right ht pn, Nat.cast_nonneg (α := ℝ) (N p.w)]
    exact_mod_cast e2
  have rel : L*x + m ≤ L*(2*m) := by
    have h5 : 2*t-a = e := by dsimp [t,a]; linarith
    have h6 := congrArg (fun z : ℝ ↦ (L : ℝ) * z * p.n) h5
    have rp : (0 : ℝ) < L := by exact_mod_cast Lp
    have out : (L : ℝ)*x + m ≤ L*(2*(m : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left xh rp.le, mul_lt_mul_of_pos_left ml rp]
    exact_mod_cast out
  have hit := (bound p.w (!c)).choose_spec x xN m (by change N p.w ≤ m; omega) rel
  have up : (x : ℝ) + 2*m < u*p.n := by
    dsimp [a,t] at xh mh
    dsimp [u]
    linarith
  have incl : (missing (p.w.restrict x 1 (by decide)) m (!c)).card ≤ (points p c a u).card := by
    apply card_le_card_of_injOn (fun i ↦ x+i)
    · intro i hi
      obtain ⟨hi, hc⟩ := mem_filter.mp hi
      have hi' : (i : ℝ) < 2*m := by exact_mod_cast mem_range.mp hi
      apply mem_points.mpr
      constructor
      · dsimp
        rw [Nat.cast_add]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
      · change p.w.color (x+1*i) ≠ !c at hc
        rw [Nat.one_mul] at hc
        cases c <;> simpa using hc
    · exact fun _ _ _ _ e ↦ Nat.add_left_cancel e
  have cap := Nat.mul_le_mul_left K incl
  change 4*K*(points p c a u).card ≤ p.n at h4
  rw [Nat.mul_assoc] at h4
  omega

end Erdos197.Density

end

/-! ## Starts -/

section
namespace Erdos197.Starts

/-- A start x is flanked by two starts of the other colour, symmetrically,
and there is no second start of its own colour between them. -/
structure Flanked (S T : ℝ → Prop) (x l r : ℝ) : Prop where
  left : T l
  right : T r
  lt : l < x
  gt : x < r
  mid : l+r = 2*x
  unique : ∀ y, S y → l < y → y < r → y = x

def Bracketed (S T : ℝ → Prop) (x : ℝ) : Prop := ∃ l r, Flanked S T x l r

variable {S T : ℝ → Prop} {x l r a b : ℝ}

theorem meet (disj : ∀ z, S z → T z → False) (_hs : S x)
    (h : Flanked S T x l r) (g : Flanked T S l a b) : b = x := by
  have hr : b < r := by
    rcases lt_trichotomy b r with lt | eq | gt
    · exact lt
    · exact (disj r (eq ▸ g.right) h.right).elim
    · have e := g.unique r h.right (g.lt.trans (h.lt.trans h.gt)) gt
      linarith [h.lt, h.gt]
  exact h.unique b g.right g.gt hr

/-- Equal-distance descent: the argument is local below an arbitrary cutoff. -/
theorem descent {W : ℝ}
    (pos : ∀ z, S z → 0 < z) (_pos' : ∀ z, T z → 0 < z)
    (disj : ∀ z, S z → T z → False)
    (allS : ∀ z, S z → z < W → Bracketed S T z)
    (allT : ∀ z, T z → z < W → Bracketed T S z)
    (hs : S x) (hw : x < W) : False := by
  obtain ⟨l, r, start⟩ := allS x hs hw
  let d := x-l
  have hd : 0 < d := sub_pos.mpr start.lt
  have chain (k : ℕ) : ∃ z, S z ∧ z < W ∧ z + (k : ℝ) * (2*d) = x ∧
      Flanked S T z (z-d) (z+d) := by
    induction k with
    | zero =>
      refine ⟨x, hs, hw, by simp, ?_⟩
      have e1 : x-d = l := by unfold d; linarith
      have e2 : x+d = r := by unfold d; linarith [start.mid]
      rwa [e1, e2]
    | succ k ih =>
      obtain ⟨z, hz, zw, eq, h⟩ := ih
      obtain ⟨y, b, g⟩ := allT (z-d) h.left (by linarith)
      have e := meet disj hz h g
      have ey : y = z - 2*d := by linarith [g.mid]
      have yw : y < W := by linarith
      obtain ⟨u, v, f⟩ := allS y g.left yw
      have ev := meet (fun t ht h' ↦ disj t h' ht) h.left g f
      have e1 : y-d = u := by linarith [f.mid]
      have e2 : y+d = v := by linarith
      refine ⟨y, g.left, yw, ?_, ?_⟩
      · rw [Nat.cast_succ]
        linarith
      · rwa [e1, e2]
  obtain ⟨k, hk⟩ := exists_nat_gt (x/(2*d))
  obtain ⟨z, hz, _, eq, _⟩ := chain k
  have h : x < (k : ℝ) * (2*d) := (div_lt_iff₀ (by linarith)).mp hk
  linarith [pos z hz]

/-- Two T starts with flanks must have an S start between them. -/
theorem between (disj : ∀ z, S z → T z → False)
    (allT : ∀ z, T z → Bracketed T S z) (hl : T l) (hr : T r) (lt : l < r) :
    ∃ z, S z ∧ l < z ∧ z < r := by
  obtain ⟨u, v, h⟩ := allT l hl
  refine ⟨v, h.right, h.gt, ?_⟩
  rcases lt_trichotomy v r with e | e | e
  · exact e
  · exact (disj r (e ▸ h.right) hr).elim
  · have := h.unique r hr (h.lt.trans lt) e
    linarith

/-- Halving gives flanks u and v around x/2. Doubling those flanks
produces the desired bracket of x: any additional S start would halve
to a forbidden T start in (u,v). -/
theorem reflect_halves {W : ℝ}
    (half : ∀ z, S z → z < 2*W → T (z/2))
    (twice : ∀ z, S z → z < W → T (2*z))
    (pos : ∀ z, S z → 0 < z)
    (allT : ∀ z, T z → Bracketed T S z)
    (hs : S x) (hw : x < W) : Bracketed S T x := by
  obtain ⟨u, v, h⟩ := allT _ (half x hs (by linarith [pos x hs]))
  have uv : u < W ∧ v < W := by constructor <;> linarith [h.lt, h.mid, pos u h.left]
  refine ⟨2*u, 2*v, twice u h.left uv.1, twice v h.right uv.2, by linarith [h.lt],
    by linarith [h.gt], by linarith [h.mid], ?_⟩
  intro y hy h1 h2
  have e := h.unique (y/2) (half y hy (by linarith [uv.2])) (by linarith) (by linarith)
  linarith

end Erdos197.Starts

end

/-! ## Gaps -/

section
namespace Erdos197.Starts

/-- Whenever all starts of the second colour are bracketed, a controlled
start of the first colour implies a smaller such start. In fact all starts
near zero would be bracketed, which is impossible by descent. -/
theorem unbracketed {S T : ℝ → Prop}
    (pos : ∀ z, S z → 0 < z) (pos' : ∀ z, T z → 0 < z)
    (disj : ∀ z, S z → T z → False)
    (existsS : ∃ x, S x)
    (rule : ∀ a, S a → ¬Bracketed S T a →
      (∀ z, S z → z < 2*a → T (z/2)) ∧ (∀ z, S z → z < a → T (2*z))) :
    ∃ b, T b ∧ ¬Bracketed T S b := by
  by_contra! h
  obtain ⟨x, hx⟩ := existsS
  have some : ∃ a, S a ∧ ¬Bracketed S T a := by
    by_contra! allS
    exact descent (W := x+1) pos pos' disj (fun z hz _ ↦ allS z hz)
      (fun z hz _ ↦ h z hz) hx (by linarith)
  obtain ⟨a, ha, free⟩ := some
  obtain ⟨half, twice⟩ := rule a ha free
  have ht := half a ha (by linarith [pos a ha])
  obtain ⟨l, r, g⟩ := h _ ht
  exact descent (W := a) pos pos' disj
    (fun _ hz hw ↦ reflect_halves half twice pos h hz hw)
    (fun _ hz _ ↦ h _ hz) g.left (by linarith [g.lt, pos a ha])

/-- Data associated to a maximal pure interval starting at a. The endpoints
of the controlled region are truncated at 0 and 2Ra. A denotes the starts
of this colour, B those of the other. -/
structure Endpoints (A B : ℝ → Prop) (R a l v : ℝ) : Prop where
  ratio : 1 < R
  pos : 0 < a
  left : 0 ≤ l
  lower : l < a
  upper : R*a < v
  right : v ≤ 2*(R*a)
  fromLeft : 0 < l → ∀ b, A b → l < b → R*b < v →
    v ≤ R*(2*b-l)
  fromRight : v < 2*(R*a) → ∀ b, A b → l < b → R*b < v →
    2*(R*b)-v ≤ R*l
  gapLeft : 0 < l → v = R*(2*a-l) → B l
  gapRight : 0 < l → v = R*(2*a-l) → B (2*a-l)

namespace Endpoints
variable {A B : ℝ → Prop} {R a l v : ℝ} (e : Endpoints A B R a l v)
include e

theorem shape (ha : A a) : v = R*(2*a-l) := by
  have rp : 0 < R := lt_trans zero_lt_one e.ratio
  apply le_antisymm
  · rcases e.left.eq_or_lt with h | h
    · rw [← h]
      linarith [e.right]
    · exact e.fromLeft h a ha e.lower e.upper
  · rcases e.right.eq_or_lt with h | h
    · linarith [mul_nonneg rp.le e.left]
    · linarith [e.fromRight h a ha e.lower e.upper]

theorem flanks (ha : A a) (hl : 0 < l) : Bracketed A B a := by
  have eq := e.shape ha
  have rp : 0 < R := lt_trans zero_lt_one e.ratio
  have hv : v < 2*(R*a) := by linarith [mul_pos rp hl]
  refine ⟨l, 2*a-l, e.gapLeft hl eq, e.gapRight hl eq, e.lower, by linarith [e.lower],
    by linarith, ?_⟩
  intro b hb h1 h2
  have h3 : R*b < v := (mul_lt_mul_of_pos_left h2 rp).trans_eq eq.symm
  have h4 := e.fromLeft hl b hb h1 h3
  have h5 := e.fromRight hv b hb h1 h3
  apply (mul_left_cancel₀ rp.ne')
  linarith

end Endpoints
end Erdos197.Starts

end

/-! ## Reflection -/

section
namespace Erdos197.Starts

/-- An open multiplicative interval missing the indicated support. -/
def Vacant (K : ℝ → Prop) (R a : ℝ) : Prop :=
  0 < a ∧ ∀ z, a < z → z < R*a → ¬ K z

def MaxGap (K : ℝ → Prop) (R : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → (∀ z, a < z → z < b → ¬K z) → b ≤ R*a

/-- Points in the controlled interval may not reflect a failed endpoint
across any internal pure interval. -/
def Reflects (A K : ℝ → Prop) (R l v p : ℝ) : Prop :=
  ∀ b, A b → l < b → R*b < v → ∀ z, l < z → z < v →
    2*b < p+z → p+z < 2*(R*b) → ¬ K z

variable {A K : ℝ → Prop} {R a l v : ℝ}

theorem left_bound (hR : 1 < R) (maximal : MaxGap K R) (hl : 0 < l)
    (ref : Reflects A K R l v l) (b : ℝ) (hb : A b) (lb : l < b) (bv : R*b < v) :
    v ≤ R*(2*b-l) := by
  have e : min v (2*(R*b)-l) ≤ R*(2*b-l) := by
    apply maximal _ _ (by linarith)
    intro z h1 h2
    obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
    exact ref b hb lb bv z (by linarith) h3 (by linarith) (by linarith)
  rcases min_le_iff.mp e with out | impossible
  · exact out
  · linarith [mul_lt_mul_of_pos_right hR hl]

theorem right_bound (hR : 1 < R) (maximal : MaxGap K R) (hl : 0 ≤ l)
    (hv : 0 < v) (ref : Reflects A K R l v v)
    (b : ℝ) (hb : A b) (lb : l < b) (bv : R*b < v) :
    2*(R*b)-v ≤ R*l := by
  by_contra! h
  have rp : 0 < R := by linarith
  have h1 : R*(2*b-v) < 2*(R*b)-v := by linarith [mul_lt_mul_of_pos_right hR hv]
  have h2 : R * max l (2*b-v) < 2*(R*b)-v := by
    rcases le_total l (2*b-v) with e | e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e]
  let z0 := (max l (2*b-v) + (2*(R*b)-v)/R)/2
  have f := (lt_div_iff₀' rp).mpr h2
  have lo : max l (2*b-v) < z0 := by dsimp [z0]; linarith
  have hi : z0 < (2*(R*b)-v)/R := by dsimp [z0]; linarith
  have e : 2*(R*b)-v ≤ R*z0 := by
    obtain ⟨h3,h4⟩ := max_lt_iff.mp lo
    apply maximal _ _ (by linarith)
    intro z hz hi'
    exact ref b hb lb bv z (by linarith) (by linarith) (by linarith) (by linarith)
  exact (not_lt_of_ge e) ((lt_div_iff₀' rp).mp hi)

theorem reflection_endpoints (hR : 1 < R) (maximal : MaxGap K R)
    (ha : A a) (pa : 0 < a) (hl : 0 ≤ l) (la : l < a) (av : R*a < v) (vr : v ≤ 2*(R*a))
    (left : 0 < l → Reflects A K R l v l)
    (right : v < 2*(R*a) → Reflects A K R l v v) :
    Endpoints A (Vacant K R) R a l v := by
  have rp : 0 < R := by linarith
  have vp := (mul_pos rp pa).trans av
  refine ⟨hR, pa, hl, la, av, vr, fun h ↦ left_bound hR maximal h (left h),
    fun h ↦ right_bound hR maximal hl vp (right h), ?_, ?_⟩
  · intro pos eq
    have rs := right (by linarith [mul_pos rp pos])
    refine ⟨pos, ?_⟩
    intro z hz hz'
    exact rs a ha la av z hz (by linarith [mul_lt_mul_of_pos_left la rp])
      (by linarith [mul_lt_mul_of_pos_right hR (by linarith : 0 < 2*a-l)]) (by linarith)
  · intro pos eq
    refine ⟨by linarith, ?_⟩
    intro z hz hz'
    exact left pos a ha la av z (by linarith) (by linarith) (by linarith)
      (by linarith [mul_lt_mul_of_pos_right hR pos])

end Erdos197.Starts

end

/-! ## Maximum -/

section
namespace Erdos197.Density
open Filter Starts

variable {U : Scale} {c : Bool} {a b : ℝ}

theorem gap_iff (ha : 0 < a) :
    Gap U c a b ↔ ∀ t, a < t → t < b → ¬Support U c t := by
  constructor
  · intro h t ht ht' s
    obtain ⟨u, hu, hu'⟩ := exists_between ht
    obtain ⟨v, hv, hv'⟩ := exists_between ht'
    exact s.2 u v hu' hv (h u v hu hv')
  · intro h u v hu hv
    exact scarce_closed (ha.trans hu)
      (fun t lt gt ↦ h t (hu.trans_le lt) (gt.trans_lt hv))

theorem Gap.shorten {a' b' : ℝ} (h : Gap U c a b)
    (l : a ≤ a') (r : b' ≤ b) : Gap U c a' b' :=
  fun u v hu hv ↦ h u v (l.trans_lt hu) (hv.trans_le r)

def ratios : Set ℝ := {x | ∃ V : Scale, ∃ d : Bool, Large V ∧ Gap V d 1 x}

theorem normalized (h : Large U) (g : Gap U c a b) (ha : 0 < a) : b/a ∈ ratios := by
  refine ⟨U.map (zoom 0 1 (by decide) a), c, h.zoom _ _ _ ha, ?_⟩
  apply Gap.zoom h 0 1 (by decide) ha
  rwa [Nat.cast_one, one_mul, mul_one, mul_div_cancel₀ _ ha.ne']

theorem upper : BddAbove ratios := by
  refine ⟨2, ?_⟩
  rintro x ⟨v, d, hv, g⟩
  exact no_long_gap hv g

theorem maximal_gap (h : Large U) (c : Bool) : MaxGap (Support U c) (sSup ratios) := by
  intro x y hx miss
  have bound := le_csSup upper (normalized h ((gap_iff hx).mpr miss) hx)
  exact (div_le_iff₀ hx).mp bound

theorem choose_bool {ι : Type} (V : Ultrafilter ι) (f : ι → Bool) :
    ∃ b, ∀ᶠ (i : ι) in V, f i = b := by
  by_cases e : ∀ᶠ (i : ι) in V, f i = true
  · exact ⟨true, e⟩
  · refine ⟨false, Ultrafilter.frequently_iff_eventually.mp ?_⟩
    intro he
    exact e (he.mono (fun i hi ↦ by simpa using hi))

/-- The upper envelope is attained after passing to a limit of scales.
Maximizing the family of missing open intervals makes all later fixed
progression restrictions preserve the support. -/
theorem attain (hn : ratios.Nonempty) :
    ∃ (U : Scale) (c : Bool), Minimal U ∧ Gap U c 1 (sSup ratios) := by
  classical
  let R := sSup ratios
  let I := {t : ℝ // t < R}
  let _ : Nonempty I := ⟨⟨R-1, by linarith⟩⟩
  have each (t : I) : ∃ (V : Scale) (c : Bool), Large V ∧ Gap V c 1 t.val := by
    obtain ⟨x, ⟨V,c,h,g⟩, hx⟩ := exists_lt_of_lt_csSup hn t.property
    exact ⟨V,c,h,g.shorten le_rfl hx.le⟩
  choose U c h g using each
  let F : Ultrafilter I := Ultrafilter.of atTop
  obtain ⟨d, hd⟩ := choose_bool F c
  have hv := Large.bind F h
  have gv : Gap (F.bind U) d 1 R := by
    intro x y hx hy L
    change ∀ᶠ (i : I) in F, ∀ᶠ (p : World) in U i, L * (points p d x y).card ≤ p.n
    obtain ⟨z, hz, hz'⟩ := exists_between hy
    have he : ∀ᶠ (i : I) in F, (⟨z,hz'⟩ : I) ≤ i :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    filter_upwards [hd,he] with i e hi
    rw [← e]
    exact g i x y hx (hz.trans_le hi) L
  obtain ⟨M, hm, sub⟩ := minimal_extension hv
  exact ⟨M, d, hm, sub (show (d,1,R) ∈ profile (F.bind U) from gv)⟩

end Erdos197.Density

end

/-! ## Lanes -/

noncomputable section
namespace Erdos197.Density
open Filter Finset

def lane (p : World) (c : Bool) (a b : ℝ) (r d : ℕ) :=
  (points p c a b).filter fun i ↦ i ≡ r [MOD d]

variable {U : Scale} {c : Bool} {a b t : ℝ}

/-- At a support point of a minimal profile, every prescribed residue
occurs with positive relative frequency in every fixed neighbourhood. -/
theorem lane_dense (h : Minimal U) (ht : Support U c t) (ha : a < t) (hb : t < b)
    (r d : ℕ) (hd : 0 < d) : ¬Slim U (fun p ↦ (lane p c a b r d).card) := by
  intro empty
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < 1/(d : ℝ) := by positivity
  let V := U.map (zoom r d hd (1/(d : ℝ)))
  have gap : (c,a,b) ∈ profile V := by
    intro x y hx hy
    apply Slim.zoom hs
    apply Slim.mono empty
    have lo : a < (d : ℝ)*(1/d)*x := by rwa [mul_one_div_cancel pos.ne', one_mul]
    have hi : (d : ℝ)*(1/d)*y < b := by rwa [mul_one_div_cancel pos.ne', one_mul]
    filter_upwards [h.1.zoom_points r d hd hs c lo hi] with p hp
    apply card_le_card_of_injOn (fun i ↦ r+d*i)
    · intro i e
      exact mem_filter.mpr ⟨hp i e, Nat.add_mul_mod_self_left _ _ _⟩
    · exact fun _ _ _ _ e ↦ Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel e)
  have e : profile V = profile U := h.same r d hd
  rw [e] at gap
  obtain ⟨x, ax, xt⟩ := exists_between ha
  obtain ⟨y, ty, yb⟩ := exists_between hb
  exact ht.2 x y xt ty (gap x y ax yb)

theorem lane_many (h : Minimal U) (ht : Support U c t) (ha : a < t) (hb : t < b)
    (d : ℕ) (hd : 0 < d) {g : World → ℕ} (hg : Slim U g) :
    ∀ᶠ (p : World) in U, ∀ r : ℕ, g p < (lane p c a b r d).card := by
  have each (r : Fin d) :
      ∀ᶠ (p : World) in U, g p < (lane p c a b r.val d).card := by
    obtain ⟨L, hL⟩ := not_slim (lane_dense h ht ha hb r.val d hd)
    filter_upwards [hL, hg L] with p hi he
    exact Nat.lt_of_mul_lt_mul_left (he.trans_lt hi)
  filter_upwards [eventually_all.mpr each] with p hp
  intro r
  have eq : lane p c a b (r%d) d = lane p c a b r d := by
    ext i
    rw [lane, lane, mem_filter, mem_filter]
    simp only [Nat.ModEq, Nat.mod_mod]
  rw [← eq]
  exact hp ⟨r%d, Nat.mod_lt _ hd⟩

theorem disjoint_starts (h : Large U) {R x : ℝ} (hr : 1 < R)
    (h0 : Starts.Vacant (Support U true) R x)
    (h1 : Starts.Vacant (Support U false) R x) : False := by
  have e : x < R*x := by linarith [mul_lt_mul_of_pos_right hr h0.1]
  obtain ⟨t, ht, ht'⟩ := exists_between e
  exact (cover h (h0.1.trans ht)).elim (h1.2 t ht ht') (h0.2 t ht ht')

end Erdos197.Density

end

/-! ## Alternatives -/

section
namespace Erdos197.Code
open Finset
variable {q : ℕ}

theorem inj_residues (a : Code q) {x y : ℕ} (hx : x < q) (hy : y < q)
    (e : a.idx x = a.idx y) : x = y := by
  let f : Fin q → Fin q := fun i ↦ ⟨a.idx i, a.bound _⟩
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨x, hx, he⟩ := a.onto i.val i.isLt
    exact ⟨⟨x, hx⟩, Fin.ext he⟩
  have inj := Finite.injective_iff_surjective.mpr surj
  exact congrArg Fin.val (inj (show f ⟨x,hx⟩ = f ⟨y,hy⟩ from Fin.ext e))

theorem congr (a : Code q) {i j : ℕ} (e : i ≡ j [MOD q]) : a.idx i = a.idx j := by
  rw [← a.mod_idx i, ← a.mod_idx j, show i%q = j%q from e]

/-- A set of six consecutive bins cannot all be within two of a single
specified bin in another order on the same residues. -/
private theorem escape (a b : Code q) (k r : ℕ) (hk : k+6 ≤ q) :
    ∃ x, k ≤ a.idx x ∧ a.idx x < k+6 ∧
      (b.idx x + 3 ≤ b.idx r ∨ b.idx r + 3 ≤ b.idx x) := by
  have choose (j : ℕ) : ∃ x, j < 6 → x < q ∧ a.idx x = k+j := by
    by_cases hj : j < 6
    · obtain ⟨x, hx, he⟩ := a.onto (k+j) (by omega)
      exact ⟨x, fun _ ↦ ⟨hx, he⟩⟩
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  let f (j : ℕ) := (choose j).choose
  have get (j : ℕ) (hj : j < 6) : f j < q ∧ a.idx (f j) = k+j :=
    (choose j).choose_spec hj
  by_contra! bad
  have h (i : ℕ) (hi : i < 6) : b.idx (f i) + 3 > b.idx r ∧ b.idx r + 3 > b.idx (f i) := by
    have := (get i hi).2
    exact bad (f i) (by omega) (by omega)
  have bound : (range 6).card ≤ (range 5).card := by
    apply card_le_card_of_injOn (fun j ↦ b.idx (f j) + 2 - b.idx r)
    · intro i hi
      have := h i (mem_range.mp hi)
      exact mem_range.mpr (by dsimp; omega)
    · intro i hi j hj e
      have h1 := h i (mem_range.mp hi)
      have h2 := h j (mem_range.mp hj)
      obtain ⟨fi, ei⟩ := get i (mem_range.mp hi)
      obtain ⟨fj, ej⟩ := get j (mem_range.mp hj)
      dsimp at e
      have ef := b.inj_residues fi fj (by omega)
      have := congrArg a.idx ef
      omega
  simp at bound

/-- Either the two codes share a rising pair or they have a separated
triple in opposite order. Only 17 bins are needed. -/
theorem alternatives (a b : Code q) (hq : 17 ≤ q) :
    (∃ r t, a.idx r + 3 ≤ a.idx t ∧ b.idx r + 3 ≤ b.idx t) ∨
    (∃ s r t, a.idx s + 3 ≤ a.idx r ∧ a.idx r + 3 ≤ a.idx t ∧
      b.idx t + 3 ≤ b.idx r ∧ b.idx r + 3 ≤ b.idx s) := by
  by_cases common : ∃ r t, a.idx r + 3 ≤ a.idx t ∧ b.idx r + 3 ≤ b.idx t
  · exact Or.inl common
  right
  obtain ⟨r, _, er⟩ := a.onto 8 (by omega)
  obtain ⟨s, _, es, hs⟩ := escape a b 0 r (by omega)
  obtain ⟨t, et, _, ht⟩ := escape a b 11 r (by omega)
  have h1 : ¬ b.idx s + 3 ≤ b.idx r := fun h ↦ common ⟨s, r, by omega, h⟩
  have h2 : ¬ b.idx r + 3 ≤ b.idx t := fun h ↦ common ⟨r, t, by omega, h⟩
  exact ⟨s, r, t, by omega, by omega, by omega, by omega⟩

end Erdos197.Code

end

/-! ## Deep -/

section
namespace Erdos197.Code
open Finset
variable {q Q : ℕ} {a : Code q} {b : Code Q}

def Refines (b : Code Q) (a : Code q) : Prop :=
  ∀ i j, a.idx i < a.idx j → b.idx i < b.idx j

def Interior (a : Code q) (b : Code Q) (r : ℕ) : Prop :=
  (∀ i, a.idx i < a.idx r → b.idx i + 8 ≤ b.idx r) ∧
  (∀ i, a.idx r < a.idx i → b.idx r + 8 ≤ b.idx i)

/-- A representative away from the boundary of a coarse bin. -/
theorem Refines.interior (hr : b.Refines a) (size : 32*q ≤ Q)
    (s : ℕ) (hs : s < q) : ∃ r, a.idx r = s ∧ Interior a b r := by
  classical
  obtain ⟨x, hx, ex⟩ := a.onto s hs
  have some : ∃ n, ∃ u, a.idx u = s ∧ b.idx u = n := ⟨_,x,ex,rfl⟩
  obtain ⟨u, eu, hu⟩ := Nat.find_spec some
  have high : ∃ v, a.idx v = s ∧ b.idx u + 16 ≤ b.idx v := by
    by_contra! bad
    let f (i : ℕ) := x + q*i
    have fx (i : ℕ) : a.idx (f i) = s := (a.period_mul _ _).trans ex
    have fl (i : ℕ) : b.idx u ≤ b.idx (f i) := hu.le.trans (Nat.find_min' some ⟨_,fx i,rfl⟩)
    have fh (i : ℕ) (hi : i ∈ range 32) : f i < Q := by
      have lim := Nat.mul_le_mul_left q (show i+1 ≤ 32 from mem_range.mp hi)
      rw [Nat.mul_succ, Nat.mul_comm q 32] at lim
      unfold f
      omega
    have cap : (range 32).card ≤ (range 16).card := by
      apply card_le_card_of_injOn (fun i ↦ b.idx (f i) - b.idx u)
      · intro i _
        have := bad (f i) (fx i)
        exact mem_range.mpr (by dsimp; omega)
      · intro i hi j hj e
        have := fl i
        have := fl j
        dsimp at e
        have eq := b.inj_residues (fh i hi) (fh j hj) (by omega)
        exact Nat.eq_of_mul_eq_mul_left a.positive (Nat.add_left_cancel eq)
    simp at cap
  obtain ⟨v,ev, hv⟩ := high
  obtain ⟨r,_,er⟩ := b.onto (b.idx u + 8) (by have := b.bound v; omega)
  have ar : a.idx r = s := by
    rcases lt_trichotomy (a.idx r) s with e | e | e
    · have := hr r u (by omega)
      omega
    · exact e
    · have := hr v r (by omega)
      omega
  refine ⟨r, ar, ?_, ?_⟩
  · intro i hi
    have := hr i u (by omega)
    omega
  · intro i hi
    have := hr v i (by omega)
    omega

end Erdos197.Code

end

/-! ## Shared -/

section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {c : Bool} {a b : ℝ} {q Q : ℕ}

theorem full_lanes (hu : Minimal U) (ha : 0 < a) (hab : a < b)
    (d : ℕ) (hd : 0 < d) {E : World → Finset ℕ}
    (he : Slim U (fun p ↦ (E p).card)) :
    ∀ᶠ (p : World) in U, ∀ i, ∃ z, first p a ≤ z ∧ z < stop p b ∧
      z ∉ E p ∧ z ≡ i [MOD d] := by
  obtain ⟨t, ht, ht'⟩ := exists_between hab
  obtain ⟨k, hk⟩ : ∃ k, Support U k t :=
    (cover hu.1 (ha.trans ht)).elim (fun h ↦ ⟨_,h⟩) (fun h ↦ ⟨_,h⟩)
  filter_upwards [lane_many hu hk ht ht' d hd he] with p hp
  intro i
  obtain ⟨z, hz, miss⟩ := exists_mem_notMem_of_card_lt_card (hp i)
  obtain ⟨e,mod⟩ := mem_filter.mp hz
  have zz := (in_block ha.le).mp (mem_filter.mp e).1
  exact ⟨z,zz.1,zz.2,miss,mod⟩

namespace Reference

def Clean (A : Reference U c a b q) (p : World) (z : ℕ) :=
  first p a ≤ z ∧ z < stop p b ∧ z ∉ A.errors p

def Shared (A : Reference U c a b q) (B : Reference U c a b Q) (p : World) :=
  ∀ i, ∃ z, A.Clean p z ∧ B.Clean p z ∧ A.code.idx z = A.code.idx i ∧
    B.code.idx z = B.code.idx i

theorem share (A : Reference U c a b q) (B : Reference U c a b Q)
    (hu : Minimal U) (ha : 0 < a) (hab : a < b) (d : q ∣ Q) :
    ∀ᶠ (p : World) in U, A.Shared B p := by
  have e : Slim U (fun p ↦ (A.errors p ∪ B.errors p).card) :=
    (A.small.add B.small).mono (Eventually.of_forall fun _ ↦ card_union_le _ _)
  filter_upwards [full_lanes hu ha hab Q B.code.positive e] with p hp
  intro i
  obtain ⟨z,l,r,hz,m⟩ := hp i
  simp only [mem_union, not_or] at hz
  exact ⟨z,⟨l,r,hz.1⟩,⟨l,r,hz.2⟩,A.code.congr (m.of_dvd d),B.code.congr m⟩

theorem refines (A : Reference U c a b q) (B : Reference U c a b Q)
    (hu : Minimal U) (ha : 0 < a) (hab : a < b) (d : q ∣ Q) :
    B.code.Refines A.code := by
  obtain ⟨p, hh, sa, sb⟩ := ((A.share B hu ha hab d).and (A.sorted.and B.sorted)).exists
  intro i j lt
  obtain ⟨x, ax, bx, xc, xf⟩ := hh i
  obtain ⟨y, ay, by', yc, yf⟩ := hh j
  have before := sa.order x ax.1 ax.2.1 ax.2.2 y ay.1 ay.2.1 ay.2.2 (by omega)
  rcases lt_trichotomy (B.code.idx i) (B.code.idx j) with h | h | h
  · exact h
  · have e : i ≡ j [MOD Q] := B.code.inj_residues
      (Nat.mod_lt i B.code.positive) (Nat.mod_lt j B.code.positive)
      (by rw [B.code.mod_idx, B.code.mod_idx, h])
    exact (lt.ne (A.code.congr (e.of_dvd d))).elim
  · have after := sb.order y by'.1 by'.2.1 by'.2.2 x bx.1 bx.2.1 bx.2.2 (by omega)
    omega

end Reference
end Erdos197.Density

end

/-! ## Access -/

section
namespace Erdos197.Density
open Filter Finset

private theorem reach_nat {x l r q m : ℕ} (h₀ : l + q*(2*m+1) ≤ r)
    (h₁ : 2*(l+q*(2*m+1)) ≤ x+r)
    (h₂ : x+l+1+2*(q*(2*m+1)) ≤ 2*r)
    (h₃ : l+1+2*(q*(2*m+1)) ≤ r) : SortedBlock.Reach l r q m x := by
  refine ⟨max l ((x+l+1)/2), ?_, ?_, ?_, ?_⟩ <;> omega

theorem reach_window {U : Scale} {a b s t : ℝ} {m : World → ℕ}
    (hu : Large U) (ha : 0 ≤ a) (hab : a < b) (hl : 2*a-b < s) (hr : t < 2*b-a)
    (q : ℕ) (hm : Slim U m) :
    ∀ᶠ (p : World) in U, ∀ x ∈ window p s t,
      SortedBlock.Reach (first p a) (stop p b) q (m p) x := by
  let k (p : World) := q*(2*m p+1)
  have small : Slim U k := ((hm.mul 2).add (hu.slim (fun _ ↦ 1))).mul q
  have tiny : Slim U (fun p ↦ 2*k p+2) :=
    (small.mul 2).add (hu.slim (fun _ ↦ 2))
  filter_upwards [fits hu ha hab tiny,
    tiny.lt_fraction hu (by linarith : 0 < b+s-2*a),
    tiny.lt_fraction hu (by linarith : 0 < 2*b-a-t)] with p cap lo hi
  intro x hx
  obtain ⟨lx,rx⟩ := mem_window.mp hx
  have l := (first_bounds p ha).2
  have r := (stop_bounds p (ha.trans hab.le)).1
  push_cast at lo hi
  change first p a + (2*k p+2) ≤ stop p b at cap
  have e1 : 2*(first p a+k p) ≤ x+stop p b := by
    have out : 2*((first p a : ℝ)+k p) ≤ x + (stop p b : ℝ) := by linarith
    exact_mod_cast out
  have e2 : x+first p a+1+2*k p ≤ 2*stop p b := by
    have out : (x : ℝ)+first p a+1+2*k p ≤ 2*(stop p b : ℝ) := by linarith
    exact_mod_cast out
  refine reach_nat ?_ e1 e2 ?_
  · change first p a + k p ≤ stop p b
    omega
  · change first p a + 1 + 2*k p ≤ stop p b
    omega

end Erdos197.Density

end

/-! ## Local -/

section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {a b s t : ℝ} {c : Bool} {q Q : ℕ}

namespace Reference

/-- Test both directions against the clean reference points. -/
def Agrees (A : Reference U c a b q) (p : World) (x : ℕ) : Prop :=
  ∀ z, A.Clean p z →
    (A.code.idx x + 2 ≤ A.code.idx z → p.w.pos x < p.w.pos z) ∧
    (A.code.idx z + 2 ≤ A.code.idx x → p.w.pos z < p.w.pos x)

def On (A : Reference U c a b q) (s t : ℝ) : Prop :=
  ∀ᶠ (p : World) in U, ∀ x ∈ points p c s t, A.Agrees p x

def Near (A : Reference U c a b q) (x : ℝ) : Prop :=
  ∃ s t, s < x ∧ x < t ∧ A.On s t

theorem reached (A : Reference U c a b q) (hu : Large U) (ha : 0 < a) (hab : a < b)
    (hs : 2*a-b < s) (ht : t < 2*b-a) : A.On s t := by
  filter_upwards [A.sorted, reach_window hu ha.le hab hs ht q A.small] with p hp hh
  intro x hx z hz
  obtain ⟨hw,hc⟩ := mem_filter.mp hx
  have reach := hh x hw
  constructor
  · intro sep
    obtain ⟨y,l,r,e,eq,lt,_⟩ := hp.witness hc reach (A.code.idx x+1)
      (by have := A.code.bound z; omega)
    exact (lt (by omega)).trans (hp.order y l r e z hz.1 hz.2.1 hz.2.2 (by omega))
  · intro sep
    obtain ⟨y,l,r,e,eq,_,lt⟩ := hp.witness hc reach (A.code.idx z+1)
      (by have := A.code.bound x; omega)
    exact (hp.order z hz.1 hz.2.1 hz.2.2 y l r e (by omega)).trans (lt (by omega))

theorem compare {A : Reference U c a b q} {p : World} {x y : ℕ}
    (rep : A.Shared A p) (hx : A.Agrees p x) (hy : A.Agrees p y)
    (sep : A.code.idx x + 4 ≤ A.code.idx y) : p.w.pos x < p.w.pos y := by
  obtain ⟨r,_,hr⟩ := A.code.onto (A.code.idx x + 2) (by have := A.code.bound y; omega)
  obtain ⟨z,hz,_,ez,_⟩ := rep r
  exact ((hx z hz).1 (by omega)).trans ((hy z hz).2 (by omega))

theorem On.sub {A : Reference U c a b q} {l r : ℝ} (h : A.On s t) (hl : s ≤ l)
    (hr : r ≤ t) : A.On l r := by
  filter_upwards [h] with p hp
  intro i hi
  obtain ⟨⟨x,y⟩,col⟩ := mem_points.mp hi
  have n := Nat.cast_nonneg (α := ℝ) p.n
  exact hp i (mem_points.mpr ⟨⟨(mul_le_mul_of_nonneg_right hl n).trans_lt x,
    y.trans_le (mul_le_mul_of_nonneg_right hr n)⟩,col⟩)

end Reference

def Guide.Good (G : Guide U c a b) (x : ℝ) := ∀ h, (G.ref h).Near x

theorem Guide.core (G : Guide U c a b) {x : ℝ} (hl : 2*a-b < x)
    (hr : x < 2*b-a) : G.Good x := by
  obtain ⟨l,hl',lx⟩ := exists_between hl
  obtain ⟨r,xr,hr'⟩ := exists_between hr
  exact fun h ↦ ⟨l,r,lx,xr,(G.ref h).reached G.minimal.1 G.pos G.inc hl' hr'⟩

end Erdos197.Density

end

/-! ## Fine -/

section
namespace Erdos197.Density.Reference
open Filter
variable {U : Scale} {c : Bool} {a b : ℝ} {q Q : ℕ}
    {A : Reference U c a b q} {B : Reference U c a b Q} {p : World}

structure Bridge (A : Reference U c a b q) (B : Reference U c a b Q) (p : World) : Prop where
  size : 32*q ≤ Q
  refineOrder : B.code.Refines A.code
  sorted : SortedBlock p.w c (first p a) (stop p b) A.code (A.errors p)
  share : A.Shared B p
  reps : B.Shared B p

theorem bridges (A : Reference U c a b q) (B : Reference U c a b Q)
    (hu : Minimal U) (ha : 0 < a) (hab : a < b) (d : q ∣ Q) (sz : 32*q ≤ Q) :
    ∀ᶠ (p : World) in U, A.Bridge B p := by
  filter_upwards [A.sorted, A.share B hu ha hab d, B.share B hu ha hab (dvd_refl Q)]
    with p sorted share reps
  exact ⟨sz,A.refines B hu ha hab d,sorted,share,reps⟩

theorem Bridge.against (g : A.Bridge B p) {z w : ℕ} (hz : B.Agrees p z)
    (hw : A.Clean p w) (deep : A.code.Interior B.code z) :
    (A.code.idx z < A.code.idx w → p.w.pos z < p.w.pos w) ∧
    (A.code.idx w < A.code.idx z → p.w.pos w < p.w.pos z) := by
  have same (x : ℕ) (h₁ : B.code.idx x ≤ B.code.idx z+2)
      (h₂ : B.code.idx z ≤ B.code.idx x+2) : A.code.idx x = A.code.idx z := by
    rcases lt_trichotomy (A.code.idx x) (A.code.idx z) with h | h | h
    · have := deep.1 x h
      omega
    · exact h
    · have := deep.2 x h
      omega
  constructor
  · intro lt
    have cap := deep.2 w lt
    obtain ⟨r,_,e⟩ := B.code.onto (B.code.idx z+2) (by have := B.code.bound w; omega)
    obtain ⟨x,hx,bx,_,ex⟩ := g.share r
    have := same x (by omega) (by omega)
    exact ((hz x bx).1 (by omega)).trans
      (g.sorted.order x hx.1 hx.2.1 hx.2.2 w hw.1 hw.2.1 hw.2.2 (by omega))
  · intro lt
    have cap := deep.1 w lt
    obtain ⟨r,_,e⟩ := B.code.onto (B.code.idx z-2) (by have := B.code.bound z; omega)
    obtain ⟨x,hx,bx,_,ex⟩ := g.share r
    have := same x (by omega) (by omega)
    exact (g.sorted.order w hw.1 hw.2.1 hw.2.2 x hx.1 hx.2.1 hx.2.2 (by omega)).trans
      ((hz x bx).2 (by omega))

theorem Bridge.reflect (g : A.Bridge B p) {x : ℕ} (cx : p.w.color x = c)
    (hit : ∀ r, ∃ i z, p.w.color i = c ∧ p.w.color z = c ∧ x+i = 2*z ∧
      B.Agrees p i ∧ B.Agrees p z ∧ A.code.idx z = A.code.idx r ∧
      B.code.idx z = B.code.idx r) : A.Agrees p x := by
  have pick (s : ℕ) (hs : s < q) :
      ∃ z, A.code.idx z = s ∧ A.code.Interior B.code z ∧ B.Agrees p z ∧
        (A.code.idx x < s → p.w.pos x < p.w.pos z) ∧
        (s < A.code.idx x → p.w.pos z ≤ p.w.pos x) := by
    obtain ⟨r,er,hr⟩ := g.refineOrder.interior g.size s hs
    obtain ⟨i,z,ci,cz,eq,hi,hz,ez,fz⟩ := hit r
    have deep : A.code.Interior B.code z := by
      unfold Code.Interior
      rw [ez,fz]
      exact hr
    have rel := p.w.before (cx.trans cz.symm) (ci.trans cz.symm) eq
    refine ⟨z,ez.trans er,deep,hz,?_,?_⟩
    · intro lt
      have e := deep.1 i ((A.code.flip x z i eq).mp (by omega))
      exact rel.mpr (compare g.reps hi hz (by omega))
    · intro lt
      have e := deep.2 i ((A.code.turn eq).mp (by omega))
      exact le_of_not_gt fun bad ↦ (not_lt_of_ge (compare g.reps hz hi
        (by omega)).le) (rel.mp bad)
  intro w hw
  constructor
  · intro sep
    obtain ⟨z,ez,d,hz,lt,_⟩ := pick (A.code.idx x+1) (by have := A.code.bound w; omega)
    exact (lt (by omega)).trans ((g.against hz hw d).1 (by omega))
  · intro sep
    obtain ⟨z,ez,d,hz,_,lt⟩ := pick (A.code.idx w+1) (by have := A.code.bound x; omega)
    exact ((g.against hz hw d).2 (by omega)).trans_le (lt (by omega))

end Erdos197.Density.Reference

end

/-! ## Middle -/

section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {c : Bool} {s t l h u v y : ℝ}

def partner (d x r : ℕ) := 2*r+(d-1)*x

theorem partner_sum {d : ℕ} (hd : 0 < d) (x r : ℕ) :
    x + partner d x r ≡ 2*r [MOD d] := by
  have he : d*x = (d-1)*x+x := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, Nat.succ_mul]
  rw [show x + partner d x r = 2*r + d*x by unfold partner; omega]
  exact Nat.add_mul_mod_self_left _ _ _

theorem partner_mid {x y q r : ℕ} (hq : 0 < q)
    (e : y ≡ partner (2*q) x r [MOD 2*q]) :
    x+y = 2*((x+y)/2) ∧ (x+y)/2 ≡ r [MOD q] := by
  have m : x+y ≡ 2*r [MOD 2*q] :=
    (e.add_left x).trans (partner_sum (by omega) x r)
  have md : (x+y)%2 = (2*r)%2 := m.of_dvd (dvd_mul_right _ _)
  have eq : x+y = 2*((x+y)/2) := by omega
  refine ⟨eq, Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) ?_⟩
  rwa [← eq]

theorem take_middle (hu : Minimal U) (hy : Support U c y) (hl : l < y) (hh : y < h)
    (gap : Scarce U (!c) u v) (lower : 2*u ≤ s+l) (upper : t+h ≤ 2*v)
    {q : ℕ} (hq : 0 < q) :
    ∀ᶠ (p : World) in U, ∀ x ∈ window p s t, ∀ r : ℕ, ∃ i ∈ points p c l h,
      ∃ z ∈ points p c u v, x+i = 2*z ∧ z ≡ r [MOD q] := by
  filter_upwards [lane_many hu hy hl hh (2*q) (by omega) gap] with p hp
  intro x hx r
  obtain ⟨lx,rx⟩ := mem_window.mp hx
  let T := lane p c l h (partner (2*q) x r) (2*q)
  by_contra fail
  apply (not_le.mpr (hp (partner (2*q) x r)))
  have each (i : ℕ) (hi : i ∈ T) :
      x+i = 2*((x+i)/2) ∧ (x+i)/2 ∈ points p (!c) u v := by
    obtain ⟨hit,md⟩ := mem_filter.mp hi
    obtain ⟨eq,er⟩ := partner_mid hq md
    have mid : (x : ℝ)+i = 2*(((x+i)/2 : ℕ) : ℝ) := by exact_mod_cast eq
    have n := Nat.cast_nonneg (α := ℝ) p.n
    obtain ⟨⟨li,ri⟩,_⟩ := mem_points.mp hit
    have z : (x+i)/2 ∈ window p u v := mem_window.mpr
      ⟨by linarith [mul_le_mul_of_nonneg_right lower n],
       by linarith [mul_le_mul_of_nonneg_right upper n]⟩
    have bad : p.w.color ((x+i)/2) ≠ c :=
      fun col ↦ fail ⟨i,hit,_,mem_filter.mpr ⟨z,col⟩,eq,er⟩
    exact ⟨eq,mem_filter.mpr ⟨z, by cases c <;> simpa using bad⟩⟩
  apply card_le_card_of_injOn (fun i ↦ (x+i)/2)
  · exact fun i hi ↦ (each i hi).2
  · intro i hi j hj e
    have := (each i hi).1
    have := (each j hj).1
    dsimp at e
    omega

end Erdos197.Density

end

/-! ## Far End -/

section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {c : Bool} {s t l h u v y : ℝ}

/-- The dual choice, starting from a dense set of midpoints. -/
theorem take_end (hu : Minimal U) (hy : Support U c y) (hl : l < y) (hh : y < h)
    (gap : Scarce U (!c) u v) (pu : 0 ≤ u) (lower : t+u ≤ 2*l) (upper : 2*h ≤ s+v)
    {q : ℕ} (hq : 0 < q) :
    ∀ᶠ (p : World) in U, ∀ x ∈ window p s t, ∀ r : ℕ, ∃ i ∈ points p c u v,
      ∃ z ∈ points p c l h, x+i = 2*z ∧ z ≡ r [MOD q] := by
  filter_upwards [lane_many hu hy hl hh q hq gap] with p hp
  intro x hx r
  obtain ⟨lx,rx⟩ := mem_window.mp hx
  by_contra fail
  apply not_le.mpr (hp r)
  have each (z : ℕ) (hz : z ∈ lane p c l h r q) :
      x+(2*z-x) = 2*z ∧ 2*z-x ∈ points p (!c) u v := by
    obtain ⟨hit,md⟩ := mem_filter.mp hz
    have n := Nat.cast_nonneg (α := ℝ) p.n
    obtain ⟨⟨li,ri⟩,_⟩ := mem_points.mp hit
    have lo : (x : ℝ)+u*p.n < 2*z := by linarith [mul_le_mul_of_nonneg_right lower n]
    have pos : x ≤ 2*z := by
      have le : (x : ℝ) ≤ 2*z := by linarith [mul_nonneg pu n]
      exact_mod_cast le
    have eq := Nat.add_sub_of_le pos
    have i : 2*z-x ∈ window p u v := by
      rw [mem_window,Nat.cast_sub pos,Nat.cast_mul,Nat.cast_ofNat]
      constructor <;> linarith [mul_le_mul_of_nonneg_right upper n]
    have bad : p.w.color (2*z-x) ≠ c :=
      fun col ↦ fail ⟨_,mem_filter.mpr ⟨i,col⟩,z,hit,eq,md⟩
    exact ⟨eq,mem_filter.mpr ⟨i, by cases c <;> simpa using bad⟩⟩
  apply card_le_card_of_injOn (fun z ↦ 2*z-x)
  · exact fun z hz ↦ (each z hz).2
  · intro i hi j hj e
    have := (each i hi).1
    have := (each j hj).1
    dsimp at e
    omega

end Erdos197.Density

end

/-! ## Back -/

section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {c : Bool} {a b y u v : ℝ}

theorem Guide.reflect_origin (G : Guide U c a b) (hy : Support U c y)
    (gy : G.Good y) (gz : G.Good (2*y)) (miss : Gap U (!c) u v)
    (hu : 0 < u) (hl : u < 2*y) (hr : 2*y < v) : G.Good 0 := by
  intro h
  let A := G.ref h
  let B := G.ref (h+5)
  have sz : 32*2^h ≤ (2 : ℕ)^(h+5) := by rw [pow_add, Nat.mul_comm]; exact le_rfl
  have dv : 2^h ∣ (2 : ℕ)^(h+5) := by rw [pow_add]; exact dvd_mul_right _ _
  obtain ⟨l,r,ly,yr,onY⟩ := gy (h+5)
  obtain ⟨s,t,sm,mt,onZ⟩ := gz (h+5)
  let α := max u s
  let β := min v t
  have am : α < 2*y := max_lt hl sm
  have mb : 2*y < β := lt_min hr mt
  have ae : u ≤ α := le_max_left _ _
  have be : β ≤ v := min_le_left _ _
  let δ := min ((2*y-α)/3) ((β-2*y)/3)
  have dp : 0 < δ := lt_min (by linarith) (by linarith)
  have da : δ ≤ (2*y-α)/3 := min_le_left _ _
  have db : δ ≤ (β-2*y)/3 := min_le_right _ _
  let l' := max l (y-δ)
  let r' := min r (y+δ)
  have ly' : l' < y := max_lt ly (by linarith)
  have yr' : y < r' := lt_min yr (by linarith)
  have lo : δ+α ≤ 2*l' := by
    have e : y-δ ≤ l' := le_max_right _ _
    linarith
  have hi : 2*r' ≤ -δ+β := by
    have e : r' ≤ y+δ := min_le_right _ _
    linarith
  have gap := (miss.scarce G.minimal.1 hu.le).sub ae be
  have yOK : B.On l' r' := onY.sub (le_max_left _ _) (min_le_left _ _)
  have zOK : B.On α β := onZ.sub (le_max_right _ _) (min_le_right _ _)
  refine ⟨-δ, δ, by linarith, dp, ?_⟩
  filter_upwards [A.bridges B G.minimal G.pos G.inc dv sz, yOK, zOK,
    take_end G.minimal hy ly' yr' gap (hu.le.trans ae) lo hi B.code.positive]
    with p br goodY goodZ meet
  intro k hk
  apply br.reflect (mem_filter.mp hk).2
  intro i
  obtain ⟨j,hj,z,hz,eq,md⟩ := meet k (mem_filter.mp hk).1 i
  exact ⟨j,z,(mem_filter.mp hj).2,(mem_filter.mp hz).2,eq,goodZ j hj,goodY z hz,
    A.code.congr (md.of_dvd dv),B.code.congr md⟩

end Erdos197.Density

end

/-! ## Extend -/

section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {c : Bool} {a b x y u v : ℝ}

/-- Reflect a point of positive support through a pure interval. Goodness
at the support point and midpoint forces goodness at the other end,
including exceptional points of zero asymptotic density. -/
theorem Guide.mirror (G : Guide U c a b) (hy : Support U c y)
    (gy : G.Good y) (gm : G.Good ((x+y)/2)) (miss : Gap U (!c) u v)
    (hu : 0 < u) (hl : 2*u < x+y) (hr : x+y < 2*v) : G.Good x := by
  intro h
  let A := G.ref h
  let B := G.ref (h+5)
  have sz : 32*2^h ≤ (2 : ℕ)^(h+5) := by rw [pow_add, Nat.mul_comm]; exact le_rfl
  have dv : 2^h ∣ (2 : ℕ)^(h+5) := by rw [pow_add]; exact dvd_mul_right _ _
  obtain ⟨l,r,ly,yr,onY⟩ := gy (h+5)
  obtain ⟨s,t,sm,mt,onM⟩ := gm (h+5)
  let m := (x+y)/2
  let α := max u s
  let β := min v t
  have am : α < m := max_lt (by unfold m; linarith) sm
  have mb : m < β := lt_min (by unfold m; linarith) mt
  have ae : u ≤ α := le_max_left _ _
  have be : β ≤ v := min_le_left _ _
  let δ := min (m-α) (β-m)
  have dp : 0 < δ := lt_min (sub_pos.mpr am) (sub_pos.mpr mb)
  have da : δ ≤ m-α := min_le_left _ _
  have db : δ ≤ β-m := min_le_right _ _
  let l' := max l (y-δ)
  let r' := min r (y+δ)
  have ly' : l' < y := max_lt ly (by linarith)
  have yr' : y < r' := lt_min yr (by linarith)
  have lo : 2*α ≤ (x-δ)+l' := by
    have e : y-δ ≤ l' := le_max_right _ _
    unfold m at da
    linarith
  have hi : x+δ+r' ≤ 2*β := by
    have e : r' ≤ y+δ := min_le_right _ _
    unfold m at db
    linarith
  have gap := (miss.scarce G.minimal.1 hu.le).sub ae be
  have yOK : B.On l' r' := onY.sub (le_max_left _ _) (min_le_left _ _)
  have mOK : B.On α β := onM.sub (le_max_right _ _) (min_le_right _ _)
  refine ⟨x-δ, x+δ, by linarith, by linarith, ?_⟩
  filter_upwards [A.bridges B G.minimal G.pos G.inc dv sz, yOK, mOK,
    take_middle G.minimal hy ly' yr' gap lo hi B.code.positive] with p br goodY goodM meet
  intro k hk
  apply br.reflect (mem_filter.mp hk).2
  intro i
  obtain ⟨j,hj,z,hz,eq,md⟩ := meet k (mem_filter.mp hk).1 i
  exact ⟨j,z,(mem_filter.mp hj).2,(mem_filter.mp hz).2,eq,goodY j hj,goodM z hz,
    A.code.congr (md.of_dvd dv),B.code.congr md⟩

end Erdos197.Density

end

/-! ## Component -/

section
namespace Erdos197.Density

/-- The two artificial endpoints are used only if control holds up to
the given cutoffs. No openness of the intersection over depths is used. -/
structure Component (P : ℝ → Prop) (a b l v : ℝ) : Prop where
  nonneg : 0 ≤ l
  left : l < a
  right : b < v
  cap : v ≤ 2*b
  good : ∀ x, l < x → x < v → P x
  failLeft : 0 < l → ∀ u < l, ∃ t, u < t ∧ t ≤ l ∧ ¬P t
  failRight : v < 2*b → ∀ u > v, ∃ t, v ≤ t ∧ t < u ∧ ¬P t

theorem component {P : ℝ → Prop} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (core : ∀ x, 2*a-b < x → x < 2*b-a → P x) :
    ∃ l v, Component P a b l v := by
  let L := {t : ℝ | t = 0 ∨ (t < a ∧ ¬ P t)}
  let V := {t : ℝ | t = 2*b ∨ (b < t ∧ ¬ P t)}
  have zero : (0 : ℝ) ∈ L := Or.inl rfl
  have top : 2*b ∈ V := Or.inl rfl
  have ln : L.Nonempty := ⟨_,zero⟩
  have vn : V.Nonempty := ⟨_,top⟩
  have lk : ∀ t ∈ L, t ≤ max 0 (2*a-b) := by
    rintro t (rfl | ⟨ht,h⟩)
    · exact le_max_left _ _
    · apply le_max_of_le_right
      exact le_of_not_gt (fun e ↦ h (core t e (by linarith)))
  have vk : ∀ t ∈ V, min (2*b) (2*b-a) ≤ t := by
    rintro t (rfl | ⟨ht,h⟩)
    · exact min_le_left _ _
    · apply min_le_of_right_le
      exact le_of_not_gt (fun e ↦ h (core t (by linarith) e))
  have ub : BddAbove L := ⟨_, fun _ ↦ lk _⟩
  have lb : BddBelow V := ⟨_, fun _ ↦ vk _⟩
  refine ⟨sSup L,sInf V,le_csSup ub zero,
    (csSup_le ln lk).trans_lt (max_lt ha (by linarith)),
    (lt_min (by linarith) (by linarith)).trans_le (le_csInf vn vk),
    csInf_le lb top,?_,?_,?_⟩
  · intro x lx xv
    by_contra bad
    have ax : a ≤ x := le_of_not_gt fun h ↦
      (not_lt_of_ge (le_csSup ub (show x ∈ L from Or.inr ⟨h,bad⟩))) lx
    have xb : x ≤ b := le_of_not_gt fun h ↦
      (not_lt_of_ge (csInf_le lb (show x ∈ V from Or.inr ⟨h,bad⟩))) xv
    exact bad (core x (by linarith) (by linarith))
  · intro hl u hu
    obtain ⟨t, ht, ut⟩ := exists_lt_of_lt_csSup ln (max_lt hl hu)
    have up := le_csSup ub ht
    obtain ⟨pt,lt⟩ := max_lt_iff.mp ut
    exact ⟨t,lt,up,((show t = 0 ∨ _ from ht).resolve_left pt.ne').2⟩
  · intro hv u hu
    obtain ⟨t, ht, tu⟩ := exists_lt_of_csInf_lt vn (lt_min hv hu)
    have lo := csInf_le lb ht
    obtain ⟨pt,lt⟩ := lt_min_iff.mp tu
    exact ⟨t,lo,lt,((show t = 2*b ∨ _ from ht).resolve_left pt.ne).2⟩

end Erdos197.Density

end

/-! ## Axes -/

section
namespace Erdos197.Starts

/-- Start sets for the two colours, before passing back to the discrete
order. A controlled start has a doubling rule up to its left endpoint
and a halving rule up to twice that endpoint. -/
structure Axes (S T : ℝ → Prop) : Prop where
  pos : ∀ x, S x → 0 < x
  pos' : ∀ x, T x → 0 < x
  disj : ∀ x, S x → T x → False
  nonempty : ∃ x, S x ∨ T x
  first : ∀ a, S a → ¬Bracketed S T a →
    (∀ z, S z → z < 2*a → T (z/2)) ∧ (∀ z, S z → z < a → T (2*z))
  second : ∀ a, T a → ¬Bracketed T S a →
    (∀ z, T z → z < 2*a → S (z/2)) ∧ (∀ z, T z → z < a → S (2*z))

namespace Axes
variable {S T : ℝ → Prop} (h : Axes S T)
include h

theorem both :
    (∃ a, S a ∧ ¬Bracketed S T a) ∧ (∃ b, T b ∧ ¬Bracketed T S b) := by
  obtain ⟨x, hx | hx⟩ := h.nonempty
  · obtain ⟨b, hb, ub⟩ := unbracketed h.pos h.pos' h.disj ⟨x,hx⟩ h.first
    exact ⟨unbracketed h.pos' h.pos (fun z ht hs ↦ h.disj z hs ht) ⟨b,hb⟩ h.second,
      b, hb, ub⟩
  · obtain ⟨a, ha, ua⟩ := unbracketed h.pos' h.pos
      (fun z ht hs ↦ h.disj z hs ht) ⟨x,hx⟩ h.second
    exact ⟨⟨a, ha, ua⟩, unbracketed h.pos h.pos' h.disj ⟨a,ha⟩ h.first⟩

/-- Two short pure intervals inside a common controlled range, in the
required order. The factor eight leaves room for both reflections. -/
theorem inner_pair :
    ∃ a b y, S a ∧ ¬Bracketed S T a ∧ T b ∧ ¬Bracketed T S b ∧
      S (y/2) ∧ T y ∧ 0 < y ∧ 8*y ≤ min a b := by
  obtain ⟨⟨a, ha, ua⟩, ⟨b, hb, ub⟩⟩ := h.both
  have pa := h.pos a ha
  have pb := h.pos' b hb
  have f := (h.first a ha ua).1
  have g := (h.second b hb ub).1
  rcases le_total a b with e | e
  · have t := f a ha (by linarith)
    have z := g _ t (by linarith)
    have y := f _ z (by linarith)
    refine ⟨a, b, a/2/2/2, ha, ua, hb, ub, g _ y (by linarith), y,
      by linarith, le_min (by linarith) (by linarith)⟩
  · have s := g b hb (by linarith)
    have t := f _ s (by linarith)
    have z := g _ t (by linarith)
    have y := f _ z (by linarith)
    exact ⟨a, b, b/2/2/2/2, ha, ua, hb, ub, g _ y (by linarith), y,
      by linarith, le_min (by linarith) (by linarith)⟩

end Axes

/-- For a maximal interval either equal-step descent applies or the
controlled range reaches the origin. -/
theorem zero_left {A K : ℝ → Prop} {R a l v : ℝ}
    (e : Endpoints A (Vacant K R) R a l v)
    (ha : A a) (free : ¬Bracketed A (Vacant K R) a) : l = 0 ∧ v = 2*(R*a) := by
  have hl := e.left.eq_or_lt.resolve_right (fun h ↦ free (e.flanks ha h))
  have hv := e.shape ha
  rw [← hl] at hv
  exact ⟨hl.symm, by linarith⟩

end Erdos197.Starts

end

/-! ## Free -/

section
namespace Erdos197.Density
open Starts

variable {U : Scale} {c : Bool} {R a b : ℝ}

def Start (U : Scale) (c : Bool) (R : ℝ) := Vacant (Support U (!c)) R

theorem Start.gap (h : Start U c R a) : Gap U (!c) a (R*a) :=
  (gap_iff h.1).mpr h.2

noncomputable def Start.guide (h : Start U c R a) (hu : Minimal U) (hr : 1 < R) :
    Guide U c a (R*a) :=
  Density.guide hu h.1 (by linarith [mul_lt_mul_of_pos_right hr h.1]) h.gap

theorem Guide.exclusion (G : Guide U c a b) {l v x y d : ℝ}
    (comp : Component G.Good a b l v)
    (hd : Start U c R d) (ld : l < d) (dv : R*d < v)
    (ly : l < y) (yv : y < v) (lo : 2*d < x+y) (hi : x+y < 2*(R*d))
    (hy : Support U c y) : G.Good x :=
  G.mirror hy (comp.good y ly yv) (comp.good _ (by linarith) (by linarith))
    hd.gap hd.1 lo hi

theorem Guide.endpoints (G : Guide U c a (R*a)) (hr : 1 < R)
    (maximal : MaxGap (Support U c) R) (ha : Start U c R a)
    {l v : ℝ} (comp : Component G.Good a (R*a) l v) :
    Endpoints (Start U c R) (Vacant (Support U c) R) R a l v := by
  apply reflection_endpoints hr maximal ha G.pos comp.nonneg comp.left comp.right comp.cap
  · intro hl d hd ld dv y ly yv lo hi hy
    obtain ⟨x,hx,xl,bad⟩ := comp.failLeft hl (2*d-y) (by linarith)
    exact bad (G.exclusion comp hd ld dv ly yv (by linarith) (by linarith) hy)
  · intro hv d hd ld dv y ly yv lo hi hy
    obtain ⟨x,vx,hx,bad⟩ := comp.failRight hv (2*(R*d)-y) (by linarith)
    exact bad (G.exclusion comp hd ld dv ly yv (by linarith) (by linarith) hy)

theorem Guide.to_zero (G : Guide U c a (R*a)) (hr : 1 < R)
    (maximal : MaxGap (Support U c) R) (ha : Start U c R a)
    (free : ¬ Bracketed (Start U c R) (Start U (!c) R) a) :
    ∀ x, 0 < x → x < 2*(R*a) → G.Good x := by
  obtain ⟨l,v,comp⟩ := component G.pos G.inc (fun _ ↦ G.core)
  have nf : ¬ Bracketed (Start U c R) (Vacant (Support U c) R) a := by
    unfold Start at *
    rwa [Bool.not_not] at free
  obtain ⟨hl,hv⟩ := zero_left (G.endpoints hr maximal ha comp) ha nf
  intro x hx hx'
  exact comp.good x (hl.trans_lt hx) (hx'.trans_eq hv.symm)

end Erdos197.Density

end

/-! ## Origin -/

section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {c : Bool} {a b : ℝ}

/-- The origin is always bad. A fixed early point in a high bin must
precede all sufficiently distant clean points, even in the lowest bin. -/
theorem Guide.origin (G : Guide U c a b) : ¬G.Good 0 := by
  intro good
  let A := G.ref 3
  obtain ⟨s,t,hs,ht,hst⟩ := good 3
  obtain ⟨r,_,hr⟩ := A.code.onto 7 (by decide)
  obtain ⟨u,_,hu⟩ := A.code.onto 0 (by decide)
  have ff (w : Avoiding) : ∃ f, w.color f = c ∧ A.code.idx f = 7 := by
    obtain ⟨n,_,hn⟩ := w.recurrent c r (2^3) (by decide) 0
    exact ⟨_,hn,(A.code.period_mul _ _).trans hr⟩
  choose f cf ef using ff
  choose N eN using fun w : Avoiding ↦ w.early (f w)
  have large := G.minimal.1
  have hf := (large.slim f).lt_fraction large ht
  have hn := (large.slim N).lt_fraction large G.pos
  obtain ⟨p,hp,srt,rep,hf',hn',pn⟩ := (hst.and (A.sorted.and
    ((A.share A G.minimal G.pos G.inc (dvd_refl _)).and
    (hf.and (hn.and (large.real 0)))))).exists
  have x : f p.w ∈ points p c s t := mem_points.mpr
    ⟨⟨(mul_neg_of_neg_of_pos hs pn).trans_le (Nat.cast_nonneg _),hf'⟩,cf _⟩
  obtain ⟨z,hz,_,ez,_⟩ := rep u
  have h0 : a*p.n < (z : ℝ) :=
    ((first_bounds p G.pos.le).1).trans_le (by exact_mod_cast hz.1)
  have ze : N p.w ≤ z := by exact_mod_cast (hn'.trans h0).le
  have col := srt.color z hz.1 hz.2.1 hz.2.2
  have low := eN p.w z ze (col.trans (cf _).symm)
  have high := (hp _ x z hz).2
  change A.code.idx z + 2 ≤ A.code.idx (f p.w) → _ at high
  exact (not_lt_of_ge low.le) (high (by rw [ez,hu,ef]; decide))

end Erdos197.Density

end

/-! ## Dilate -/

section
namespace Erdos197.Density
open Starts
variable {U : Scale} {R a : ℝ} {c : Bool}

theorem dilate (hu : Minimal U) (hr : 1 < R) (mx : MaxGap (Support U c) R)
    (ha : Start U c R a) (free : ¬ Bracketed (Start U c R) (Start U (!c) R) a) :
    (∀ z, Start U c R z → z < 2*a → Start U (!c) R (z/2)) ∧
    (∀ z, Start U c R z → z < a → Start U (!c) R (2*z)) := by
  let G := ha.guide hu hr
  have good := G.to_zero hr mx ha free
  have rp : 0 < R := by linarith
  constructor
  · intro z hz bound
    have pz := hz.1
    unfold Start
    rw [Bool.not_not]
    refine ⟨by linarith,?_⟩
    intro y ly yr hy
    have b := mul_lt_mul_of_pos_left bound rp
    have gy := good y hy.1 (by linarith)
    have gz := good (2*y) (by linarith [hy.1]) (by linarith)
    exact G.origin (G.reflect_origin hy gy gz hz.gap pz (by linarith) (by linarith))
  · intro z hz bound
    have pz := hz.1
    unfold Start
    rw [Bool.not_not]
    refine ⟨by linarith,?_⟩
    intro y ly yr hy
    have b := mul_lt_mul_of_pos_left bound rp
    have gy := good y hy.1 (by linarith)
    have gz := good ((0+y)/2) (by linarith [hy.1]) (by linarith)
    exact G.origin (G.mirror hy gy gz hz.gap pz (by linarith) (by linarith))

theorem axes_of_gap (hu : Minimal U) (hr : 1 < R)
    (mx : ∀ k, MaxGap (Support U k) R) (gap : Gap U c 1 R) :
    Axes (Start U false R) (Start U true R) := by
  have e : Vacant (Support U c) R 1 := by
    refine ⟨zero_lt_one,?_⟩
    rw [mul_one]
    exact (gap_iff zero_lt_one).mp gap
  refine ⟨fun _ h ↦ h.1, fun _ h ↦ h.1, fun _ h k ↦ disjoint_starts hu.1 hr h k,
    ⟨1,?_⟩,fun _ h ↦ dilate hu hr (mx false) h, fun _ h ↦ dilate hu hr (mx true) h⟩
  cases c
  · exact Or.inr e
  · exact Or.inl e

end Erdos197.Density

end

/-! ## Compact -/

section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {c : Bool} {a b l r s t : ℝ} {q : ℕ}
    {A : Reference U c a b q}

theorem Reference.On.glue (h : A.On l s) (k : A.On t r) (ht : t < s) : A.On l r := by
  filter_upwards [h,k] with p hp kp
  intro i hi
  obtain ⟨⟨x,y⟩,col⟩ := mem_points.mp hi
  by_cases z : (i : ℝ) < s*p.n
  · exact hp i (mem_points.mpr ⟨⟨x,z⟩,col⟩)
  have n : 0 < (p.n : ℝ) := by
    by_contra! he
    have hz := le_antisymm he (Nat.cast_nonneg p.n)
    rw [hz, mul_zero] at y
    exact (not_lt_of_ge (Nat.cast_nonneg i)) y
  exact kp i (mem_points.mpr ⟨⟨(mul_lt_mul_of_pos_right ht n).trans_le (le_of_not_gt z),y⟩,col⟩)

theorem Reference.compact (le : l ≤ r) (loc : ∀ x, l ≤ x → x ≤ r → A.Near x) :
    A.On l r := by
  let S := {x : ℝ | l ≤ x ∧ x ≤ r ∧ A.On l x}
  obtain ⟨u,v,ul,lv,first⟩ := loc l le_rfl le
  have start : l ∈ S := ⟨le_rfl,le,first.sub ul.le lv.le⟩
  have sn : S.Nonempty := ⟨l,start⟩
  have ub : BddAbove S := ⟨r,fun _ h ↦ h.2.1⟩
  let z := sSup S
  have lz : l ≤ z := le_csSup ub start
  have zr : z ≤ r := csSup_le sn (fun _ h ↦ h.2.1)
  obtain ⟨i,j,iz,zj,hij⟩ := loc z lz zr
  obtain ⟨x,hx,ix⟩ := exists_lt_of_lt_csSup sn iz
  have e := hx.2.2.glue hij ix
  have mj : min j r ∈ S := ⟨le_min (lz.trans zj.le) le,
    min_le_right _ _,e.sub le_rfl (min_le_left _ _)⟩
  have hm : min j r ≤ z := le_csSup ub mj
  have rz := (min_le_iff.mp hm).resolve_left (not_le_of_gt zj)
  exact e.sub le_rfl (rz.trans zj.le)

/-- A compact block of good points is uniformly ordered. The proof uses
a deeper code to obtain the given margin at the requested depth. -/
theorem Guide.ordered (G : Guide U c a b) (h : ℕ) (le : l ≤ r)
    (loc : ∀ x, l ≤ x → x ≤ r → G.Good x) :
    ∀ᶠ (p : World) in U, ∀ x ∈ points p c l r, ∀ y ∈ points p c l r,
      (G.ref h).code.idx x + 2 ≤ (G.ref h).code.idx y → p.w.pos x < p.w.pos y := by
  let A := G.ref h
  let B := G.ref (h+5)
  have sz : 32*2^h ≤ (2 : ℕ)^(h+5) := by rw [pow_add, Nat.mul_comm]; exact le_rfl
  have dv : 2^h ∣ (2 : ℕ)^(h+5) := by rw [pow_add]; exact dvd_mul_right _ _
  have ok : B.On l r := Reference.compact le fun x hx hy ↦ loc x hx hy (h+5)
  filter_upwards [ok, A.bridges B G.minimal G.pos G.inc dv sz] with p hp g
  intro x hx y hy sep
  change A.code.idx x + 2 ≤ A.code.idx y at sep
  obtain ⟨i,hi,d⟩ := g.refineOrder.interior g.size (A.code.idx x+1)
    (by have := A.code.bound y; omega)
  have h₁ := d.1 x (by omega)
  have h₂ := d.2 y (by omega)
  exact Reference.compare g.reps (hp x hx) (hp y hy) (by omega)

end Erdos197.Density

end

/-! ## Targets -/

section
namespace Erdos197.Avoiding
variable {q : ℕ} (w : Avoiding)

/-- An early anchor with a prescribed reflection congruence and arbitrary
lower bound. -/
theorem anchor (c : Bool) (q r t M : ℕ) (hq : 0 < q) :
    ∃ f ≥ M, w.color f = c ∧ ∃ j : ℕ, f+t = 2*r + q*j := by
  obtain ⟨i, hi, hc⟩ := w.recurrent c (2*r+(q-1)*t) q hq M
  have h := Nat.le_mul_of_pos_left i hq
  refine ⟨2*r+(q-1)*t+q*i, by omega, hc, t+i, ?_⟩
  rw [Nat.mul_add]
  have e : q*t = (q-1)*t + t := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, Nat.succ_mul]
  omega

/-- All anchors below a finite bound precede every sufficiently large
entry of their colour. -/
theorem before_all (M : ℕ) :
    ∃ N ≥ M, ∀ f ≤ M, ∀ x ≥ N, w.color x = w.color f → w.pos f < w.pos x := by
  induction M with
  | zero =>
    obtain ⟨N, hn⟩ := w.early 0
    refine ⟨N, Nat.zero_le _, ?_⟩
    intro f hf
    rw [show f = 0 by omega]
    exact hn
  | succ M ih =>
    obtain ⟨n, _, old⟩ := ih
    obtain ⟨m, last⟩ := w.early (M+1)
    refine ⟨n+m+M+1, by omega, ?_⟩
    intro f hf x hx
    by_cases e : f = M+1
    · rw [e]
      exact last x (by omega)
    · exact old f (by omega) x (by omega)

/-- A change of colour in the right residue class forces a reversed
comparison somewhere in the interval from x to 4(x+d). -/
def Reversal (a : Bool → Code q) (x d : ℕ) : Prop :=
  ∃ (i j : ℕ) (c : Bool), x ≤ i ∧ i < j ∧ j ≤ 4*(x+d) ∧
    w.color i = c ∧ w.color j = c ∧
    (a c).idx i + 3 ≤ (a c).idx j ∧ w.pos j < w.pos i

theorem target (a : Bool → Code q) (x d : ℕ)
    (ok : ¬w.Reversal a x d) (f i : ℕ) (c : Bool) (hf : w.color f = c)
    (hi : w.color i = c) (early : w.pos f < w.pos i) (small : f < i)
    (lo : x ≤ i) (up : i ≤ 2*(x+d))
    (rise : (a c).idx i + 3 ≤ (a c).idx (2*i-f)) : w.color (2*i-f) ≠ c := by
  intro hc
  have h := (w.before (hf.trans hi.symm) (hc.trans hi.symm) (by omega)).mp early
  exact ok ⟨i, 2*i-f, c, lo, by omega, by omega, hi, hc, rise, h⟩

theorem same_targets (a : Bool → Code q) (r t : ℕ)
    (rise : ∀ c, (a c).idx r + 3 ≤ (a c).idx t) :
    ∃ d : ℕ, 0 < d ∧ q ∣ d ∧ ∃ N, ∀ x ≥ N, x ≡ r [MOD q] →
      w.color x = false → w.color (x+d) = true → w.Reversal a x d := by
  have hq := (a false).positive
  obtain ⟨f, _, cf, u, eu⟩ := w.anchor false (2*q) r t 0 (by omega)
  obtain ⟨g, hg, cg, v, ev⟩ := w.anchor true (2*q) r t (f+1) (by omega)
  obtain ⟨N, hN, he⟩ := w.before_all g
  let d := q*v - q*u
  rw [Nat.mul_assoc 2 q u] at eu
  rw [Nat.mul_assoc 2 q v] at ev
  have diff : g = 2*d+f := by unfold d; omega
  have dv : q ∣ d := ⟨v-u, Nat.mul_sub _ _ _ |>.symm⟩
  refine ⟨d, by omega, dv, N+1, ?_⟩
  intro x hx xr h0 h1
  by_contra bad
  have dr : x+d ≡ r [MOD q] := by
    have h := xr.add (Nat.modEq_zero_iff_dvd.mpr dv)
    rwa [Nat.add_zero] at h
  have yt : 2*x-f ≡ t [MOD q] := by
    have hd : f+t ≡ 2*r [MOD q] := by
      rw [eu, Nat.mul_left_comm 2 q u]
      exact Nat.add_mul_mod_self_left _ _ _
    have h : f+(2*x-f) ≡ f+t [MOD q] := by
      rw [Nat.add_sub_of_le (by omega : f ≤ 2*x)]
      exact (xr.mul_left 2).trans hd.symm
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl f) h
  have bad0 := w.target a x d bad f x false cf h0
    (he f (by omega) x (by omega) (h0.trans cf.symm)) (by omega) le_rfl (by omega)
    (by rw [(a false).congr xr, (a false).congr yt]; exact rise false)
  have eq : 2*(x+d)-g = 2*x-f := by omega
  have bad1 := w.target a x d bad g (x+d) true cg h1
    (he g le_rfl (x+d) (by omega) (h1.trans cg.symm)) (by omega) (by omega) (by omega)
    (by rw [(a true).congr dr, eq, (a true).congr yt]; exact rise true)
  rw [eq] at bad1
  cases hc : w.color (2*x-f)
  · exact bad0 hc
  · exact bad1 hc

end Erdos197.Avoiding

end

/-! ## Opposite -/

section
namespace Erdos197.Avoiding
variable {q : ℕ} (w : Avoiding)

/-- A reflection and then a second reflection, keeping enough powers of two
in the congruences for the final common target. -/
private theorem reflected {q x r t f j : ℕ} (hx : x ≡ r [MOD q])
    (hf : f+t = 2*r + 4*q*j) (small : f < x) : 2*x-f ≡ t [MOD q] := by
  have hd : f+t ≡ 2*r [MOD q] := by
    rw [hf, Nat.mul_assoc 4 q j, Nat.mul_left_comm 4 q j]
    exact Nat.add_mul_mod_self_left _ _ _
  have h : f+(2*x-f) ≡ f+t [MOD q] := by
    rw [Nat.add_sub_of_le (by omega : f ≤ 2*x)]
    exact (hx.mul_left 2).trans hd.symm
  exact Nat.ModEq.add_left_cancel' f h

private theorem collision {x d f g b e : ℕ} (late : f+g+b+e < x)
    (eq : 4*d+2*f+b = 2*g+e) : 2*(2*x-f)-b = 2*(2*(x+d)-g)-e := by
  omega

set_option maxHeartbeats 420000 in
theorem opposite_targets (a : Bool → Code q) (s r t : ℕ)
    (s0 : (a false).idx s + 3 ≤ (a false).idx r)
    (t0 : (a false).idx r + 3 ≤ (a false).idx t)
    (t1 : (a true).idx t + 3 ≤ (a true).idx r)
    (s1 : (a true).idx r + 3 ≤ (a true).idx s) :
    ∃ d : ℕ, 0 < d ∧ q ∣ d ∧ ∃ N, ∀ x ≥ N, x ≡ r [MOD q] →
      w.color x = false → w.color (x+d) = true → w.Reversal a x d := by
  have hq := (a false).positive
  obtain ⟨f, _, cf, i, ei⟩ := w.anchor false (4*q) r t 0 (by omega)
  obtain ⟨g, _, cg, j, ej⟩ := w.anchor true (4*q) r s 0 (by omega)
  obtain ⟨b, _, cb, k, ek⟩ := w.anchor true (4*q) t r 0 (by omega)
  obtain ⟨e, he, ce, l, el⟩ := w.anchor false (4*q) s r (2*f+b+1) (by omega)
  obtain ⟨N, hN, early⟩ := w.before_all (f+g+b+e)
  let d := q*(2*j+l-(2*i+k))
  have eq : 4*d+2*f+b = 2*g+e := by
    have v := ei
    have u := ej
    have h := ek
    have m := el
    rw [Nat.mul_assoc] at v u h m
    unfold d
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm q 2,
      Nat.mul_left_comm q 2]
    omega
  have dv : q ∣ d := dvd_mul_right _ _
  refine ⟨d, by omega, dv, N+1, ?_⟩
  clear he
  intro x hx xr h0 h1
  have late : f+g+b+e < x := by omega
  by_contra bad
  have dr : x+d ≡ r [MOD q] := by
    have h := xr.add (Nat.modEq_zero_iff_dvd.mpr dv)
    rwa [Nat.add_zero] at h
  let u := 2*x-f
  let y := 2*(x+d)-g
  have eu : u ≡ t [MOD q] := reflected xr ei (by omega)
  have ey : y ≡ s [MOD q] := reflected dr ej (by omega)
  have cu : w.color u = true := by
    have h : w.color u ≠ false := w.target a x d bad f x false cf h0
      (early f (by omega) x (by omega) (h0.trans cf.symm)) (by omega) le_rfl (by omega)
      (by rw [(a false).congr xr, (a false).congr (show 2*x-f ≡ t [MOD q] from eu)]; exact t0)
    simpa using h
  have cy : w.color y = false := by
    have h : w.color y ≠ true := w.target a x d bad g (x+d) true cg h1
      (early g (by omega) (x+d) (by omega) (h1.trans cg.symm)) (by omega) (by omega) (by omega)
      (by rw [(a true).congr dr, (a true).congr (show 2*(x+d)-g ≡ s [MOD q] from ey)]; exact s1)
    simpa using h
  have hu : x ≤ u ∧ u ≤ 2*(x+d) := by unfold u; omega
  have hy : x ≤ y ∧ y ≤ 2*(x+d) := by unfold y; omega
  have ub := reflected eu ek (by omega)
  have ye := reflected ey el (by omega)
  have no1 := w.target a x d bad b u true cb cu
    (early b (by omega) u (by omega) (cu.trans cb.symm)) (by omega) hu.1 hu.2
    (by rw [(a true).congr eu, (a true).congr ub]; exact t1)
  have no0 := w.target a x d bad e y false ce cy
    (early e (by omega) y (by omega) (cy.trans ce.symm)) (by omega) hy.1 hy.2
    (by rw [(a false).congr ey, (a false).congr ye]; exact s0)
  have same : 2*u-b = 2*y-e := collision late eq
  rw [same] at no1
  cases h : w.color (2*y-e)
  · exact no0 h
  · exact no1 h

end Erdos197.Avoiding

end

/-! ## Switch -/

section
namespace Erdos197.Avoiding
variable {q : ℕ} (w : Avoiding)

/-- In either orientation of the two binary orders there is a fixed
residue and step at which every late colour change forces an inversion. -/
theorem change_forces (a : Bool → Code q) (hq : 17 ≤ q) :
    ∃ d : ℕ, 0 < d ∧ q ∣ d ∧ ∃ r N, ∀ x ≥ N, x ≡ r [MOD q] →
      w.color x = false → w.color (x+d) = true → w.Reversal a x d := by
  rcases (a false).alternatives (a true) hq with
    ⟨r, t, hr, ht⟩ | ⟨s, r, t, hs, ht, ht', hs'⟩
  · have rise (b : Bool) : (a b).idx r + 3 ≤ (a b).idx t := by
      cases b
      · exact hr
      · exact ht
    obtain ⟨d, hd, dv, N, force⟩ := w.same_targets a r t rise
    exact ⟨d, hd, dv, r, N, force⟩
  · obtain ⟨d, hd, dv, N, force⟩ := w.opposite_targets a s r t hs ht ht' hs'
    exact ⟨d, hd, dv, r, N, force⟩

theorem switch_between (x d k : ℕ) (h : w.color x = false)
    (h' : w.color (x+d*k) = true) :
    ∃ j < k, w.color (x+d*j) = false ∧ w.color (x+d*j+d) = true := by
  induction k with
  | zero => simp [h] at h'
  | succ k ih =>
    by_cases yes : w.color (x+d*k) = true
    · obtain ⟨j, hj, h1, h2⟩ := ih yes
      exact ⟨j, by omega, h1, h2⟩
    · rw [Nat.mul_succ, ← Nat.add_assoc] at h'
      exact ⟨k, Nat.lt_succ_self _, by simpa using yes, h'⟩

/-- No two binary orders on residues of a fixed depth at least five can
explain all sufficiently late comparisons with a three-bin margin. -/
theorem late_reversal (a : Bool → Code q) (hq : 17 ≤ q) (M : ℕ) :
    ∃ x ≥ M, ∃ d ≤ x, w.Reversal a x d := by
  obtain ⟨d, hd, dv, r, N, force⟩ := w.change_forces a hq
  obtain ⟨i, hi, c0⟩ := w.recurrent false r q (by omega) (N+M+d)
  let x := r+q*i
  have bound : N+M+d ≤ x := by
    have := Nat.le_mul_of_pos_left i (by omega : 0 < q)
    unfold x
    omega
  obtain ⟨k, _, c1⟩ := w.recurrent true x d hd 0
  obtain ⟨j, _, e, f⟩ := w.switch_between x d k c0 c1
  refine ⟨x+d*j, by omega, d, by omega, force _ (by omega) ?_ e f⟩
  have e1 : x ≡ r [MOD q] := Nat.add_mul_mod_self_left r q i
  have e2 : d*j ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv _)
  simpa only [Nat.add_zero] using e1.add e2

end Erdos197.Avoiding

end

/-! ## Aligned -/

section
namespace Erdos197.Avoiding
open Finset
variable {q : ℕ} (w : Avoiding)

/-- If two long intervals with few holes are ordered from left to right,
one can choose aligned points in the required residue class. -/
theorem aligned {l r d : ℕ} (hq : 0 < q) (hd : 0 < d) (lr : l ≤ r)
    (u : ℕ) (E : Finset ℕ) :
    ∃ x k : ℕ, x ≡ u [MOD q] ∧ x ∉ E ∧ x + d*k ∉ E ∧
      l ≤ x ∧ x < l + q*(2*E.card+1) ∧
      r ≤ x + d*k ∧ x + d*k < r + d + q*(2*E.card+1) := by
  let k := (r-l)/d + 1
  have dist : r ≤ l+d*k ∧ l+d*k ≤ r+d := by
    unfold k
    rw [Nat.mul_succ]
    have := Nat.div_add_mod (r-l) d
    have := Nat.mod_lt (r-l) hd
    omega
  let b := (u + (q-1)*l)%q
  have hb : b < q := Nat.mod_lt _ hq
  have base : l+b ≡ u [MOD q] := by
    unfold b Nat.ModEq
    rw [Nat.add_mod_mod]
    have e : q*l = (q-1)*l+l := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, Nat.succ_mul]
    rw [show l + (u + (q-1)*l) = u + q*l by omega, Nat.add_mul_mod_self_left]
  let f (i : ℕ) := l+b+q*i
  have inj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)
  obtain ⟨i, hi, e1, e2⟩ := escape_two E f (fun j ↦ f j+d*k) inj
    (fun _ _ e ↦ inj (Nat.add_right_cancel e))
  have cong : f i ≡ u [MOD q] := by
    unfold f Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
    exact base
  have bd : f i < l + q*(2*E.card+1) := by
    unfold f
    rw [Nat.mul_succ]
    have := Nat.mul_le_mul_left q hi
    omega
  refine ⟨f i, k, cong, e1, e2, by unfold f; omega, bd, ?_, ?_⟩
  · unfold f
    omega
  · omega

/-- A finite common-target obstruction, with the allowed interval endpoints,
the stride and the number of excluded integers explicit in the bound. -/
theorem two_intervals (a : Bool → Code q) (hq : 17 ≤ q) :
    ∃ d N : ℕ, 0 < d ∧ ∀ l ≥ N, ∀ r ≥ l, ∀ E : Finset ℕ,
      let width := q*(2*E.card+1)
      (∀ z, l ≤ z → z < l+width → z ∉ E → w.color z = false) →
      (∀ z, r ≤ z → z < r+d+width → z ∉ E → w.color z = true) →
      ∃ i j c, l ≤ i ∧ i < j ∧ j < 4*(r+d+width) ∧
        w.color i = c ∧ w.color j = c ∧
        (a c).idx i + 3 ≤ (a c).idx j ∧ w.pos j < w.pos i := by
  obtain ⟨d, hd, dv, u, N, force⟩ := w.change_forces a hq
  refine ⟨d, N, hd, ?_⟩
  intro l hN r hl E width h0 h1
  obtain ⟨x, k, xu, ex, ey, xl, xu', yr, yu⟩ := aligned (q := q) (by omega) hd hl u E
  obtain ⟨j, jk, c0, c1⟩ := w.switch_between x d k (h0 x xl xu' ex) (h1 _ yr yu ey)
  have rr : x+d*j ≡ u [MOD q] := by
    have e : d*j ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv _)
    simpa only [Nat.add_zero] using xu.add e
  obtain ⟨y, z, c, h2, h3, h4, rest⟩ := force (x+d*j) (by omega) rr c0 c1
  have cap := Nat.mul_le_mul_left d (show j+1 ≤ k from jk)
  rw [Nat.mul_succ] at cap
  change x + d*k < r+d+width at yu
  exact ⟨y, z, c, by omega, h3, by omega, rest⟩

end Erdos197.Avoiding

end

/-! ## Reversal -/

section
namespace Erdos197.Density
open Filter Finset
variable {U : Scale} {R y : ℝ} {q : ℕ}

theorem reversal (hu : Large U) (hr : 1 < R) (cap : R ≤ 2)
    (hs : Start U false R (y/2)) (ht : Start U true R y)
    (A : Bool → Code q) (hq : 17 ≤ q) :
    ∀ᶠ (p : World) in U, ∃ i j c, i ∈ points p c (y/2) (10*y) ∧
      j ∈ points p c (y/2) (10*y) ∧ (A c).idx i + 3 ≤ (A c).idx j ∧
      p.w.pos j < p.w.pos i := by
  have py := ht.1
  have ps := hs.1
  have s := hs.gap.scarce hu ps.le
  have t := ht.gap.scarce hu py.le
  let E (p : World) := points p true (y/2) (R*(y/2)) ∪ points p false y (R*y)
  have small : Slim U (fun p ↦ (E p).card) :=
    (Slim.add s t).mono (Eventually.of_forall fun _ ↦ card_union_le _ _)
  choose d N hd force using fun w : Avoiding ↦ w.two_intervals A hq
  let k (p : World) := q*(2*(E p).card+1)
  have ks : Slim U k := ((small.mul 2).add (hu.slim (fun _ ↦ 1))).mul q
  have ls : y/2 < R*(y/2) := by linarith [mul_lt_mul_of_pos_right hr ps]
  have lt : y < R*y := by linarith [mul_lt_mul_of_pos_right hr py]
  have len : 0 < 10*y-4*(R*y) := by linarith [mul_le_mul_of_nonneg_right cap py.le]
  filter_upwards [fits hu ps.le ls ks, fits hu py.le lt ((hu.slim d).add ks),
    (hu.slim N).lt_fraction hu ps, hu.mult 4 _ len] with p h0 h1 hn big
  let l := first p (y/2)
  let r := first p y
  have left : y/2*p.n < (l : ℝ) := (first_bounds p ps.le).1
  have low : N p.w ≤ l := by exact_mod_cast (hn.trans left).le
  have lr : l ≤ r := by
    unfold l r first
    exact Nat.add_le_add_right (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by linarith : y/2 ≤ y) (Nat.cast_nonneg _))) _
  change l + k p ≤ stop p (R*(y/2)) at h0
  change r + (d p.w + k p) ≤ stop p (R*y) at h1
  have red (z : ℕ) (lz : l ≤ z) (zl : z < l+k p) (ne : z ∉ E p) :
      p.w.color z = false := by
    cases e : p.w.color z with
    | false => rfl
    | true =>
      exact (ne (mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨(in_block ps.le).mpr ⟨lz,zl.trans_le h0⟩,e⟩)))).elim
  have blue (z : ℕ) (rz : r ≤ z) (zr : z < r+d p.w+k p) (ne : z ∉ E p) :
      p.w.color z = true := by
    cases e : p.w.color z with
    | true => rfl
    | false =>
      exact (ne (mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨(in_block py.le).mpr ⟨rz,by omega⟩,e⟩)))).elim
  obtain ⟨i,j,c,li,ij,jh,ci,cj,rest⟩ := force p.w l low r lr (E p) red blue
  change j < 4*(r+d p.w+k p) at jh
  have jj : (j : ℝ) < 4*(stop p (R*y) : ℝ) := by
    exact_mod_cast (by omega : j < 4*stop p (R*y))
  have far : (j : ℝ) < 10*y*p.n := by linarith [(stop_bounds p (py.trans lt).le).2]
  have lo : y/2*p.n < (i : ℝ) := left.trans_le (by exact_mod_cast li)
  have mid : (i : ℝ) < j := by exact_mod_cast ij
  exact ⟨i,j,c,mem_points.mpr ⟨⟨lo,mid.trans far⟩,ci⟩,
    mem_points.mpr ⟨⟨lo.trans mid,far⟩,cj⟩,rest⟩

end Erdos197.Density

end

/-! ## Uniform -/

section
namespace Erdos197.Density
open Filter

/-- The numerical lower bound is independent of the ordering. The
threshold may depend on it. In particular we may restrict to a different
progression before using the bound. -/
def Uniform (c : Bool) (a b : ℝ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ w : Avoiding, ∃ M : ℕ, ∀ n ≥ M, n ≤ K * (points ⟨w,n⟩ c a b).card

theorem large_of_failure {c : Bool} {a b : ℝ} (fail : ¬Uniform c a b) :
    ∃ U : Scale, Large U ∧ Scarce U c a b := by
  classical
  unfold Uniform at fail
  push Not at fail
  let I := ℕ × (Avoiding → ℕ)
  have each (i : I) : ∃ p : World, i.2 p.w ≤ p.n ∧ (i.1+1)*(points p c a b).card < p.n := by
    obtain ⟨w, h⟩ := fail (i.1 + 1) (by omega)
    obtain ⟨n, hn, hit⟩ := h (i.2 w)
    exact ⟨⟨w,n⟩,hn,hit⟩
  choose u hu hlt using each
  let F : Ultrafilter I := Ultrafilter.of atTop
  refine ⟨F.map u, ?_, ?_⟩
  · intro f
    change ∀ᶠ (i : I) in F, f (u i).w ≤ (u i).n
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ((0,f) : I)] with i hi
    exact (hi.2 (u i).w).trans (hu i)
  · intro L
    change ∀ᶠ (i : I) in F, L * (points (u i) c a b).card ≤ (u i).n
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ((L, fun _ ↦ 0) : I)] with i hi
    have le : L ≤ i.1 := hi.1
    exact (Nat.mul_le_mul_right _ (show L ≤ i.1+1 by omega)).trans (hlt i).le

end Erdos197.Density

end

/-! ## Every -/

section
namespace Erdos197.Density
open Starts Filter

theorem no_maximum {U : Scale} {R : ℝ} {c : Bool}
    (hu : Minimal U) (hr : 1 < R) (cap : R ≤ 2)
    (mx : ∀ k, MaxGap (Support U k) R) (gap : Gap U c 1 R) : False := by
  obtain ⟨a,b,y,ha,fa,hb,fb,hs,ht,py,small⟩ := (axes_of_gap hu hr mx gap).inner_pair
  let S := ha.guide hu hr
  let T := hb.guide hu hr
  let A : Bool → Code (2^5) := fun k ↦ if k then (T.ref 5).code else (S.ref 5).code
  have ay := small.trans (min_le_left _ _)
  have by' := small.trans (min_le_right _ _)
  have le : y/2 ≤ 10*y := by linarith
  have upperS : 10*y < 2*(R*a) := by linarith [mul_lt_mul_of_pos_right hr ha.1]
  have upperT : 10*y < 2*(R*b) := by linarith [mul_lt_mul_of_pos_right hr hb.1]
  have os := S.ordered 5 le (fun x l r ↦
    S.to_zero hr (mx false) ha fa x (by linarith) (r.trans_lt upperS))
  have ot := T.ordered 5 le (fun x l r ↦
    T.to_zero hr (mx true) hb fb x (by linarith) (r.trans_lt upperT))
  obtain ⟨p,⟨i,j,k,hi,hj,e,lt⟩,s,t⟩ :=
    ((reversal hu.1 hr cap hs ht A (by decide)).and (os.and ot)).exists
  cases k
  · change (S.ref 5).code.idx i + 3 ≤ (S.ref 5).code.idx j at e
    exact (not_lt_of_ge lt.le) (s i hi j hj (by omega))
  · change (T.ref 5).code.idx i + 3 ≤ (T.ref 5).code.idx j at e
    exact (not_lt_of_ge lt.le) (t i hi j hj (by omega))

/-- No positive scaled interval can be asymptotically monochromatic.
The constant depends only on the endpoints and the requested colour,
even after restricting the order to a fixed arithmetic progression. -/
theorem uniform (c : Bool) {a b : ℝ} (ha : 0 < a) (hab : a < b) : Uniform c a b := by
  by_contra fail
  obtain ⟨V,hv,s⟩ := large_of_failure fail
  have gap : Gap V c a b := fun _ _ x y ↦ s.sub x.le y.le
  have e := normalized hv gap ha
  have sn : ratios.Nonempty := ⟨_,e⟩
  have lb : 1 < b/a := (one_lt_div ha).mpr hab
  have hr := lb.trans_le (le_csSup upper e)
  have cap : sSup ratios ≤ 2 := by
    apply csSup_le sn
    rintro x ⟨W,k,h,g⟩
    exact no_long_gap h g
  obtain ⟨U,k,hu,g⟩ := attain sn
  exact no_maximum hu hr cap (maximal_gap hu.1) g

end Erdos197.Density

end

/-! ## Progressions -/

section
namespace Erdos197.Density
open Filter Finset

theorem eventually_world {P : World → Prop}
    (h : ∀ U : Scale, Large U → ∀ᶠ (p : World) in U, P p) :
    ∀ w : Avoiding, ∃ M : ℕ, ∀ n ≥ M, P ⟨w,n⟩ := by
  intro w
  by_contra! no
  choose n hn bad using no
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  let u (i : ℕ) : World := ⟨w,n i⟩
  have large : Large (F.map u) := by
    intro f
    change ∀ᶠ (i : ℕ) in F, f w ≤ n i
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop (f w)] with i hi
    exact hi.trans (hn i)
  have e : ∀ᶠ (i : ℕ) in F, P (u i) := h _ large
  obtain ⟨i,hi⟩ := e.exists
  exact bad i hi

/-- A uniform lower bound per progression. The factor d on the right
accounts for the spacing of the underlying residue class. -/
theorem progressions (c : Bool) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ K : ℕ, 0 < K ∧ ∀ (d r : ℕ), 0 < d → ∀ w : Avoiding, ∃ M : ℕ,
      ∀ n ≥ M, n ≤ d*K*(lane ⟨w,n⟩ c a b r d).card := by
  obtain ⟨x, ax, xb⟩ := exists_between hab
  obtain ⟨y, xy, yb⟩ := exists_between xb
  obtain ⟨K,hk,h⟩ := uniform c (ha.trans ax) xy
  choose N hn using h
  refine ⟨2*K,by omega,?_⟩
  intro d r hd
  apply eventually_world (P := fun p ↦ p.n ≤ d*(2*K)*(lane p c a b r d).card)
  intro U hu
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < 1/(d : ℝ) := by positivity
  let f := zoom r d hd (1/(d : ℝ))
  have lo : a < (d : ℝ)*(1/d)*x := by rwa [mul_one_div_cancel dp.ne', one_mul]
  have hi : (d : ℝ)*(1/d)*y < b := by rwa [mul_one_div_cancel dp.ne', one_mul]
  have size : ∀ᶠ (p : World) in U, N (f p).w ≤ (f p).n := hu.zoom r d hd hs N
  filter_upwards [hu.zoom_points r d hd hs c lo hi, size, hu.above (2*d)]
    with p hit bound big
  have e : (points (f p) c x y).card ≤ (lane p c a b r d).card := by
    apply card_le_card_of_injOn (fun i ↦ r+d*i)
    · exact fun i hi ↦ mem_filter.mpr ⟨hit i hi,Nat.add_mul_mod_self_left _ _ _⟩
    · exact fun _ _ _ _ eq ↦ Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel eq)
  have small := (hn (f p).w (f p).n bound).trans (Nat.mul_le_mul_left K e)
  have limit : 1/(d : ℝ)*p.n < ((f p).n : ℝ) + 1 := Nat.lt_floor_add_one _
  have out : (p.n : ℝ) < (d : ℝ) * ((f p).n + (1 : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left limit dp
    rwa [← mul_assoc, mul_one_div_cancel dp.ne', one_mul] at hmul
  have n : p.n < d*((f p).n+1) := by exact_mod_cast out
  rw [Nat.mul_succ] at n
  have cnt := Nat.mul_le_mul_left d small
  rw [← Nat.mul_assoc] at cnt
  rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc 2 d, Nat.mul_assoc 2]
  omega

end Erdos197.Density

end
