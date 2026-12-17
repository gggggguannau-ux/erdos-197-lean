import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.Compact
import SampleOrders
import Statement

/-! ## Spectrum -/

/-!
Only frequencies modulo a rational constant and an error of order 1/N
require extra phase coordinates. We choose a simultaneous rational
linear splitting, so that division by integers also acts on the phases.
-/
noncomputable section
namespace Erdos197.Limits
open Filter

abbrev Freq := ℕ → ℝ

def slow (U : Ultrafilter ℕ) : Submodule ℚ Freq where
  carrier := {f | ∃ r : ℚ, ∃ C : ℝ, ∀ᶠ (n : ℕ) in U, |(n : ℝ) * (f n - r)| ≤ C}
  zero_mem' := ⟨0,0,Eventually.of_forall fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨r,C,hc⟩ ⟨s,D,hd⟩
    refine ⟨r+s,C+D,?_⟩
    filter_upwards [hc,hd] with n h k
    rw [Pi.add_apply,Rat.cast_add,show (n : ℝ) * (f n+g n-((r : ℝ)+s)) =
      n*(f n-r)+n*(g n-s) by ring]
    exact (abs_add_le _ _).trans (add_le_add h k)
  smul_mem' := by
    rintro a f ⟨r,C,hc⟩
    refine ⟨a*r,|(a : ℝ)| * C,?_⟩
    filter_upwards [hc] with n h
    rw [Pi.smul_apply,Rat.smul_def,Rat.cast_mul,
      show (n : ℝ)*((a : ℝ)*f n-a*r) = a*(n*(f n-r)) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

def boundedFreq : Submodule ℚ Freq where
  carrier := {f | ∃ C : ℝ, ∀ n, |f n| ≤ C}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro f g ⟨C,hc⟩ ⟨D,hd⟩
    exact ⟨C+D,fun n ↦ (abs_add_le _ _).trans (add_le_add (hc n) (hd n))⟩
  smul_mem' := by
    rintro a f ⟨C,hc⟩
    refine ⟨|(a : ℝ)| * C, fun n ↦ ?_⟩
    rw [Pi.smul_apply,Rat.smul_def,abs_mul]
    exact mul_le_mul_of_nonneg_left (hc n) (abs_nonneg _)

structure Spectrum (U : Ultrafilter ℕ) (ι : Type) (f : ι → Freq) where
  phase : Submodule ℚ Freq
  small : Countable phase
  bounded : phase ≤ boundedFreq
  separate : Disjoint phase (slow U)
  represent : ∀ i, ∃ g ∈ phase, f i - g ∈ slow U

theorem spectrum {ι : Type} [Countable ι] (U : Ultrafilter ℕ)
    (f : ι → Freq) (bounded : ∀ i, f i ∈ boundedFreq) :
    Nonempty (Spectrum U ι f) := by
  let V := Submodule.span ℚ (Set.range f)
  have hV : V ≤ boundedFreq := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact bounded i)
  let J := V ⊓ slow U
  obtain ⟨W,hW⟩ := J.exists_isCompl
  let G := V ⊓ W
  have sub : G ≤ V := inf_le_left
  have ct : Countable G := by
    let _ : Countable V := by unfold V; infer_instance
    exact Function.Injective.countable (Submodule.inclusion_injective sub)
  refine ⟨⟨G,ct,sub.trans hV,?_,?_⟩⟩
  · apply Disjoint.mono_left (show G ≤ G from le_rfl)
    rw [disjoint_iff]
    apply le_bot_iff.mp
    intro x hx
    have e : x ∈ J ⊓ W := ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
    rwa [hW.inf_eq_bot] at e
  · intro i
    have v : f i ∈ V := Submodule.subset_span (Set.mem_range_self i)
    have mem : f i ∈ J ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u,hu,g,hg,e⟩ := Submodule.mem_sup.mp mem
    have eg : f i - u = g := by rw [← e,add_sub_cancel_left]
    have eu : f i - g = u := by rw [← e,add_sub_cancel_right]
    exact ⟨g,⟨eg ▸ V.sub_mem v hu.1,hg⟩,eu.symm ▸ hu.2⟩

end Erdos197.Limits

end

/-! ## Mass -/

/-!
A summable weight for ranking all integers at every scale. Rational
tails simplify both normalization and the lower bound on compact windows.
-/
noncomputable section
namespace Erdos197.Limits
open Finset

def tail (N j : ℕ) : ℝ := (N : ℝ)/(N + (j : ℝ))
def mass (N j : ℕ) : ℝ := tail N j - tail N (j+1)

variable {N : ℕ}

theorem mass_eq (hN : 0 < N) (j : ℕ) :
    mass N j = (N : ℝ) / (((N : ℝ)+j)*(N+j+1 : ℝ)) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold mass tail
  push_cast
  field_simp
  ring

theorem mass_pos (hN : 0 < N) (j : ℕ) : 0 < mass N j := by
  rw [mass_eq hN]
  positivity

theorem mass_upper (hN : 0 < N) (j : ℕ) : mass N j ≤ 1/(N : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mass_eq hN,div_le_div_iff₀ (by positivity) hn,one_mul]
  exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) j])
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) hn.le (by positivity)

theorem mass_lower (hN : 0 < N) {B j : ℕ} (hj : j < B*N) :
    1/(((B : ℝ)+1)^2*N) ≤ mass N j := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have bound : (j : ℝ)+1 ≤ B*(N : ℝ) := by exact_mod_cast hj
  rw [mass_eq hN,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have l : (N : ℝ)+j ≤ (B+1 : ℝ)*N := by linarith
  have r : (N : ℝ)+j+1 ≤ (B+1 : ℝ)*N := by linarith
  apply (mul_le_mul l r (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem mass_range (hN : 0 < N) (m : ℕ) :
    ∑ j ∈ range m, mass N j = 1 - tail N m := by
  unfold mass
  rw [sum_range_sub' (tail N)]
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [tail,Nat.cast_zero,add_zero,div_self hn.ne']

theorem mass_total (hN : 0 < N) (S : Finset ℕ) :
    ∑ j ∈ S, mass N j ≤ 1 := by
  let m := S.sup id + 1
  have sub : S ⊆ range m := fun j hj ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  apply (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ ↦ (mass_pos hN j).le)).trans
  rw [mass_range hN]
  unfold tail
  exact sub_le_self _ (by positivity)

end Erdos197.Limits

end

/-! ## Score -/

noncomputable section
namespace Erdos197.Limits
open Finset
variable (w : Avoiding) (N : ℕ)

/-- A finite predecessor set, even for a rank function with gaps. -/
def prior (n : ℕ) : Finset ℕ :=
  (range (w.bounded (w.color n) (w.pos n)).choose).filter
    fun j ↦ w.color j = w.color n ∧ w.pos j < w.pos n

theorem mem_prior {j n : ℕ} :
    j ∈ prior w n ↔ w.color j = w.color n ∧ w.pos j < w.pos n := by
  rw [prior,mem_filter,mem_range]
  exact ⟨fun e ↦ e.2, fun e ↦
    ⟨(w.bounded (w.color n) (w.pos n)).choose_spec j e.1 e.2,e⟩⟩

def score (n : ℕ) := ∑ j ∈ prior w n, mass N j

variable {N}

theorem score_bounds (hN : 0 < N) (n : ℕ) :
    0 ≤ score w N n ∧ score w N n ≤ 1 :=
  ⟨sum_nonneg (fun j _ ↦ (mass_pos hN j).le), mass_total hN _⟩

theorem weight_between (hN : 0 < N) {x y : ℕ} (col : w.color x = w.color y)
    (S : Finset ℕ) (le : w.pos x ≤ w.pos y)
    (h : ∀ j ∈ S, w.color j = w.color x ∧ w.pos x ≤ w.pos j ∧ w.pos j < w.pos y) :
    score w N x + ∑ j ∈ S, mass N j ≤ score w N y := by
  have d : Disjoint (prior w x) S := by
    apply disjoint_left.mpr
    exact fun j hj e ↦ (not_lt_of_ge (h j e).2.1) ((mem_prior w).mp hj).2
  have sub : prior w x ∪ S ⊆ prior w y := by
    intro j hj
    apply (mem_prior w).mpr
    rcases mem_union.mp hj with left | right
    · obtain ⟨c,e⟩ := (mem_prior w).mp left
      exact ⟨c.trans col,e.trans_le le⟩
    · exact ⟨(h j right).1.trans col,(h j right).2.2⟩
  unfold score
  rw [← sum_union d]
  exact sum_le_sum_of_subset_of_nonneg sub (fun j _ _ ↦ (mass_pos hN j).le)

theorem score_lt (hN : 0 < N) {x y : ℕ} (col : w.color x = w.color y) :
    score w N x < score w N y ↔ w.pos x < w.pos y := by
  have aux (i j : ℕ) (c : w.color i = w.color j) (e : w.pos i < w.pos j) :
      score w N i < score w N j := by
    have k := weight_between w hN c {i} e.le (by
      intro z hz
      rw [mem_singleton] at hz
      subst z
      exact ⟨rfl,le_rfl,e⟩)
    rw [sum_singleton] at k
    exact (lt_add_of_pos_right _ (mass_pos hN i)).trans_le k
  refine ⟨fun h ↦ ?_,aux x y col⟩
  rcases lt_trichotomy (w.pos x) (w.pos y) with e | e | e
  · exact e
  · exact (h.ne (congrArg (score w N) (w.inj col e))).elim
  · exact (not_lt_of_ge h.le (aux y x col.symm e)).elim

theorem score_before (hN : 0 < N) {x z y : ℕ} (cx : w.color x = w.color z)
    (cy : w.color y = w.color z) (eq : x+y = 2*z) :
    score w N x < score w N z ↔ score w N y < score w N z := by
  rw [score_lt w hN cx, score_lt w hN cy, w.before cx cy eq]

end Erdos197.Limits

end

/-! ## Triple -/

noncomputable section
namespace Erdos197.Limits
open Finset ZMod

variable {M : ℕ} [NeZero M]

def triples (f g h : ZMod M → ℂ) :=
  ∑ x : ZMod M, ∑ z : ZMod M, f x * g z * h (2*z-x)

/-- The middle character is evaluated at negative twice the frequency. -/
theorem triples_fourier (f g h : ZMod M → ℂ) :
    (M : ℂ) * triples f g h =
      ∑ t : ZMod M, dft f t * dft g (-(2*t)) * dft h t := by
  have recover (x z : ZMod M) :
      (M : ℂ) * (f x * g z * h (2*z-x)) =
        ∑ t : ZMod M, (stdAddChar (-(x*t)) * f x) *
          (stdAddChar (-(z * -(2*t))) * g z) * dft h t := by
    have e := congrFun (dft_dft h) (-(2*z-x))
    simp only [neg_neg, smul_eq_mul] at e
    rw [dft_apply] at e
    rw [mul_left_comm, ← e, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [smul_eq_mul,show -(t * -(2*z-x)) = -(x*t) + -(z * -(2*t)) by ring,
      AddChar.map_add_eq_mul]
    ring
  unfold triples
  rw [mul_sum]
  simp_rw [mul_sum,recover]
  simp_rw [show ∀ x : ZMod M, (∑ z : ZMod M, ∑ t : ZMod M,
    (stdAddChar (-(x*t)) * f x) * (stdAddChar (-(z * -(2*t))) * g z) * dft h t) =
    ∑ t : ZMod M, ∑ z : ZMod M,
    (stdAddChar (-(x*t)) * f x) * (stdAddChar (-(z * -(2*t))) * g z) * dft h t
      from fun _ ↦ sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  conv_rhs =>
    lhs
    rw [dft_apply,dft_apply]
  simp only [smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]

theorem energy_le {f : ZMod M → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ t : ZMod M, ‖dft f t‖^2 ≤ (M : ℝ)^2 := by
  rw [Sampling.parseval,sq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have bound : ∑ x, ‖f x‖^2 ≤ ∑ _x : ZMod M, (1 : ℝ) := by
    exact sum_le_sum fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf _)
  simpa using bound

theorem many_modes {f : ZMod M → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {S : Finset (ZMod M)} {ε : ℝ} (he : 0 ≤ ε) (big : ∀ t ∈ S, ε ≤ ‖dft f t‖) :
    (S.card : ℝ) * ε^2 ≤ (M : ℝ)^2 := by
  have h : ∑ _x ∈ S, ε^2 ≤ ∑ x ∈ S, ‖dft f x‖^2 :=
    sum_le_sum fun x hx ↦ pow_le_pow_left₀ he (big x hx) 2
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ ↦ sq_nonneg _)).trans
    (energy_le hf))

end Erdos197.Limits

end

/-! ## Rank Tests -/

noncomputable section
namespace Erdos197.Limits
open ZMod Finset

/-- The countable family of time, colour and rank tests. -/
structure Test where
  start : ℚ
  stop : ℚ
  color : Bool
  lo : ℚ
  hi : ℚ
deriving Countable

namespace Test

variable {M N : ℕ}

def holds (T : Test) (w : Avoiding) (N j : ℕ) : Prop :=
  (T.start : ℝ)*N < j ∧ (j : ℝ) < (T.stop : ℝ)*N ∧
    w.color j = T.color ∧ (T.lo : ℝ) < score w N j ∧ score w N j < (T.hi : ℝ)

open scoped Classical in
def indicator (T : Test) (w : Avoiding) (N : ℕ) (j : ZMod M) : ℂ :=
  if T.holds w N j.val then 1 else 0

theorem norm_le (T : Test) (w : Avoiding) (N : ℕ) (j : ZMod M) :
    ‖T.indicator w N j‖ ≤ 1 := by
  unfold indicator
  split <;> simp

theorem val_small {T : Test} {w : Avoiding} {j : ZMod M}
    (h : T.holds w N j.val) (bound : 2*(T.stop : ℝ)*N ≤ M) : 2*j.val < M := by
  have e : 2*(j.val : ℝ) < M := by linarith [h.2.1]
  exact_mod_cast e

variable [NeZero M]

theorem ordinary_ap {i z j : ZMod M} (hi : 2*i.val < M) (hz : 2*z.val < M)
    (hj : 2*j.val < M) (eq : j = 2*z-i) : i.val+j.val = 2*z.val := by
  have e : ((i.val+j.val : ℕ) : ZMod M) = ((2*z.val : ℕ) : ZMod M) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,natCast_zmod_val,natCast_zmod_val,
      natCast_zmod_val,eq]
    ring
  have h := congrArg ZMod.val e
  rwa [val_natCast_of_lt (by omega : i.val+j.val < M),val_natCast_of_lt hz] at h

theorem zero_count {A B D : Test} (w : Avoiding) (hn : 0 < N)
    (ca : A.color = B.color) (cd : D.color = B.color)
    (left : A.hi ≤ B.lo) (right : B.hi ≤ D.lo)
    (ba : 2*(A.stop : ℝ)*N ≤ M) (bb : 2*(B.stop : ℝ)*N ≤ M)
    (bd : 2*(D.stop : ℝ)*N ≤ M) :
    triples (M := M) (A.indicator w N) (B.indicator w N) (D.indicator w N) = 0 := by
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro z _
  let y := 2*z-x
  have impossible (a : A.holds w N x.val) (b : B.holds w N z.val)
      (d : D.holds w N y.val) : False := by
    have eq := ordinary_ap (val_small a ba) (val_small b bb) (val_small d bd) rfl
    have cx := (a.2.2.1.trans ca).trans b.2.2.1.symm
    have cy := (d.2.2.1.trans cd).trans b.2.2.1.symm
    have e := score_before w hn cx cy eq
    have l : (A.hi : ℝ) ≤ B.lo := by exact_mod_cast left
    have r : (B.hi : ℝ) ≤ D.lo := by exact_mod_cast right
    exact (not_lt_of_ge ((b.2.2.2.2.trans_le r).trans d.2.2.2.1).le)
      (e.mp ((a.2.2.2.2.trans_le l).trans b.2.2.2.1))
  change A.indicator w N x * B.indicator w N z * D.indicator w N y = 0
  unfold indicator
  split
  · split
    · rename_i a b
      rw [if_neg (impossible a b),mul_zero]
    · simp
  · simp

end Test
end Erdos197.Limits

end

/-! ## Mode List -/

noncomputable section
namespace Erdos197.Limits
open Finset ZMod

variable {M : ℕ} [NeZero M]

theorem list_modes (f : ZMod M → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (k : ℕ) (hk : 0 < k) :
    ∃ L : ℕ → ZMod M, ∀ t : ZMod M, (M : ℝ) ≤ k * ‖dft f t‖ →
      ∃ j < k^2, t = L j := by
  classical
  let S := univ.filter fun t ↦ (M : ℝ) ≤ k * ‖dft f t‖
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have mp : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have b : (S.card : ℝ) * ((M : ℝ)/k)^2 ≤ (M : ℝ)^2 := by
    apply many_modes hf (by positivity)
    exact fun _ ht ↦ (div_le_iff₀' kp).mpr (mem_filter.mp ht).2
  have cap : S.card ≤ k^2 := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm ((M : ℝ)^2)] at b
    exact_mod_cast (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (M : ℝ)^2)).mp b
  let e := Fintype.equivFin S
  let L (i : ℕ) := if h : i < Fintype.card S then
    (e.symm ⟨i,h⟩).val else 0
  refine ⟨L,fun t ht ↦ ?_⟩
  let x : S := ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  have he := (e x).isLt
  refine ⟨(e x).val,he.trans_le (by simpa using cap),?_⟩
  unfold L
  rw [dif_pos he,Fin.eta,Equiv.symm_apply_apply]

/-- An odd grid avoids any loss in the middle Fourier factor. -/
def grid (D N : ℕ) := 2*(D*N)+1
instance (D N : ℕ) : NeZero (grid D N) := ⟨by unfold grid; omega⟩

theorem grid_odd (D N : ℕ) : Nat.Coprime 2 (grid D N) := by
  rw [Nat.coprime_two_left]
  exact ⟨D*N,rfl⟩

def frequency {D : ℕ} (t : ∀ n, ZMod (grid D n)) (n : ℕ) :=
  ((t n).val : ℝ) / (grid D n : ℝ)

theorem frequency_bounds {D : ℕ} (t : ∀ n, ZMod (grid D n)) (n : ℕ) :
    0 ≤ frequency t n ∧ frequency t n < 1 := by
  have p : (0 : ℝ) < grid D n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  unfold frequency
  exact ⟨by positivity,(div_lt_one p).mpr (by exact_mod_cast (t n).val_lt)⟩

end Erdos197.Limits

end

/-! ## Capture -/

noncomputable section
namespace Erdos197.Limits
open Filter ZMod

structure Address where
  test : Test
  D : ℕ
  k : ℕ
  j : ℕ
deriving Countable

def mode (w : Avoiding) (T : Test) (D k j n : ℕ) : ZMod (grid D n) :=
  (list_modes (M := grid D n) (T.indicator w n) (T.norm_le w n)
    (k+1) (Nat.succ_pos k)).choose j

def listed (w : Avoiding) (i : Address) : Freq :=
  frequency (mode w i.test i.D i.k i.j)

def select (U : Ultrafilter ℕ) (w : Avoiding) : Spectrum U Address (listed w) :=
  Classical.choice (spectrum U (listed w) (by
    intro i
    refine ⟨1,fun n ↦ ?_⟩
    have e := frequency_bounds (mode w i.test i.D i.k i.j) n
    exact (abs_of_nonneg e.1).le.trans e.2.le))

variable {U : Ultrafilter ℕ} {w : Avoiding} {D : ℕ}

theorem fixed_index {m : ℕ} {P : ℕ → ℕ → Prop}
    (hit : ∀ᶠ n in U, ∃ j < m, P n j) : ∃ j, ∀ᶠ n in U, P n j := by
  by_contra no
  have each (i : Fin m) : ∀ᶠ n in U, ¬ P n i.val := by
    apply Ultrafilter.frequently_iff_eventually.mp
    intro h
    exact no ⟨i.val,h.mono (fun _ e ↦ not_not.mp e)⟩
  obtain ⟨n,⟨j,hj,e⟩,hn⟩ := (hit.and (eventually_all.mpr each)).exists
  exact hn ⟨j,hj⟩ e

/-- Every significant Fourier coefficient on any of our cyclic grids
is accounted for by the same countable family of phases. -/
theorem capture (S : Spectrum U Address (listed w))
    (T : Test) (t : ∀ n, ZMod (grid D n)) (k : ℕ)
    (h : ∀ᶠ n in U, (grid D n : ℝ) ≤ (k+1 : ℝ) * ‖dft (T.indicator w n) (t n)‖) :
    ∃ g ∈ S.phase, frequency t - g ∈ slow U := by
  have hit : ∀ᶠ n in U, ∃ j < (k+1)^2, t n = mode w T D k j n := by
    filter_upwards [h] with n hn
    exact (list_modes (M := grid D n) (T.indicator w n) (T.norm_le w n)
      (k+1) (Nat.succ_pos k)).choose_spec (t n) (by push_cast; exact hn)
  obtain ⟨j,hj⟩ := fixed_index (P := fun n j ↦ t n = mode w T D k j n) hit
  obtain ⟨g,hg,r,C,e⟩ := S.represent ⟨T,D,k,j⟩
  refine ⟨g,hg,r,C,?_⟩
  filter_upwards [e,hj] with n hn eq
  rw [Pi.sub_apply,frequency,eq]
  exact hn

end Erdos197.Limits

end

/-! ## Characters -/

noncomputable section
namespace Erdos197.Limits

/-- Circle-valued additive functions on H vanishing on a distinguished
element. For rational residues the element is 1, and for the additional
frequencies the condition at 0 is automatic. -/
def characters {H : Type} [AddCommGroup H] (k : H) :
    ClosedAddSubgroup (H → UnitAddCircle) where
  carrier := {f | f k = 0 ∧ ∀ x y, f (x+y) = f x + f y}
  zero_mem' := by simp
  add_mem' := by
    intro f g h j
    change (f+g) k = 0 ∧ ∀ x y, (f+g) (x+y) = (f+g) x + (f+g) y
    constructor
    · rw [Pi.add_apply,h.1,j.1,add_zero]
    · intro x y
      simp only [Pi.add_apply,h.2,j.2]
      abel
  neg_mem' := by
    intro f h
    change (-f) k = 0 ∧ ∀ x y, (-f) (x+y) = (-f) x + (-f) y
    constructor
    · simp only [Pi.neg_apply,h.1,neg_zero]
    · intro x y
      simp only [Pi.neg_apply,h.2,neg_add]
  isClosed' := by
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_eq (continuous_apply k) continuous_const).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x+y)) ((continuous_apply x).add (continuous_apply y)))

abbrev Residues := ↥(characters (1 : ℚ))
abbrev Phases (H : Type) [AddCommGroup H] := ↥(characters (0 : H))

variable {H : Type} [AddCommGroup H] {k : H}

def evaluate (x : H) : ↥(characters k) →+ UnitAddCircle where
  toFun p := p.val x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evaluate_continuous (x : H) : Continuous (evaluate (k := k) x) :=
  (continuous_apply x).comp continuous_subtype_val

def readChar (p : ↥(characters k)) : H →+ UnitAddCircle where
  toFun x := p.val x
  map_zero' := by
    have h := p.property.2 0 0
    rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  map_add' := p.property.2

theorem characters_ext {p q : ↥(characters k)}
    (e : ∀ x, evaluate x p = evaluate x q) : p = q := Subtype.ext (funext e)

def toPhase (a : H →+ ℝ) : Phases H :=
  ⟨fun x ↦ (a x : UnitAddCircle),by
    constructor
    · simp
    · intro x y
      simp only [map_add, AddCircle.coe_add]⟩

end Erdos197.Limits

end

/-! ## Tone -/

noncomputable section
namespace Erdos197.Limits

def tone (x : ℝ) := Complex.exp (Complex.I * ((2*Real.pi*x : ℝ) : ℂ))

theorem tone_add (x y : ℝ) : tone (x+y) = tone x * tone y := by
  unfold tone
  rw [mul_add, Complex.ofReal_add,mul_add,Complex.exp_add]

theorem tone_norm (x : ℝ) : ‖tone x‖ = 1 := by
  simp [tone,Complex.norm_exp]

theorem tone_int (k : ℤ) : tone k = 1 := by
  unfold tone
  push_cast
  rw [show Complex.I * (2 * (Real.pi : ℂ) * k) = k*(2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]

theorem tone_sub_int (x : ℝ) (k : ℤ) : tone (x-k) = tone x := by
  rw [sub_eq_add_neg,← Int.cast_neg,tone_add,tone_int,mul_one]

theorem tone_zmod {M : ℕ} [NeZero M] (j : ZMod M) :
    ZMod.stdAddChar j = tone ((j.val : ℝ)/M) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply,tone]
  push_cast
  congr 1
  ring

theorem tone_lower (x : ℝ) : 4 * |x - round x| ≤ ‖tone x - 1‖ := by
  rw [← tone_sub_int x (round x),tone,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  let t := x - (round x : ℝ)
  have h := Real.le_sin_mul (by positivity : 0 ≤ 2 * |t|)
    (by unfold t; linarith [abs_sub_round x])
  rw [show Real.pi/2 * (2*|t|) = Real.pi * |t| by ring] at h
  rw [show 2*Real.pi*(x - (round x : ℝ))/2 = Real.pi*t by unfold t; ring]
  change 4*|t| ≤ _
  rcases le_total 0 t with e | e
  · rw [abs_of_nonneg e] at h
    rw [abs_of_nonneg e]
    linarith [le_abs_self (Real.sin (Real.pi*t))]
  · rw [abs_of_nonpos e, mul_neg Real.pi, Real.sin_neg] at h
    rw [abs_of_nonpos e]
    linarith [neg_le_abs (Real.sin (Real.pi*t))]

end Erdos197.Limits

end

/-! ## Harmonic -/

noncomputable section
namespace Erdos197.Limits
open scoped ComplexConjugate

abbrev Fiber (H : Type) [AddCommGroup H] := Residues × Phases H

variable {H : Type} [AddCommGroup H]

def melody : AddChar UnitAddCircle ℂ :=
  Circle.coeHom.compAddChar AddCircle.toCircle_addChar

theorem melody_coe (t : ℝ) : melody t = tone t := by
  change (AddCircle.toCircle (t : UnitAddCircle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,tone]
  rw [mul_comm _ Complex.I]

theorem melody_inj : Function.Injective melody :=
  fun _ _ h ↦ AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

def harmonic (a : ℚ) (g : H) (x : Fiber H) :=
  melody (readChar x.1 a + readChar x.2 g)

theorem harmonic_continuous (a : ℚ) (g : H) : Continuous (harmonic a g) := by
  have C : Continuous (fun x : UnitAddCircle ↦ melody x) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact C.comp (((evaluate_continuous (k := (1 : ℚ)) a).comp continuous_fst).add
    ((evaluate_continuous (k := (0 : H)) g).comp continuous_snd))

theorem harmonic_sep {x y : Fiber H}
    (h : ∀ a g, harmonic a g x = harmonic a g y) : x = y := by
  apply Prod.ext
  · apply characters_ext
    intro a
    have e := melody_inj (h a 0)
    rw [map_zero,map_zero,add_zero,add_zero] at e
    exact e
  · apply characters_ext
    intro g
    have e := melody_inj (h 0 g)
    rw [map_zero,map_zero,zero_add,zero_add] at e
    exact e

theorem harmonic_add (a b : ℚ) (g h : H) (x : Fiber H) :
    harmonic (a+b) (g+h) x = harmonic a g x * harmonic b h x := by
  unfold harmonic
  rw [map_add (readChar x.1), map_add (readChar x.2),← AddChar.map_add_eq_mul]
  congr 1
  abel

theorem harmonic_neg (a : ℚ) (g : H) (x : Fiber H) :
    harmonic (-a) (-g) x = conj (harmonic a g x) := by
  unfold harmonic
  rw [map_neg,map_neg,← neg_add]
  change (AddCircle.toCircle (-(readChar x.1 a + readChar x.2 g)) : ℂ) = _
  rw [AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
  rfl

theorem harmonic_zero (x : Fiber H) : harmonic 0 0 x = 1 := by
  simp [harmonic]

theorem harmonic_translate (a : ℚ) (g : H) (x y : Fiber H) :
    harmonic a g (x+y) = harmonic a g x * harmonic a g y := by
  change melody (evaluate a (x.1+y.1) + evaluate g (x.2+y.2)) =
    melody (evaluate a x.1 + evaluate g x.2) * melody (evaluate a y.1 + evaluate g y.2)
  rw [map_add (evaluate (k := (1 : ℚ)) a), map_add (evaluate (k := (0 : H)) g),
    ← AddChar.map_add_eq_mul]
  congr 1
  abel

end Erdos197.Limits

end

/-! ## Trig -/

noncomputable section
namespace Erdos197.Limits
open scoped ComplexConjugate

variable {H : Type} [AddCommGroup H]

def wave (a : ℚ) (g : H) : C(Fiber H, ℂ) := ⟨harmonic a g,harmonic_continuous a g⟩

/-- The algebraic span, presented by induction to allow tests against
any linear average without choosing a normal form of the sum. -/
inductive Trig : C(Fiber H, ℂ) → Prop
  | atom (a : ℚ) (g : H) : Trig (wave a g)
  | plus {f h} : Trig f → Trig h → Trig (f+h)
  | scale (z : ℂ) {f} : Trig f → Trig (z • f)

theorem wave_mul (a b : ℚ) (g h : H) :
    wave a g * wave b h = wave (a+b) (g+h) :=
  ContinuousMap.ext fun x ↦ (harmonic_add a b g h x).symm

theorem Trig.left {f : C(Fiber H, ℂ)} (h : Trig f) (a : ℚ) (g : H) :
    Trig (wave a g * f) := by
  induction h with
  | atom b t => rw [wave_mul]; exact .atom _ _
  | plus _ _ i j => rw [mul_add]; exact .plus i j
  | scale z _ ih => rw [mul_smul_comm]; exact .scale z ih

theorem Trig.prod {f p : C(Fiber H, ℂ)} (h : Trig f) (k : Trig p) : Trig (f*p) := by
  induction h with
  | atom a t => exact k.left a t
  | plus _ _ i j => rw [add_mul]; exact .plus i j
  | scale z _ ih => rw [smul_mul_assoc]; exact .scale z ih

theorem Trig.conjugate {f : C(Fiber H, ℂ)} (h : Trig f) : Trig (star f) := by
  induction h with
  | atom a t =>
    rw [show star (wave a t) = wave (-a) (-t) from
      ContinuousMap.ext fun x ↦ (harmonic_neg a t x).symm]
    exact .atom _ _
  | plus _ _ i j => rw [star_add]; exact .plus i j
  | scale z _ ih => rw [star_smul]; exact .scale _ ih

theorem Trig.one : Trig (1 : C(Fiber H, ℂ)) := by
  rw [show (1 : C(Fiber H, ℂ)) = wave 0 0 from
    ContinuousMap.ext fun x ↦ (harmonic_zero x).symm]
  exact .atom _ _

def trigRing (H : Type) [AddCommGroup H] : StarSubalgebra ℂ C(Fiber H, ℂ) where
  carrier := {f | Trig f}
  zero_mem' := by
    change Trig _
    have e := Trig.scale (0 : ℂ) (Trig.one (H := H))
    have z : (0 : ℂ) • (1 : C(Fiber H, ℂ)) = 0 := by
      ext x
      change (0 : ℂ) * 1 = 0
      exact zero_mul _
    rwa [z] at e
  one_mem' := Trig.one
  add_mem' := Trig.plus
  mul_mem' := Trig.prod
  algebraMap_mem' z := by
    change Trig _
    rw [Algebra.algebraMap_eq_smul_one]
    exact .scale z Trig.one
  star_mem' := Trig.conjugate

theorem trig_dense (f : C(Fiber H, ℂ)) :
    f ∈ closure {p : C(Fiber H, ℂ) | Trig p} := by
  have sep : (trigRing H).SeparatesPoints := by
    intro x y ne
    have diff : ∃ (a : ℚ) (g : H), harmonic a g x ≠ harmonic a g y := by
      by_contra! bad
      exact ne (harmonic_sep bad)
    obtain ⟨a,g,h⟩ := diff
    exact ⟨_,⟨wave a g,Trig.atom _ _,rfl⟩,h⟩
  change f ∈ (trigRing H).topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep]
  exact StarSubalgebra.mem_top

end Erdos197.Limits

end

/-! ## Expansion -/

noncomputable section
namespace Erdos197.Limits
open Filter Topology

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}

theorem bounded_limit {v : Freq} {C : ℝ} (h : ∀ᶠ (n : ℕ) in U, |v n| ≤ C) :
    ∃ b : ℝ, Tendsto v (U : Filter ℕ) (𝓝 b) := by
  have mem : Set.Icc (-C) C ∈ U.map v := by
    change ∀ᶠ n in U, v n ∈ Set.Icc (-C) C
    exact h.mono fun _ hn ↦ abs_le.mp hn
  obtain ⟨b,_,hb⟩ := isCompact_Icc.ultrafilter_le_nhds' _ mem
  exact ⟨b,hb⟩

theorem slow_limit {v : Freq} (h : v ∈ slow U) :
    ∃ (r : ℚ) (b : ℝ), Tendsto (fun n : ℕ ↦ (n : ℝ) * (v n-r)) (U : Filter ℕ) (𝓝 b) := by
  obtain ⟨r,C,hc⟩ := h
  exact ⟨r,bounded_limit (v := fun n : ℕ ↦ (n : ℝ) * (v n-r)) hc⟩

namespace Spectrum
variable (S : Spectrum U ι f)

theorem converges (g : S.phase) : ∃ b : ℝ, Tendsto g.val (U : Filter ℕ) (𝓝 b) := by
  obtain ⟨C,hC⟩ := S.bounded g.property
  exact bounded_limit (C := C) (Eventually.of_forall hC)

def standard : S.phase →+ ℝ where
  toFun g := (S.converges g).choose
  map_zero' := tendsto_nhds_unique (S.converges 0).choose_spec tendsto_const_nhds
  map_add' g h := tendsto_nhds_unique (S.converges (g+h)).choose_spec
    ((S.converges g).choose_spec.add (S.converges h).choose_spec)

theorem tendsto_standard (g : S.phase) :
    Tendsto g.val (U : Filter ℕ) (𝓝 (S.standard g)) := (S.converges g).choose_spec

theorem expansion (i : ι) : ∃ (g : S.phase) (r : ℚ) (b : ℝ),
    Tendsto (fun n : ℕ ↦ (n : ℝ)*(f i n-g.val n-r)) (U : Filter ℕ) (𝓝 b) := by
  obtain ⟨g,hg,slow⟩ := S.represent i
  exact ⟨⟨g,hg⟩,slow_limit slow⟩

end Spectrum
end Erdos197.Limits

end

/-! ## Coordinates -/

noncomputable section
namespace Erdos197.Limits
open Filter Topology

/-- The canonical copy of the integer 1 in the profinite coordinate. -/
def generator : Residues :=
  ⟨fun q ↦ ((q : ℝ) : UnitAddCircle),by
    constructor
    · simp only [Rat.cast_one, AddCircle.coe_period]
    · intro x y
      simp only [Rat.cast_add,AddCircle.coe_add]⟩

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}

namespace Spectrum
variable (S : Spectrum U ι f)

def atScale (n : ℕ) : S.phase →+ ℝ where
  toFun g := g.val n
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev Axis := ℝ × Residues × Phases S.phase

def unitStep (n : ℕ) : S.Axis :=
  (1/(n : ℝ), generator, toPhase (S.atScale n))

def location (n : ℕ) (x : ℤ) : S.Axis := x • S.unitStep n

theorem location_add (n : ℕ) (x y : ℤ) :
    S.location n (x+y) = S.location n x + S.location n y := add_zsmul _ _ _

theorem location_reflect (n : ℕ) (x z : ℤ) :
    S.location n (2*z-x) = 2 • S.location n z - S.location n x := by
  rw [two_mul,two_smul,location,sub_zsmul,add_zsmul]
  rfl

theorem location_time (n : ℕ) (x : ℤ) :
    (S.location n x).1 = (x : ℝ)/n := by
  change x • (1/(n : ℝ)) = _
  rw [zsmul_eq_mul,mul_one_div]

theorem location_residue (n : ℕ) (x : ℤ) (a : ℚ) :
    evaluate a (S.location n x).2.1 = ((x * (a : ℝ) : ℝ) : UnitAddCircle) := by
  change evaluate a (x • generator) = _
  rw [map_zsmul,← zsmul_eq_mul,AddCircle.coe_zsmul]
  rfl

theorem location_phase (n : ℕ) (x : ℤ) (g : S.phase) :
    evaluate g (S.location n x).2.2 = ((x * g.val n : ℝ) : UnitAddCircle) := by
  change evaluate g (x • toPhase (S.atScale n)) = _
  rw [map_zsmul,← zsmul_eq_mul,AddCircle.coe_zsmul]
  rfl

theorem phase_limit :
    Tendsto (fun n ↦ toPhase (S.atScale n)) (U : Filter ℕ) (𝓝 (toPhase S.standard)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro g
  exact ((AddCircle.continuous_mk' (1 : ℝ)).tendsto _).comp (S.tendsto_standard g)

end Spectrum
end Erdos197.Limits

end

/-! ## Escape -/

section
namespace Erdos197.Limits
open Filter Finset
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}

def Diverges (U : Ultrafilter ℕ) := ∀ x : ℝ, ∀ᶠ (n : ℕ) in U, x < (n : ℝ)

theorem Spectrum.far (S : Spectrum U ι f) (hu : Diverges U)
    (g : S.phase) (a : ℚ) (nontriv : g ≠ 0 ∨ ∀ k : ℤ, (a : ℝ) ≠ k)
    (k : ℤ) (C : ℝ) :
    ∀ᶠ (n : ℕ) in U, C < |(n : ℝ) * ((g.val n + a) - k)| := by
  by_cases nz : g = 0
  · subst g
    have e := (nontriv.resolve_left (not_not.mpr rfl)) k
    have pos : 0 < |(a : ℝ) - k| := abs_pos.mpr (sub_ne_zero.mpr e)
    filter_upwards [hu (C/|(a : ℝ) - k|)] with n hn
    change C < |(n : ℝ) * ((0 + a) - k)|
    rw [zero_add,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (div_lt_iff₀ pos).mp hn
  apply Ultrafilter.frequently_iff_eventually.mp
  intro bad
  have low : g.val ∈ slow U := by
    refine ⟨(k : ℚ)-a,C,?_⟩
    filter_upwards [bad] with n hn
    rw [Rat.cast_sub,Rat.cast_intCast,show g.val n - (k-a) = g.val n + a - k by ring]
    exact le_of_not_gt hn
  have e : g.val ∈ S.phase ⊓ slow U := ⟨g.property,low⟩
  rw [S.separate.eq_bot] at e
  exact nz (Subtype.ext e)

theorem Spectrum.escape (S : Spectrum U ι f) (hu : Diverges U)
    (g : S.phase) (a : ℚ) (nontriv : g ≠ 0 ∨ ∀ k : ℤ, (a : ℝ) ≠ k)
    (C : ℝ) :
    ∀ᶠ (n : ℕ) in U, ∀ k : ℤ, C < |(n : ℝ) * ((g.val n + a) - k)| := by
  obtain ⟨B,hB⟩ := S.bounded g.property
  obtain ⟨M,hM⟩ := exists_nat_gt (C+B+|(a : ℝ)|)
  let I := Icc (-(M : ℤ)) (M : ℤ)
  have all (k : I) := S.far hu g a nontriv k.val C
  filter_upwards [eventually_all.mpr all,hu 1] with n hn big
  intro k
  by_cases mem : k ∈ I
  · exact hn ⟨k,mem⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left (abs_nonneg _) big.le)
  have low : (M : ℝ) < |(k : ℝ)| := by
    rw [lt_abs]
    have mm : (M : ℤ) < k ∨ k < -(M : ℤ) := by
      rw [show I = Icc (-(M : ℤ)) (M : ℤ) from rfl, mem_Icc] at mem
      omega
    exact_mod_cast (by omega : (M : ℤ) < k ∨ (M : ℤ) < -k)
  have tri := abs_sub_abs_le_abs_sub (k : ℝ) (g.val n+a)
  rw [abs_sub_comm (k : ℝ) (g.val n+a)] at tri
  linarith [abs_add_le (g.val n) (a : ℝ),hB n]

end Erdos197.Limits

end

/-! ## Cancel -/

section
namespace Erdos197.Limits
open Filter Finset
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}

theorem tone_sum_bound (x : ℝ) (l m : ℕ) :
    ‖∑ j ∈ range m, tone x ^ (l+j)‖ * ‖tone x - 1‖ ≤ 2 := by
  simp_rw [pow_add]
  rw [← mul_sum,norm_mul,norm_pow,tone_norm,one_pow,one_mul,← norm_mul,geom_sum_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,tone_norm,one_pow,norm_one]
  norm_num

/-- For a nontrivial phase character the normalized exponential sum
vanishes uniformly over all choices of the interval. -/
theorem Spectrum.cancel (S : Spectrum U ι f) (hu : Diverges U)
    (g : S.phase) (a : ℚ) (nontriv : g ≠ 0 ∨ ∀ k : ℤ, (a : ℝ) ≠ k)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ (n : ℕ) in U, ∀ l m : ℕ,
      ‖∑ j ∈ range m, tone (g.val n+a) ^ (l+j)‖ ≤ ε*n := by
  filter_upwards [S.escape hu g a nontriv (2/ε)] with n hn
  intro l m
  let x := g.val n+(a : ℝ)
  have h : 2/ε < |(n : ℝ) * (x-round x)| := hn (round x)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have low : |x - round x| ≤ ‖tone x-1‖ := by
    linarith [tone_lower x,abs_nonneg (x-round x)]
  have large := (div_lt_iff₀' pos).mp (h.trans_le (mul_le_mul_of_nonneg_left low nn))
  by_contra! bad
  change ε*n < ‖∑ j ∈ range m, tone x ^ (l+j)‖ at bad
  have err := mul_le_mul_of_nonneg_right bad.le (norm_nonneg (tone x-1))

  linarith [tone_sum_bound x l m]

end Erdos197.Limits

end

/-! ## Orbit -/

noncomputable section
namespace Erdos197.Limits
open Filter Finset

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}
namespace Spectrum
variable (S : Spectrum U ι f)

def orbit (n j : ℕ) : Fiber S.phase := j • (S.unitStep n).2

theorem orbit_eq (n j : ℕ) : S.orbit n j = (S.location n j).2 := by
  unfold location
  rw [natCast_zsmul]
  rfl

theorem wave_step (a : ℚ) (g : S.phase) (n : ℕ) :
    harmonic a g (S.unitStep n).2 = tone (g.val n+a) := by
  change melody (((a : ℝ) : UnitAddCircle) + (g.val n : UnitAddCircle)) = _
  rw [← AddCircle.coe_add,melody_coe,add_comm]

theorem wave_orbit (a : ℚ) (g : S.phase) (n j : ℕ) :
    harmonic a g (S.orbit n j) = tone (g.val n+a) ^ j := by
  induction j with
  | zero =>
    rw [orbit,zero_smul,pow_zero]
    change melody (0+0) = 1
    simp
  | succ j ih =>
    rw [orbit,succ_nsmul,harmonic_translate,S.wave_step,pow_succ]
    exact congrArg (· * tone (g.val n+a)) ih

theorem wave_nontrivial (hu : Diverges U) (a : ℚ) (g : S.phase)
    (nz : g ≠ 0 ∨ ∀ k : ℤ, (a : ℝ) ≠ k) :
    ∃ x : Fiber S.phase, harmonic a g x ≠ 1 := by
  obtain ⟨n,hn,p⟩ := ((S.escape hu g a nz 0).and (hu 0)).exists
  refine ⟨(S.unitStep n).2,?_⟩
  rw [S.wave_step]
  intro e
  let x := g.val n + (a : ℝ)
  have h : 0 < |(n : ℝ)*(x-round x)| := hn _
  have small := tone_lower x
  change tone x = 1 at e
  rw [e,sub_self,norm_zero] at small
  rw [abs_mul,abs_of_pos p] at h
  exact (not_lt_of_ge (by linarith : |x-round x| ≤ 0)) (pos_of_mul_pos_right h p.le)

theorem wave_small (hu : Diverges U) (a : ℚ) (g : S.phase)
    (nz : g ≠ 0 ∨ ∀ k : ℤ, (a : ℝ) ≠ k) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ (n : ℕ) in U, ∀ l m : ℕ,
      ‖∑ j ∈ range m, harmonic a g (S.orbit n (l+j))‖ ≤ ε*n := by
  simp_rw [S.wave_orbit]
  exact S.cancel hu g a nz pos

end Spectrum

theorem harmonic_trivial {H : Type} [AddCommGroup H] (a : ℚ) (g : H)
    (h : ¬ (g ≠ 0 ∨ ∀ k : ℤ, (a : ℝ) ≠ k)) (x : Fiber H) : harmonic a g x = 1 := by
  push Not at h
  obtain ⟨rfl,k,hk⟩ := h
  have e : a = k := by exact_mod_cast hk
  have z : readChar x.1 (1 : ℚ) = 0 := x.1.property.1
  rw [harmonic,e,← mul_one (k : ℚ),← zsmul_eq_mul,map_zsmul,z,smul_zero,map_zero]
  simp

end Erdos197.Limits

end

/-! ## Mean -/

section
namespace Erdos197.Limits
open Filter Finset

variable {X : Type} {U : Ultrafilter ℕ} {u : ℕ → ℕ → X}
    {f g : X → ℂ} {a b : ℂ}

/-- Uniform control for subintervals of any bounded scaled length,
including those whose starting points depend on the scale. -/
def AveragesTo (U : Ultrafilter ℕ) (u : ℕ → ℕ → X) (f : X → ℂ) (a : ℂ) :=
  ∀ (B : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in U,
    ∀ l m : ℕ, m ≤ B*n → ‖∑ j ∈ range m, (f (u n (l+j)) - a)‖ ≤ ε*n

namespace AveragesTo

theorem const (U : Ultrafilter ℕ) (u : ℕ → ℕ → X) (a : ℂ) :
    AveragesTo U u (fun _ ↦ a) a := by
  intro B ε h
  exact Eventually.of_forall fun n l m _ ↦ by
    simp only [sub_self,sum_const_zero,norm_zero]
    positivity

theorem add (h : AveragesTo U u f a) (k : AveragesTo U u g b) :
    AveragesTo U u (fun x ↦ f x + g x) (a+b) := by
  intro B ε he
  filter_upwards [h B (ε/2) (by positivity),k B (ε/2) (by positivity)] with n hn kn
  intro l m hm
  simp_rw [show ∀ x, f x + g x - (a+b) = (f x-a)+(g x-b) from fun _ ↦ by ring,
    sum_add_distrib]
  exact (norm_add_le _ _).trans (by linarith [hn l m hm,kn l m hm])

theorem scale (h : AveragesTo U u f a) (z : ℂ) :
    AveragesTo U u (fun x ↦ z*f x) (z*a) := by
  intro B ε he
  let δ := ε/(‖z‖+1)
  have ep : 0 < δ := by unfold δ; positivity
  have e : (‖z‖+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [h B δ ep] with n hn
  intro l m hm
  simp_rw [← mul_sub,← mul_sum,norm_mul]
  apply (mul_le_mul_of_nonneg_left (hn l m hm) (norm_nonneg z)).trans
  linarith [congrArg (fun t : ℝ ↦ t*n) e,
    mul_nonneg ep.le (Nat.cast_nonneg (α := ℝ) n)]

theorem approx (near : ∀ δ : ℝ, 0 < δ → ∃ (g : X → ℂ) (b : ℂ),
    AveragesTo U u g b ∧ (∀ x, ‖f x - g x‖ ≤ δ) ∧ ‖a-b‖ ≤ δ) :
    AveragesTo U u f a := by
  intro B ε he
  let δ := ε/(4*((B : ℝ)+1))
  have ep : 0 < δ := by unfold δ; positivity
  have e : 4*((B : ℝ)+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨g,b,avg,hg,hb⟩ := near δ ep
  filter_upwards [avg B (ε/2) (by positivity)] with n hn
  intro l m hm
  let d (x : X) := f x - g x - (a-b)
  have bound : ‖∑ j ∈ range m, d (u n (l+j))‖ ≤ (B : ℝ)*n*(2*δ) := by
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _j ∈ range m, 2*δ)
    · apply sum_le_sum
      intro i _
      exact (norm_sub_le _ _).trans (by linarith [hg (u n (l+i))])
    · rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  have split (x : X) : f x - a = g x - b + d x := by unfold d; ring
  simp_rw [split,sum_add_distrib]
  apply (norm_add_le _ _).trans
  linarith [hn l m hm,congrArg (fun t : ℝ ↦ t*n) e,
    mul_nonneg ep.le (Nat.cast_nonneg (α := ℝ) n)]

end AveragesTo
end Erdos197.Limits

end

/-! ## Haar Law -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory TopologicalSpace

instance characterTopology {H : Type} [AddCommGroup H] (k : H) :
    IsTopologicalAddGroup ↥(characters k) :=
  inferInstanceAs (IsTopologicalAddGroup ↥(characters k).toAddSubgroup)

variable (K : Type) [AddCommGroup K] [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K]

/-- Normalize on the whole compact group. -/
def haarLaw : Measure K := Measure.addHaarMeasure (⊤ : PositiveCompacts K)

instance haarLaw_prob : IsProbabilityMeasure (haarLaw K) where
  measure_univ := Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts K))

instance haarLaw_inv : (haarLaw K).IsAddLeftInvariant := by
  unfold haarLaw
  infer_instance

end Erdos197.Limits

end

/-! ## Equidist -/

noncomputable section
namespace Erdos197.Limits
open Filter MeasureTheory

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}

namespace Spectrum
variable (S : Spectrum U ι f) [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem uniform_harmonic (hu : Diverges U) (a : ℚ) (g : S.phase) :
    AveragesTo U S.orbit (harmonic a g) (∫ x, harmonic a g x ∂μ) := by
  by_cases h : g ≠ 0 ∨ ∀ k : ℤ, (a : ℝ) ≠ k
  · obtain ⟨x,hx⟩ := S.wave_nontrivial hu a g h
    have z := integral_add_left_eq_self (μ := μ) (harmonic a g) x
    simp_rw [harmonic_translate,integral_const_mul] at z
    have van : (∫ y, harmonic a g y ∂μ) = 0 := by
      apply (mul_eq_zero.mp (show (harmonic a g x-1)*(∫ y, harmonic a g y ∂μ) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hx)
      rw [sub_mul,z,one_mul,sub_self]
    rw [van]
    intro B ε he
    filter_upwards [S.wave_small hu a g h he] with n hn
    intro l m _
    simp only [sub_zero]
    exact hn l m
  · rw [show harmonic a g = fun _ ↦ (1 : ℂ) from funext (harmonic_trivial a g h)]
    rw [integral_const,probReal_univ,one_smul]
    exact AveragesTo.const U S.orbit 1

theorem equidistributed (hu : Diverges U) (F : C(Fiber S.phase, ℂ)) :
    AveragesTo U S.orbit F (∫ x, F x ∂μ) := by
  have integ (P : C(Fiber S.phase, ℂ)) : Integrable P μ :=
    P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have poly (P : C(Fiber S.phase, ℂ)) (h : Trig P) :
      AveragesTo U S.orbit P (∫ x, P x ∂μ) := by
    induction h with
    | atom a g => exact S.uniform_harmonic μ hu a g
    | @plus P Q _ _ h k =>
      simp only [ContinuousMap.add_apply,integral_add (integ P) (integ Q)]
      exact h.add k
    | @scale z P _ h =>
      simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
      exact h.scale z
  apply AveragesTo.approx
  intro δ pos
  obtain ⟨P,hP,close⟩ := Metric.mem_closure_iff.mp (trig_dense F) δ pos
  have dist (x : Fiber S.phase) : ‖F x - P x‖ ≤ δ :=
    (F-P).norm_coe_le_norm x |>.trans (by rw [dist_eq_norm] at close; exact close.le)
  refine ⟨P,_,poly P hP,dist,?_⟩
  rw [← integral_sub (integ F) (integ P)]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall dist)).trans
    (by rw [probReal_univ,mul_one])

end Spectrum
end Erdos197.Limits

end

/-! ## Block Sum -/

noncomputable section
namespace Erdos197.Limits
open Filter Finset Topology

variable {U : Ultrafilter ℕ} {X : Type} {a b : ℝ} {u : ℕ → ℕ → X} {f : X → ℂ} {z : ℂ}

def cut (n : ℕ) (b : ℝ) := ⌊b*(n : ℝ)⌋₊

theorem cut_le (b : ℝ) : ∃ B : ℕ, ∀ n : ℕ, cut n b ≤ B*n := by
  obtain ⟨B,h⟩ := exists_nat_gt b
  refine ⟨B,fun n ↦ ?_⟩
  have e := Nat.floor_mono (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg n))
  rwa [← Nat.cast_mul,Nat.floor_natCast] at e

theorem cut_limit (hu : Diverges U) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ ↦ (cut n b : ℝ)/n) (U : Filter ℕ) (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hu (1/ε),hu 0] with n hn pos
  have bd : (cut n b : ℝ) ≤ b*n := Nat.floor_le (by positivity)
  have bl : b*n < (cut n b : ℝ)+1 := Nat.lt_floor_add_one _
  have en := (div_lt_iff₀ he).mp hn
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ pos]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ pos]
    linarith

theorem scaled_zero {g : ℕ → ℂ} (hu : Diverges U)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in U, ‖g n‖ ≤ ε*n) :
    Tendsto (fun n : ℕ ↦ g n/(n : ℂ)) (U : Filter ℕ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hu 0, h (ε/2) (by positivity)] with n pos hn
  rw [dist_zero_right,norm_div,Complex.norm_natCast,div_lt_iff₀ pos]
  exact hn.trans_lt (mul_lt_mul_of_pos_right (by linarith) pos)

def blockSum (u : ℕ → ℕ → X) (f : X → ℂ) (n : ℕ) (a b : ℝ) :=
  (∑ j ∈ Ico (cut n a) (cut n b), f (u n j)) / (n : ℂ)

theorem AveragesTo.prefix (h : AveragesTo U u f z) (hu : Diverges U) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ range (cut n b), f (u n j))/(n : ℂ))
      (U : Filter ℕ) (𝓝 ((b : ℂ)*z)) := by
  obtain ⟨B,hB⟩ := cut_le b
  have zero := scaled_zero (g := fun n ↦ ∑ j ∈ range (cut n b), (f (u n j)-z)) hu (by
    intro ε he
    filter_upwards [h B ε he] with n hn
    simpa only [zero_add] using hn 0 _ (hB n))
  have mult := ((Complex.continuous_ofReal.tendsto b).comp (cut_limit hu hb)).mul_const z
  have e := zero.add mult
  rw [zero_add] at e
  apply e.congr
  intro n
  simp only [Function.comp_apply,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem AveragesTo.block (h : AveragesTo U u f z) (hu : Diverges U)
    (ha : 0 ≤ a) (le : a ≤ b) :
    Tendsto (fun n ↦ blockSum u f n a b) (U : Filter ℕ) (𝓝 (((b : ℂ)-a)*z)) := by
  rw [sub_mul]
  apply ((h.prefix hu (ha.trans le)).sub (h.prefix hu ha)).congr
  intro n
  have less : cut n a ≤ cut n b :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg n))
  simp only [blockSum,sum_Ico_eq_sub _ less,sub_div]

end Erdos197.Limits

end

/-! ## Scan -/

noncomputable section
namespace Erdos197.Limits
open Filter Finset
variable {X : Type} {u : ℕ → ℕ → X} {F : ℝ → X → ℂ}
  {n : ℕ} {a b c δ ε : ℝ}

def scan (u : ℕ → ℕ → X) (F : ℝ → X → ℂ) (n : ℕ) (a b : ℝ) :=
  (∑ j ∈ Ico (cut n a) (cut n b), F (j/(n : ℝ)) (u n j))/(n : ℂ)

theorem cut_mono (n : ℕ) (ab : a ≤ b) : cut n a ≤ cut n b :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right ab (Nat.cast_nonneg _))

theorem scan_join (u : ℕ → ℕ → X) (F : ℝ → X → ℂ) (n : ℕ)
    (ab : a ≤ b) (bc : b ≤ c) :
    scan u F n a b + scan u F n b c = scan u F n a c := by
  unfold scan
  rw [← add_div,sum_Ico_consecutive _ (cut_mono n ab) (cut_mono n bc)]

theorem cut_size (n : ℕ) (ha : 0 ≤ a) (ab : a ≤ b) :
    ((Ico (cut n a) (cut n b)).card : ℝ) ≤ (b-a)*n + 1 := by
  have hb := ha.trans ab
  rw [Nat.card_Ico,Nat.cast_sub (cut_mono n ab)]
  have top : (cut n b : ℝ) ≤ b*n := Nat.floor_le (by positivity)
  have bot : a*n < (cut n a : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

theorem in_slice (ha : 0 ≤ a) (ab : a ≤ b) (pos : 0 < (n : ℝ))
    (len : b-a ≤ δ) (far : 1 < δ*n) {j : ℕ} (hj : j ∈ Ico (cut n a) (cut n b)) :
    (j : ℝ)/n ≤ b ∧ b - j/(n : ℝ) < 2*δ := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  have hb := ha.trans ab
  have top : (cut n b : ℝ) ≤ b*n := Nat.floor_le (by positivity)
  have bot : a*n < (cut n a : ℝ) + 1 := Nat.lt_floor_add_one _
  have x : (cut n a : ℝ) ≤ j := by exact_mod_cast lo
  have y : (j : ℝ) < cut n b := by exact_mod_cast hi
  refine ⟨(div_le_iff₀ pos).mpr (y.le.trans top),?_⟩
  rw [sub_lt_comm,lt_div_iff₀ pos]
  linarith [mul_le_mul_of_nonneg_right len pos.le]

theorem scan_freeze (ha : 0 ≤ a) (ab : a ≤ b) (ep : 0 ≤ ε) (pos : 0 < (n : ℝ))
    (len : b-a ≤ δ) (far : 1 < δ*n)
    (osc : ∀ t : ℝ, 0 ≤ t → t ≤ b → b-t < 2*δ → ∀ x, ‖F t x - F b x‖ ≤ ε) :
    ‖scan u F n a b - blockSum u (F b) n a b‖ ≤ ε*(b-a) + ε/n := by
  let S := Ico (cut n a) (cut n b)
  rw [scan,blockSum,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ pos).mpr
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i ∈ S, ε)
  · apply sum_le_sum
    intro j hj
    obtain ⟨le,d⟩ := in_slice ha ab pos len far hj
    exact osc _ (by positivity) le d _
  · rw [sum_const,nsmul_eq_mul,add_mul,div_mul_cancel₀ _ pos.ne']
    have h : (S.card : ℝ) ≤ (b-a)*n + 1 := cut_size n ha ab
    linarith [mul_le_mul_of_nonneg_right h ep]

end Erdos197.Limits

end

/-! ## Accuracy -/

noncomputable section
namespace Erdos197.Limits
open Filter MeasureTheory

variable {U : Ultrafilter ℕ} {X : Type} {u : ℕ → ℕ → X} {F : ℝ → X → ℂ}
    {A : ℝ → ℂ} {a b c δ ε : ℝ}

def Accurate (U : Ultrafilter ℕ) (u : ℕ → ℕ → X) (F : ℝ → X → ℂ) (A : ℝ → ℂ)
    (a b ε : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ (n : ℕ) in U,
    ‖scan u F n a b - ∫ t in a..b, A t‖ ≤ 2*ε*(b-a) + η

theorem Accurate.join (h : Accurate U u F A a b ε) (k : Accurate U u F A b c ε)
    (cont : Continuous A) (ab : a ≤ b) (bc : b ≤ c) : Accurate U u F A a c ε := by
  intro η pos
  filter_upwards [h (η/2) (by positivity), k (η/2) (by positivity)] with n hn kn
  rw [← scan_join u F n ab bc,← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable a b) (cont.intervalIntegrable b c),add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)

theorem integral_freeze (cont : Continuous A) (ab : a ≤ b)
    (osc : ∀ t, a ≤ t → t ≤ b → ‖A t - A b‖ ≤ ε) :
    ‖((b : ℂ)-a)*A b - ∫ t in a..b, A t‖ ≤ ε*(b-a) := by
  have e : ‖∫ t in a..b, A t - A b‖ ≤ ε*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le ab] at ht
    exact osc t ht.1.le ht.2
  rw [intervalIntegral.integral_sub (cont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,Complex.real_smul,Complex.ofReal_sub,
    abs_of_nonneg (sub_nonneg.mpr ab),norm_sub_rev] at e
  exact e

theorem short_accuracy (hu : Diverges U) (ha : 0 ≤ a) (ab : a ≤ b)
    (dp : 0 < δ) (ep : 0 ≤ ε) (len : b-a ≤ δ)
    (osc : ∀ t : ℝ, 0 ≤ t → t ≤ b → b-t < 2*δ → ∀ x, ‖F t x - F b x‖ ≤ ε)
    (avg : AveragesTo U u (F b) (A b)) (cont : Continuous A)
    (vary : ∀ t, a ≤ t → t ≤ b → ‖A t-A b‖ ≤ ε) : Accurate U u F A a b ε := by
  intro η pos
  have converge := Metric.tendsto_nhds.mp (avg.block hu ha ab) (η/2) (by positivity)
  filter_upwards [hu 0,hu (1/δ),hu (ε/(η/2)),converge] with n pn big err hit
  rw [dist_eq_norm] at hit
  have little : ε/n < η/2 := (div_lt_iff₀ pn).mpr
    (by linarith [(div_lt_iff₀ (by positivity : 0 < η/2)).mp err])
  have e1 := scan_freeze (u := u) ha ab ep pn len ((div_lt_iff₀' dp).mp big) osc
  have e2 := integral_freeze cont ab vary
  let M := blockSum u (F b) n a b
  let R := ((b : ℂ)-a) * A b
  apply (norm_sub_le_norm_sub_add_norm_sub _ M _).trans
  apply (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ R _)).trans
  unfold M R
  linarith

end Erdos197.Limits

end

/-! ## Time Average -/

section
namespace Erdos197.Limits
open Filter MeasureTheory Topology

variable {U : Ultrafilter ℕ} {X : Type} {u : ℕ → ℕ → X} {F : ℝ → X → ℂ}
    {A : ℝ → ℂ} {a b B δ ε : ℝ}

theorem long_accuracy (hu : Diverges U) (dp : 0 < δ) (ep : 0 ≤ ε)
    (avg : ∀ t, AveragesTo U u (F t) (A t)) (cont : Continuous A)
    (osc : ∀ t s : ℝ, 0 ≤ t → t ≤ s → s ≤ B → s-t < 2*δ →
      (∀ x, ‖F t x - F s x‖ ≤ ε) ∧ ‖A t-A s‖ ≤ ε)
    (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ B) : Accurate U u F A a b ε := by
  have small (l r : ℝ) (hl : 0 ≤ l) (lr : l ≤ r) (hr : r ≤ B) (len : r-l ≤ δ) :
      Accurate U u F A l r ε :=
    short_accuracy hu hl lr dp ep len (fun t ht ht' near ↦ (osc t r ht ht' hr near).1)
      (avg r) cont (fun t lt tr ↦ (osc t r (hl.trans lt) tr hr (by linarith)).2)
  obtain ⟨k,hk⟩ := exists_nat_gt ((b-a)/δ)
  have lim := ((div_lt_iff₀ dp).mp hk).le
  clear hk
  induction k generalizing b with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at lim
    exact small a b ha ab hb (by linarith)
  | succ k ih =>
    rw [Nat.cast_succ] at lim
    let r := max a (b-δ)
    have ar : a ≤ r := le_max_left _ _
    have rb : r ≤ b := max_le ab (by linarith)
    have bd : r-a ≤ (k : ℝ)*δ := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [mul_nonneg (Nat.cast_nonneg k) dp.le]) (by linarith)
    have first := ih ar (rb.trans hb) bd
    have last := small r b (ha.trans ar) rb hb
      (by linarith [show b-δ ≤ r from le_max_right _ _])
    exact first.join last cont ar rb

theorem time_average (hu : Diverges U)
    (avg : ∀ t, AveragesTo U u (F t) (A t)) (cont : Continuous A)
    (ha : 0 ≤ a) (ab : a ≤ b)
    (osc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t s : ℝ, 0 ≤ t → t ≤ s → s ≤ b → s-t < 2*δ →
        (∀ x, ‖F t x - F s x‖ ≤ ε) ∧ ‖A t-A s‖ ≤ ε) :
    Tendsto (fun n ↦ scan u F n a b) (U : Filter ℕ) (𝓝 (∫ t in a..b, A t)) := by
  apply Metric.tendsto_nhds.mpr
  intro η pos
  have bp : 0 ≤ b := ha.trans ab
  let ε := η/(2*(b+1)+1)
  have ep : 0 < ε := by unfold ε; positivity
  have ex : (2*(b+1)+1)*ε = η := mul_div_cancel₀ _ (by positivity)
  obtain ⟨δ,dp,near⟩ := osc ε ep
  filter_upwards [long_accuracy hu dp ep.le avg cont near ha ab le_rfl ε ep] with n hn
  rw [dist_eq_norm]
  linarith [mul_nonneg ha ep.le]

end Erdos197.Limits

end

/-! ## Spacetime -/

noncomputable section
namespace Erdos197.Limits
open Filter MeasureTheory Topology

section Means
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem integral_diff_le (P Q : C(X, ℂ)) :
    ‖(∫ x, P x ∂μ) - ∫ x, Q x ∂μ‖ ≤ ‖P-Q‖ := by
  have integ (G : C(X, ℂ)) : Integrable G μ :=
    G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (integ P) (integ Q)]
  have h : ∀ᵐ x ∂μ, ‖P x - Q x‖ ≤ ‖P-Q‖ := Eventually.of_forall (P-Q).norm_coe_le_norm
  exact (norm_integral_le_of_norm_le_const h).trans (by rw [probReal_univ,mul_one])

theorem mean_continuous :
    Continuous (fun P : C(X, ℂ) ↦ ∫ x, P x ∂μ) := by
  apply Metric.continuous_iff.mpr
  intro P ε ep
  refine ⟨ε,ep,?_⟩
  intro Q h
  rw [dist_eq_norm] at h ⊢
  exact (integral_diff_le μ Q P).trans_lt h

end Means

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}
variable (S : Spectrum U ι f) [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Joint equidistribution on any fixed positive time window. No
regularity of the colours or scores is assumed in this base law. -/
theorem spacetime (hu : Diverges U) (F : C(S.Axis, ℂ)) {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
    Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.Ico (cut n a) (cut n b), F (S.location n j))/(n : ℂ))
      (U : Filter ℕ) (𝓝 (∫ t in a..b, ∫ x, F (t,x) ∂μ)) := by
  let G : C(ℝ, C(Fiber S.phase, ℂ)) := F.curry
  let A (t : ℝ) := ∫ x, G t x ∂μ
  have cont : Continuous A := (mean_continuous μ).comp G.continuous
  have osc (ε : ℝ) (pos : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ t s : ℝ, 0 ≤ t → t ≤ s → s ≤ b → s-t < 2*δ →
        (∀ x, ‖G t x - G s x‖ ≤ ε) ∧ ‖A t-A s‖ ≤ ε := by
    have uni : UniformContinuousOn G (Set.Icc 0 b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous G.continuous.continuousOn
    obtain ⟨δ,dp,near⟩ := Metric.uniformContinuousOn_iff.mp uni ε pos
    refine ⟨δ/2,by positivity,?_⟩
    intro t s ht ts sb d
    have small : dist t s < δ := by
      rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ts)]
      linarith
    have e := near t ⟨ht,ts.trans sb⟩ s ⟨ht.trans ts,sb⟩ small
    rw [dist_eq_norm] at e
    exact ⟨fun x ↦ ((G t-G s).norm_coe_le_norm x).trans e.le,
      (integral_diff_le μ (G t) (G s)).trans e.le⟩
  have avg (t : ℝ) := S.equidistributed μ hu (G t)
  have result := time_average (F := fun t x ↦ G t x) (A := A) hu avg cont ha ab osc
  apply result.congr
  intro n
  unfold scan
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change F ((j : ℝ)/n,S.orbit n j) = _
  rw [S.orbit_eq]
  apply congrArg F
  exact Prod.ext (by rw [S.location_time,Int.cast_natCast]) rfl

end Spectrum
end Erdos197.Limits

end

/-! ## Empirical -/

noncomputable section
namespace Erdos197.Limits
open Filter Topology CompactlySupported Finset

/-- Truncate at n² at every scale. Every fixed compact time window
is included eventually, independently of the chosen test function. -/
structure Sampled (X : Type) [TopologicalSpace X] where
  time : X → ℝ
  continuous : Continuous time
  sample : ℕ → ℕ → X
  clock : ∀ n j, time (sample n j) = (j : ℝ)/n

namespace Sampled
variable {X : Type} [TopologicalSpace X] (S : Sampled X)

def sumAt (n : ℕ) (F : C_c(X, ℝ)) :=
  (∑ j ∈ range (n*n), F (S.sample n j)) / n

theorem support_bound (F : C_c(X, ℝ)) :
    ∃ k : ℕ, ∀ x : X, (k : ℝ) ≤ S.time x → F x = 0 := by
  have h : IsCompact (tsupport F) := F.hasCompactSupport
  obtain ⟨C,le⟩ := (h.image S.continuous).bddAbove
  obtain ⟨k,hk⟩ := exists_nat_gt C
  refine ⟨k,fun x hx ↦ ?_⟩
  by_contra ne
  have m : x ∈ tsupport F := subset_tsupport F ne
  exact (not_le_of_gt (hk.trans_le hx)) (le ⟨x,m,rfl⟩)

theorem reduce (F : C_c(X, ℝ)) {k n : ℕ}
    (cap : ∀ x, (k : ℝ) ≤ S.time x → F x = 0)
    (pos : 0 < (n : ℝ)) (le : k ≤ n) :
    S.sumAt n F = (∑ j ∈ range (k*n), F (S.sample n j)) / n := by
  unfold sumAt
  congr 1
  symm
  apply sum_subset (range_mono (Nat.mul_le_mul_right n le))
  intro j _ hj
  apply cap
  rw [S.clock,le_div_iff₀ pos]
  exact_mod_cast (le_of_not_gt (mt mem_range.mpr hj))

theorem has_limit {U : Ultrafilter ℕ} (hu : Diverges U) (F : C_c(X, ℝ)) :
    ∃ b : ℝ, Tendsto (fun n ↦ S.sumAt n F) (U : Filter ℕ) (𝓝 b) := by
  obtain ⟨k,cap⟩ := S.support_bound F
  let f := F.toBoundedContinuousFunction
  apply bounded_limit (C := (k : ℝ)*‖f‖)
  filter_upwards [hu 0,hu k] with n pos big
  have kn : k ≤ n := by exact_mod_cast big.le
  rw [S.reduce F cap pos kn,abs_div,abs_of_pos pos,div_le_iff₀ pos,← Real.norm_eq_abs]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _j ∈ range (k*n), ‖f‖)
  · apply sum_le_sum
    exact fun j _ ↦ f.norm_coe_le_norm _
  · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
    exact le_of_eq (by ring)

end Sampled
end Erdos197.Limits

end

/-! ## Base Limit -/

noncomputable section
namespace Erdos197.Limits
open Filter Topology MeasureTheory CompactlySupported Finset

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}

namespace Spectrum
variable (S : Spectrum U ι f)

def base : Sampled S.Axis where
  time := Prod.fst
  continuous := continuous_fst
  sample n j := S.location n j
  clock n j := by rw [S.location_time,Int.cast_natCast]

variable [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem base_window (hu : Diverges U) (F : C_c(S.Axis, ℝ)) (k : ℕ)
    (cap : ∀ x, (k : ℝ) ≤ S.base.time x → F x = 0) :
    Tendsto (fun n ↦ S.base.sumAt n F) (U : Filter ℕ)
      (𝓝 (∫ t in (0 : ℝ)..k, ∫ x, F (t,x) ∂μ)) := by
  let G : C(S.Axis, ℂ) := ⟨fun x ↦ (F x : ℂ),Complex.continuous_ofReal.comp F.continuous⟩
  have cv := S.spacetime μ hu G (le_refl (0 : ℝ)) (Nat.cast_nonneg k)
  simp only [G, ContinuousMap.coe_mk, integral_complex_ofReal,intervalIntegral.integral_ofReal,
    ← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div] at cv
  have re := (Complex.continuous_re.tendsto _).comp cv
  simp only [Complex.ofReal_re,Function.comp_def] at re
  apply re.congr'
  filter_upwards [hu 0,hu k] with n pos big
  have le : k ≤ n := by exact_mod_cast big.le
  rw [S.base.reduce F cap pos le,cut,cut,zero_mul,Nat.floor_zero,← Nat.cast_mul,
    Nat.floor_natCast,Nat.Ico_zero_eq_range]
  rfl

/-- On the half-axis the unmarked limiting law is Lebesgue measure
times the probability law on the compact group. -/
theorem base_limit (hu : Diverges U) (F : C_c(S.Axis, ℝ)) :
    Tendsto (fun n ↦ S.base.sumAt n F) (U : Filter ℕ)
      (𝓝 (∫ z, F z ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod μ)) := by
  let _ : Countable S.phase := S.small
  obtain ⟨k,cap⟩ := S.base.support_bound F
  have cv := S.base_window μ hu F k cap
  have eq : (∫ z, F z ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod μ) =
      ∫ t in (0 : ℝ)..k, ∫ x, F (t,x) ∂μ := by
    have intg : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) :=
      F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
    rw [integral_prod _ intg,intervalIntegral.integral_of_le (Nat.cast_nonneg k)]
    have restrict : (volume.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Iic (k : ℝ)) =
        volume.restrict (Set.Ioc (0 : ℝ) k) := by
      rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm]
      rfl
    rw [← restrict]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have z : ∀ x, F (t,x) = 0 := fun x ↦ cap _ (le_of_not_ge (show ¬ t ≤ (k : ℝ) from ht))
    simp only [z,integral_zero]
  rw [eq]
  exact cv

end Spectrum
end Erdos197.Limits

end

/-! ## Law -/

noncomputable section
namespace Erdos197.Limits.Sampled
open Filter Topology CompactlySupported MeasureTheory Finset

variable {X : Type} [TopologicalSpace X] {U : Ultrafilter ℕ} (S : Sampled X)
    (hu : Diverges U)

/-- The test integral along one fixed ultrafilter works for all
compactly supported continuous tests simultaneously. -/
def functional : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun F := (S.has_limit hu F).choose
  map_add' F G := by
    apply tendsto_nhds_unique (S.has_limit hu (F+G)).choose_spec
    apply ((S.has_limit hu F).choose_spec.add (S.has_limit hu G).choose_spec).congr
    intro n
    unfold sumAt
    rw [← add_div,← sum_add_distrib]
    rfl
  map_smul' r F := by
    apply tendsto_nhds_unique (S.has_limit hu (r • F)).choose_spec
    change Tendsto _ _ (𝓝 (r * (S.has_limit hu F).choose))
    apply ((S.has_limit hu F).choose_spec.const_mul r).congr
    intro n
    unfold sumAt
    rw [← mul_div_assoc,mul_sum]
    rfl
  monotone' := by
    intro F G le
    apply le_of_tendsto_of_tendsto (S.has_limit hu F).choose_spec (S.has_limit hu G).choose_spec
    apply Eventually.of_forall
    intro n
    unfold sumAt
    exact div_le_div_of_nonneg_right (sum_le_sum (fun j _ ↦ le (S.sample n j))) (Nat.cast_nonneg _)

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

def law : Measure X := RealRMK.rieszMeasure (S.functional hu)

instance regular : (S.law hu).Regular := by
  unfold law
  infer_instance

theorem law_limit (F : C_c(X, ℝ)) :
    Tendsto (fun n ↦ S.sumAt n F) (U : Filter ℕ) (𝓝 (∫ x, F x ∂S.law hu)) := by
  rw [law, RealRMK.integral_rieszMeasure]
  exact (S.has_limit hu F).choose_spec

end Erdos197.Limits.Sampled

end

/-! ## Marginal -/

noncomputable section
namespace Erdos197.Limits.Sampled
open Filter MeasureTheory Topology CompactlySupported

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def mark (S : Sampled X) (labels : ℕ → ℕ → Y) : Sampled (X × Y) where
  time z := S.time z.1
  continuous := S.continuous.comp continuous_fst
  sample n j := (S.sample n j,labels n j)
  clock := S.clock

variable [T2Space X] [T2Space Y] [CompactSpace Y]

def pull (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (F : C_c(X, ℝ)) : C_c(X × Y, ℝ) where
  toFun z := F z.1
  continuous_toFun := F.continuous.comp continuous_fst
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport F) from F.hasCompactSupport).prod
        (isCompact_univ : IsCompact (Set.univ : Set Y)))
    intro z h
    exact ⟨subset_tsupport F h,Set.mem_univ _⟩

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [LocallyCompactSpace X]

theorem marginal {U : Ultrafilter ℕ} (S : Sampled X) (labels : ℕ → ℕ → Y) (hu : Diverges U) :
    ((S.mark labels).law hu).map Prod.fst = S.law hu := by
  let ν := (S.mark labels).law hu
  have compact (K : Set X) (h : IsCompact K) : IsCompact (Prod.fst ⁻¹' K : Set (X × Y)) := by
    have eq : (Prod.fst ⁻¹' K : Set (X × Y)) = K ×ˢ (Set.univ : Set Y) := by
      ext z
      simp
    rw [eq]
    exact h.prod isCompact_univ
  let _ : IsFiniteMeasureOnCompacts (ν.map Prod.fst) := ⟨by
    intro K h
    rw [Measure.map_apply measurable_fst h.measurableSet]
    exact (compact K h).measure_lt_top⟩
  change ν.map Prod.fst = _
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  rw [integral_map (μ := ν) (f := fun x ↦ F x) measurable_fst.aemeasurable
    F.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique ((S.mark labels).law_limit hu (pull Y F)) (S.law_limit hu F)

end Erdos197.Limits.Sampled

end

/-! ## Atomless -/

section
namespace Erdos197.Limits
open Finset

variable {N : ℕ} {w : Avoiding} {c : Bool} {l r : ℝ}

/-- A short interval of scores carries at most its length plus one atom. -/
theorem score_weight (hN : 0 < N) (le : l ≤ r) (S : Finset ℕ)
    (h : ∀ j ∈ S, w.color j = c ∧ l ≤ score w N j ∧ score w N j ≤ r) :
    ∑ j ∈ S, mass N j ≤ r-l + 1/(N : ℝ) := by
  rcases S.eq_empty_or_nonempty with e | sn
  · rw [e,sum_empty]
    exact add_nonneg (sub_nonneg.mpr le) (by positivity)
  obtain ⟨x,hx,xl⟩ := S.exists_min_image w.pos sn
  obtain ⟨y,hy,yr⟩ := S.exists_max_image w.pos sn
  have col : w.color x = w.color y := (h x hx).1.trans (h y hy).1.symm
  have small := weight_between w hN col (S.erase y) (xl y hy) (by
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have cj := (h j hj).1
    refine ⟨cj.trans (h x hx).1.symm,xl j hj,lt_of_le_of_ne (yr j hj) ?_⟩
    intro e
    exact ne (w.inj (cj.trans (h y hy).1.symm) e))
  rw [← add_sum_erase _ _ hy]
  linarith [mass_upper hN y,(h x hx).2.1,(h y hy).2.2]

/-- The normalized counting measure on a fixed window also has no
limiting score atom. The bound is uniform in the centre of the interval. -/
theorem score_count (hN : 0 < N) (le : l ≤ r) (B : ℕ) (S : Finset ℕ)
    (h : ∀ j ∈ S, j < B*N ∧ w.color j = c ∧ l ≤ score w N j ∧ score w N j ≤ r) :
    (S.card : ℝ) / N ≤ ((B : ℝ)+1)^2 * (r-l + 1/(N : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have k := score_weight (w := w) (c := c) hN le S (fun j hj ↦ (h j hj).2)
  have e : ∑ _j ∈ S, 1/(((B : ℝ)+1)^2*N) ≤ r-l + 1/(N : ℝ) :=
    (sum_le_sum fun j hj ↦ mass_lower hN (h j hj).1).trans k
  rw [sum_const,nsmul_eq_mul] at e
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ ((B : ℝ)+1)^2))
  exact le_of_eq (by field_simp)

end Erdos197.Limits

end

/-! ## Joint -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory CompactlySupported Filter Topology

instance characterCountable {H : Type} [AddCommGroup H] [Countable H] (k : H) :
    SecondCountableTopology ↥(characters k) :=
  inferInstanceAs (SecondCountableTopology ↥(characters k : Set (H → UnitAddCircle)))

abbrev Label := Bool × Set.Icc (0 : ℝ) 1

def label (w : Avoiding) (n j : ℕ) : Label :=
  (w.color j,if h : 0 < n then ⟨score w n j,score_bounds w h j⟩ else ⟨0,le_rfl,zero_le_one⟩)

theorem label_pos (w : Avoiding) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (label w n j).2.val = score w n j := by
  simp [label,hn]

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}

namespace Spectrum
variable (S : Spectrum U ι f)
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]

def joint (w : Avoiding) (hu : Diverges U) : Measure (S.Axis × Label) := by
  let _ : Countable S.phase := S.small
  exact (S.base.mark (label w)).law hu

theorem joint_limit (w : Avoiding) (hu : Diverges U) (F : C_c(S.Axis × Label, ℝ)) :
    Tendsto (fun n ↦ (S.base.mark (label w)).sumAt n F) (U : Filter ℕ)
      (𝓝 (∫ x, F x ∂S.joint w hu)) := by
  let _ : Countable S.phase := S.small
  exact (S.base.mark (label w)).law_limit hu F

theorem joint_regular (w : Avoiding) (hu : Diverges U) : (S.joint w hu).Regular := by
  let _ : Countable S.phase := S.small
  unfold joint
  infer_instance

/-- The marginal in time and the two compact coordinates. -/
theorem joint_base (w : Avoiding) (hu : Diverges U) (μ : Measure (Fiber S.phase))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    (S.joint w hu).map Prod.fst = (volume.restrict (Set.Ioi (0 : ℝ))).prod μ := by
  let _ : Countable S.phase := S.small
  refine (S.base.marginal (label w) hu).trans ?_
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  exact tendsto_nhds_unique (S.base.law_limit hu F) (S.base_limit μ hu F)

end Spectrum
end Erdos197.Limits

end

/-! ## Disintegrate -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem fst_weight (ρ : Measure (X × Y)) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (ρ.withDensity (fun z ↦ f z.1)).fst = ρ.fst.withDensity f := by
  ext s hs
  rw [Measure.fst,Measure.fst,Measure.map_apply measurable_fst hs,
    withDensity_apply _ (measurable_fst hs),withDensity_apply _ hs,
    setLIntegral_map hs hf measurable_fst]

theorem comp_weight (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f) ⊗ₘ κ = (μ ⊗ₘ κ).withDensity (fun z ↦ f z.1) := by
  ext s hs
  rw [Measure.compProd_apply hs,lintegral_withDensity_eq_lintegral_mul _ hf
    (Kernel.measurable_kernel_prodMk_left hs),withDensity_apply _ hs,
    ← lintegral_indicator hs,Measure.lintegral_compProd ((show Measurable (fun z : X × Y ↦ f z.1) from hf.comp measurable_fst).indicator hs)]
  apply lintegral_congr
  intro x
  change f x * κ x (Prod.mk x ⁻¹' s) =
    ∫⁻ y, s.indicator (fun z ↦ f z.1) (x,y) ∂κ x
  have e : (fun y ↦ s.indicator (fun z ↦ f z.1) (x,y)) =
      (Prod.mk x ⁻¹' s).indicator (fun _ ↦ f x) := by
    funext y
    by_cases h : (x,y) ∈ s <;> simp [h]
  rw [e,lintegral_indicator (measurable_prodMk_left hs),setLIntegral_const]

/-- Weight the first coordinate to have finite mass, disintegrate, then
cancel the positive weight. Only the projected law needs to be σ-finite. -/
theorem split_law [StandardBorelSpace Y] [Nonempty Y] (ρ : Measure (X × Y))
    [SigmaFinite ρ.fst] : ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ρ.fst ⊗ₘ κ = ρ := by
  let μ := ρ.fst
  let f := μ.toFinite.rnDeriv μ
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have pos : ∀ᵐ x ∂μ, f x ≠ 0 := by
    filter_upwards [Measure.rnDeriv_pos' (absolutelyContinuous_toFinite μ)] with x hx using hx.ne'
  have fin : ∀ᵐ x ∂μ, f x ≠ ∞ := Measure.rnDeriv_ne_top _ _
  let ν := ρ.withDensity (fun z ↦ f z.1)
  have eq : ν.fst = μ.withDensity f := fst_weight ρ hf
  let _ : IsFiniteMeasure ν := by
    have a : ν.fst = μ.toFinite := eq.trans
      (Measure.withDensity_rnDeriv_eq _ _ (toFinite_absolutelyContinuous μ))
    constructor
    have b := measure_lt_top μ.toFinite univ
    rwa [← a,Measure.fst,Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ] at b
  refine ⟨ν.condKernel,inferInstance,?_⟩
  have d := ν.disintegrate ν.condKernel
  rw [eq] at d
  have e := congrArg (fun m : Measure (X × Y) ↦ m.withDensity (fun z ↦ (f z.1)⁻¹)) d
  change ((μ.withDensity f) ⊗ₘ ν.condKernel).withDensity (fun z ↦ (f z.1)⁻¹) =
    (ρ.withDensity (fun z ↦ f z.1)).withDensity (fun z ↦ (f z.1)⁻¹) at e
  rw [← comp_weight _ _ (show Measurable (fun x ↦ (f x)⁻¹) from hf.inv),
    withDensity_inv_same hf pos fin,withDensity_inv_same (show Measurable (fun z : X × Y ↦ f z.1) from hf.comp measurable_fst)
      (ae_of_ae_map measurable_fst.aemeasurable pos)
      (ae_of_ae_map measurable_fst.aemeasurable fin)] at e
  exact e

end Erdos197.Limits

end

/-! ## Windows -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory

namespace Test

variable (T : Test) (K : Type)

def window : Set ((ℝ × K) × Label) :=
  {z | (T.start : ℝ) < z.1.1 ∧ z.1.1 < T.stop ∧ z.2.1 = T.color ∧
    (T.lo : ℝ) < z.2.2.val ∧ z.2.2.val < T.hi}

def box : Set ((ℝ × K) × Label) :=
  {z | (T.start : ℝ) ≤ z.1.1 ∧ z.1.1 ≤ T.stop ∧ z.2.1 = T.color ∧
    (T.lo : ℝ) ≤ z.2.2.val ∧ z.2.2.val ≤ T.hi}

variable [TopologicalSpace K]

theorem window_open : IsOpen (T.window K) := by
  have t : Continuous (fun z : (ℝ × K) × Label ↦ z.1.1) := continuous_fst.comp continuous_fst
  have r : Continuous (fun z : (ℝ × K) × Label ↦ z.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have c : IsOpen {z : (ℝ × K) × Label | z.2.1 = T.color} :=
    (isOpen_discrete ({T.color} : Set Bool)).preimage (continuous_fst.comp continuous_snd)
  exact (isOpen_lt continuous_const t).inter ((isOpen_lt t continuous_const).inter
    (c.inter ((isOpen_lt continuous_const r).inter (isOpen_lt r continuous_const))))

theorem box_closed : IsClosed (T.box K) := by
  have t : Continuous (fun z : (ℝ × K) × Label ↦ z.1.1) := continuous_fst.comp continuous_fst
  have r : Continuous (fun z : (ℝ × K) × Label ↦ z.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have c : IsClosed {z : (ℝ × K) × Label | z.2.1 = T.color} :=
    isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
  exact (isClosed_le continuous_const t).inter ((isClosed_le t continuous_const).inter
    (c.inter ((isClosed_le continuous_const r).inter (isClosed_le r continuous_const))))

theorem window_closure : closure (T.window K) ⊆ T.box K := by
  apply closure_minimal _ (T.box_closed K)
  rintro z ⟨l,r,c,a,b⟩
  exact ⟨l.le,r.le,c,a.le,b.le⟩

theorem endpoints : frontier (T.window K) ⊆
    {z | z.1.1 = (T.start : ℝ)} ∪ {z | z.1.1 = (T.stop : ℝ)} ∪
    {z | z.2.2.val = (T.lo : ℝ)} ∪ {z | z.2.2.val = (T.hi : ℝ)} := by
  intro z hz
  obtain ⟨l,r,c,a,b⟩ := T.window_closure K hz.1
  by_cases hl : z.1.1 = (T.start : ℝ)
  · exact .inl (.inl (.inl hl))
  by_cases hr : z.1.1 = (T.stop : ℝ)
  · exact .inl (.inl (.inr hr))
  by_cases ha : z.2.2.val = (T.lo : ℝ)
  · exact .inl (.inr ha)
  by_cases hb : z.2.2.val = (T.hi : ℝ)
  · exact .inr hb
  exfalso
  apply hz.2
  rw [(T.window_open K).interior_eq]
  exact ⟨lt_of_le_of_ne l (Ne.symm hl),lt_of_le_of_ne r hr,c,
    lt_of_le_of_ne a (Ne.symm ha),lt_of_le_of_ne b hb⟩

theorem window_compact [CompactSpace K] : IsCompact (closure (T.window K)) := by
  have h := ((isCompact_Icc (a := (T.start : ℝ)) (b := (T.stop : ℝ))).prod
    (isCompact_univ : IsCompact (Set.univ : Set K))).prod
    (isCompact_univ : IsCompact (Set.univ : Set Label))
  apply h.of_isClosed_subset isClosed_closure
  intro z hz
  obtain ⟨l,r,_⟩ := T.window_closure K hz
  exact ⟨⟨⟨l,r⟩,Set.mem_univ _⟩,Set.mem_univ _⟩

end Test

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]

theorem time_null (w : Avoiding) (hu : Diverges U) (t : ℝ) :
    S.joint w hu {z | z.1.1 = t} = 0 := by
  let _ : Countable S.phase := S.small
  let μ := haarLaw (Fiber S.phase)
  have eq : (S.joint w hu).map Prod.fst ({t} ×ˢ Set.univ) = 0 := by
    rw [S.joint_base w hu μ, Measure.prod_prod,measure_singleton,zero_mul]
  rw [Measure.map_apply measurable_fst ((measurableSet_singleton t).prod MeasurableSet.univ)] at eq
  refine measure_mono_null ?_ eq
  intro z hz
  exact ⟨hz,Set.mem_univ _⟩

end Spectrum
end Erdos197.Limits

end

/-! ## Conditional -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
  [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)] (w : Avoiding) (hu : Diverges U)

theorem conditioned : ∃ κ : Kernel S.Axis Label, IsMarkovKernel κ ∧
    (S.joint w hu).fst ⊗ₘ κ = S.joint w hu := by
  let _ : Countable S.phase := S.small
  let _ : SigmaFinite (S.joint w hu).fst := by
    rw [Measure.fst,S.joint_base w hu (haarLaw (Fiber S.phase))]
    infer_instance
  exact split_law _

def labels : Kernel S.Axis Label := (S.conditioned w hu).choose

instance markov_labels : IsMarkovKernel (S.labels w hu) := (S.conditioned w hu).choose_spec.1

theorem recover (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) ⊗ₘ S.labels w hu = S.joint w hu := by
  rw [← S.joint_base w hu μ]
  exact (S.conditioned w hu).choose_spec.2

end Spectrum

namespace Test
variable {K : Type} [MeasurableSpace K] (T : Test) (κ : Kernel (ℝ × K) Label)

def prob (x : ℝ × K) : ℝ := (κ x).real (Prod.mk x ⁻¹' T.window K)

theorem prob_bounds [IsMarkovKernel κ] (x : ℝ × K) :
    0 ≤ T.prob κ x ∧ T.prob κ x ≤ 1 :=
  ⟨measureReal_nonneg,by
    unfold prob
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

theorem prob_off {x : ℝ × K} (hx : x.1 ∉ Set.Ioo (T.start : ℝ) T.stop) :
    T.prob κ x = 0 := by
  have e : Prod.mk x ⁻¹' T.window K = ∅ := by
    ext y
    exact iff_of_false (fun h ↦ hx ⟨h.1,h.2.1⟩) (Set.notMem_empty _)
  rw [prob,e,measureReal_empty]

variable [TopologicalSpace K] [SecondCountableTopology K] [BorelSpace K] [IsMarkovKernel κ]

theorem prob_measurable : Measurable (T.prob κ) :=
  (Kernel.measurable_kernel_prodMk_left (κ := κ) (T.window_open K).measurableSet).ennreal_toReal

theorem prob_integral (ν : Measure (ℝ × K)) [SFinite ν] (F : ℝ × K → ℂ)
    (intF : IntegrableOn (fun z ↦ F z.1) (T.window K) (ν ⊗ₘ κ)) :
    (∫ z in T.window K, F z.1 ∂(ν ⊗ₘ κ)) = ∫ x, (T.prob κ x : ℂ) * F x ∂ν := by
  have mv := (T.window_open K).measurableSet
  rw [← integral_indicator mv,Measure.integral_compProd ((integrable_indicator_iff mv).mpr intF)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have e : (fun y ↦ (T.window K).indicator (fun z ↦ F z.1) (x,y)) =
      (Prod.mk x ⁻¹' T.window K).indicator (fun _ ↦ F x) := by
    funext y
    by_cases h : (x,y) ∈ T.window K <;> simp [h]
  change (∫ y, (T.window K).indicator (fun z ↦ F z.1) (x,y) ∂κ x) = _
  rw [e,integral_indicator (measurable_prodMk_left mv),setIntegral_const,Complex.real_smul]
  rfl

end Test
end Erdos197.Limits

end
