import CompactModel
import FixedEnds
import LineGeometry
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.UrysohnsLemma
import PhaseStripes
import RankOrder
import StripeMotion
import WidthClasses

/-! ## Cycle Flow -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}

def cycleFlow (g : H) : ℝ →+ Phases H where
  toFun x := flow (x*(2*width g))
  map_zero' := by rw [zero_mul,map_zero]
  map_add' x y := by rw [add_mul,map_add]

theorem cycleFlow_eval (p : 0 < speed g) (x : ℝ) :
    evaluate g (cycleFlow g x) = (x : UnitAddCircle) := by
  change evaluate g (flow (x*(2*width g))) = _
  rw [eval_flow,speed_width p,one_div,mul_left_comm,inv_mul_cancel₀ (by
    have := width_pos p
    positivity),mul_one]

theorem cycle_edge (p : 0 < speed g) (e : evaluate g k-a = (x : UnitAddCircle)) :
    EdgeAt g a k (-(x*(2*width g))) := by
  have := width_pos p
  unfold EdgeAt
  rw [e,neg_neg,mul_div_cancel_right₀ _ (by positivity)]

theorem cycle_in (p : 0 < speed g) (e : evaluate g k-a = (x : UnitAddCircle))
    (l : x+y ∈ Set.Ioo 0 (1/2)) : k+cycleFlow g y ∈ stripeSet g a := by
  change evaluate g (k+cycleFlow g y)-a ∈ halfArc
  rw [map_add,add_sub_right_comm,e,cycleFlow_eval p]
  exact ⟨_,l,AddCircle.coe_add _ _ _⟩

theorem cycle_off (p : 0 < speed g) (e : evaluate g k-a = (x : UnitAddCircle))
    (l : x+y ∈ Set.Ioo (1/2) 1) : k+cycleFlow g y ∉ stripeSet g a := by
  have m : x+(y-1/2) ∈ Set.Ioo 0 (1/2) := ⟨by linarith [l.1],by linarith [l.2]⟩
  have n := halfArc_disjoint (cycle_in p e m)
  change evaluate g (k+cycleFlow g (y-1/2))-a+((1/2:ℝ) : UnitAddCircle) ∉ halfArc at n
  rw [map_sub,map_add,map_sub,cycleFlow_eval p (1/2),
    show evaluate g k + (evaluate g (cycleFlow g y) - ((1/2:ℝ) : UnitAddCircle)) - a +
      ((1/2:ℝ) : UnitAddCircle) = evaluate g (k+cycleFlow g y)-a by rw [map_add]; abel] at n
  exact n

theorem cycle_forward (p : 0 < speed g) (e : evaluate g k-a = (x : UnitAddCircle)) :
    evaluate g (k+cycleFlow g 1)-a = (x : UnitAddCircle) := by
  rw [map_add,cycleFlow_eval p,AddCircle.coe_period,add_zero,e]

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

theorem interior_position (p : 0 < speed g) (a : UnitAddCircle) :
    ∀ᵐ k ∂μ, ∃ x ∈ Set.Ioo (0:ℝ) 1, x ≠ 1/2 ∧ evaluate g k-a = (x : UnitAddCircle) := by
  filter_upwards [evaluation_avoids μ p a,evaluation_avoids μ p (((1/2:ℝ) : UnitAddCircle)+a)] with k i j
  obtain ⟨t,l,u,e⟩ := circle_lift (evaluate g k-a)
  refine ⟨t,⟨l.lt_of_ne ?_,u⟩,?_,e.symm⟩
  · rintro rfl
    exact i (sub_eq_zero.mp (by simpa using e.symm))
  rintro rfl
  exact j (sub_eq_iff_eq_add.mp e.symm)

end Erdos197.Limits

end

/-! ## Filled Rank -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}

def filled (g : H) (a : UnitAddCircle) (R : Phases H → ℝ) (k : Phases H) : ℝ := by
  classical
  exact if k ∈ stripeSet g a then R k else R (k+cycleFlow g (-(1/2)))

def CleanAt (A : Set (Phases H)) (g : H) (a : UnitAddCircle) (k : Phases H) :=
  (k ∈ stripeSet g a → k ∈ innerPhase A) ∧
  (k+cycleFlow g (-(1/2)) ∈ stripeSet g a → k+cycleFlow g (-(1/2)) ∈ innerPhase A)

theorem filled_half (p : 0 < speed g) (e : evaluate g k-a = (x : UnitAddCircle))
    (m : x ∈ Set.Ioo 0 (1/2)) : filled g a R (k+cycleFlow g (1/2)) = filled g a R k := by
  have h : k ∈ stripeSet g a := by
    change evaluate g k-a ∈ halfArc
    rw [e]
    exact ⟨_,m,rfl⟩
  have n := cycle_off (y := 1/2) p e (by constructor <;> linarith [m.1,m.2])
  rw [filled,if_neg n,filled,if_pos h,map_neg,add_neg_cancel_right]

theorem filled_read (p : 0 < speed g)
    (e : evaluate g k-a = (x : UnitAddCircle)) (m : x ∈ Set.Ioo 0 1) (n : x ≠ 1/2)
    (u : CleanAt A g a k) :
    ∃ y, x+y ∈ Set.Ioo 0 (1/2) ∧ k+cycleFlow g y ∈ innerPhase A ∧
      filled g a R k = R (k+cycleFlow g y) := by
  rcases lt_or_gt_of_ne n with l|l
  · have h : k ∈ stripeSet g a := by
      change evaluate g k-a ∈ halfArc
      rw [e]
      exact ⟨x,⟨m.1,l⟩,rfl⟩
    refine ⟨0,by simpa using (show x ∈ Set.Ioo 0 (1/2) from ⟨m.1,l⟩),?_⟩
    rw [map_zero,add_zero,filled,if_pos h]
    exact ⟨u.1 h,rfl⟩
  have h : x+ -(1/2) ∈ Set.Ioo 0 (1/2) := ⟨by linarith,by linarith [m.2]⟩
  have z := cycle_off (y := 0) p e (by simpa using (show x ∈ Set.Ioo (1/2) 1 from ⟨l,m.2⟩))
  rw [map_zero,add_zero] at z
  exact ⟨_,h,u.2 (cycle_in p e h),by rw [filled,if_neg z]⟩

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

omit [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] in
theorem filled_meas (g : H) (a : UnitAddCircle) (m : Measurable R) :
    Measurable (filled g a R) := by
  unfold filled
  exact Measurable.ite (stripe_open g a).measurableSet m (m.comp (measurable_add_const _))

theorem Striped.clean (s : Striped μ A R g a) (m : MeasurableSet A) :
    ∀ᵐ k ∂μ, CleanAt A g a k := by
  have w := (inner_ae (μ := μ) m).trans s.support
  filter_upwards [w,(measurePreserving_add_right μ (cycleFlow g (-(1/2)))).quasiMeasurePreserving.ae w]
    with k c d
  exact ⟨(Iff.of_eq c).mpr,(Iff.of_eq d).mpr⟩

end Erdos197.Limits

end

/-! ## Cycle Records -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]

theorem read_cycle {r : ℝ} (p : 0 < speed g) (m : MeasurableSet A)
    (l : Stripe (core (traceSet A k)) (lineRank R k) r (-(x*(2*width g))) (width g))
    (b : x+y ∈ Set.Ioo 0 (1/2)) (t : k+cycleFlow g y ∈ innerPhase A) :
    R (k+cycleFlow g y) = r := by
  have i : y*(2*width g) ∈ traceSet (innerPhase A) k := t
  rw [trace_inner m] at i
  have w := width_pos p
  exact l.order.fixed _ ⟨i,by nlinarith [b.1],by nlinarith [b.2]⟩

theorem chart_cycle (p : 0 < speed g) (m : MeasurableSet A) (h : Chart A R g a k)
    (e : evaluate g k-a = (x : UnitAddCircle)) (b : x ∈ Set.Ioo 0 1) (n : x ≠ 1/2)
    (u : CleanAt A g a k) (v : CleanAt A g a (k+cycleFlow g 1)) :
    filled g a R k ≠ filled g a R (k+cycleFlow g 1) ∧
    ∀ᵐ t : ℝ, x+t ∈ Set.Ioo 0 (1/2) →
      k+cycleFlow g t ∈ A ∧ R (k+cycleFlow g t) = filled g a R k := by
  have j := h.at_edge (cycle_edge p e)
  obtain ⟨r,s,d,f,z⟩ := j.chart 0
  rw [show atIndex (-(x*(2*width g))) (width g) 0 = -(x*(2*width g)) by simp [atIndex]] at f
  rw [show atIndex (-(x*(2*width g))) (width g) (0+1) = -((x-1)*(2*width g)) by
    unfold atIndex; push_cast; ring] at z
  obtain ⟨y,b',i,o⟩ := filled_read (R := R) p e b n u
  have eq := o.trans (read_cycle p m f b' i)
  rw [eq]
  constructor
  · obtain ⟨t,l,q,r'⟩ := filled_read (R := R) p (cycle_forward p e) b n v
    rw [add_assoc,← map_add] at q r'
    rw [r',read_cycle p m z (show x-1+(1+t) ∈ Set.Ioo 0 (1/2) from
      ⟨by linarith [l.1],by linarith [l.2]⟩) q]
    exact d
  have pw := width_pos p
  have h' := scale_ae_real (f.labelled j.tiling) (by positivity : 2 * width g ≠ 0)
  filter_upwards [h'] with t v'
  intro a'
  rw [mul_comm (2*width g)] at v'
  exact v' ⟨by nlinarith [a'.1],by nlinarith [a'.2]⟩

end Erdos197.Limits

end

/-! ## Cycle Tracking -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}

def Tracks (A : Set (Phases H)) (R : Phases H → ℝ) (g : H) (a : UnitAddCircle)
    (k : Phases H) (x : ℝ) :=
  x ∈ Set.Ioo (0:ℝ) 1 ∧ x ≠ 1/2 ∧ evaluate g k-a = (x : UnitAddCircle) ∧
  ∀ᵐ t : ℝ, x+t ∈ Set.Ioo 0 (1/2) →
    k+cycleFlow g t ∈ A ∧ R (k+cycleFlow g t) = filled g a R k

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

theorem Striped.tracked (s : Striped μ A R g a) (m : MeasurableSet A) :
    ∀ᵐ k ∂μ, (∃ x, Tracks A R g a k x) ∧
      filled g a R k ≠ filled g a R (k+cycleFlow g 1) := by
  have v := (measurePreserving_add_right μ (cycleFlow g 1)).quasiMeasurePreserving.ae (s.clean m)
  filter_upwards [s.charts m,s.clean m,v,interior_position (μ := μ) s.pos a] with k h u w i
  obtain ⟨x,b,n,e⟩ := i
  obtain ⟨d,t⟩ := chart_cycle s.pos m h e b n u w
  exact ⟨⟨x,b,n,e,t⟩,d⟩

end Erdos197.Limits

end

/-! ## Compare Cycle -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}
    {d D : Phases H} {c u : ℝ}

theorem Tracks.compare (src : Tracks A R g a k x)
    (tgt : Tracks A R g a (2 • k-D) (2*x-u))
    (add : D = d+cycleFlow g c)
    (cmp : ∀ᵐ v : ℝ, k+cycleFlow g v ∈ A → 2 • (k+cycleFlow g v)-d ∈ A →
      R (2 • (k+cycleFlow g v)-d) ≤ R (k+cycleFlow g v))
    (meet : ∃ r ∈ Set.Ioo (0:ℝ) (1/2), 2*r-u+c ∈ Set.Ioo 0 (1/2)) :
    filled g a R (2 • k-D) ≤ filled g a R k := by
  let I := {v : ℝ | x+v ∈ Set.Ioo (0:ℝ) (1/2) ∧ (2*x-u)+(c+2*v) ∈ Set.Ioo 0 (1/2)}
  have op : IsOpen I :=
    (isOpen_Ioo.preimage (show Continuous (fun v : ℝ ↦ x+v) by fun_prop)).inter
      (isOpen_Ioo.preimage (show Continuous (fun v : ℝ ↦ 2*x-u+(c+2*v)) by fun_prop))
  obtain ⟨r,i,j⟩ := meet
  have ne : I.Nonempty := ⟨r-x,by rw [show x+(r-x) = r by ring]; exact i,by
    rw [show 2*x-u+(c+2*(r-x)) = 2*r-u+c by ring]; exact j⟩
  have e := (measurePreserving_add_left volume c).quasiMeasurePreserving.ae tgt.2.2.2
  obtain ⟨v,⟨l,h⟩,sv,tv,f⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (op.measure_pos volume ne).ne' (ae_restrict_of_ae (src.2.2.2.and
      ((scale_ae_real e (by norm_num : (2:ℝ) ≠ 0)).and cmp)))
  obtain ⟨m,z⟩ := sv l
  obtain ⟨n,w⟩ := tv h
  have eq : 2 • (k+cycleFlow g v)-d = 2 • k-D+cycleFlow g (c+2*v) := by
    rw [add,two_smul,two_smul,two_mul,map_add,map_add]
    abel
  rw [eq] at f
  exact w.symm.trans_le ((f m n).trans_eq z)

end Erdos197.Limits

end

/-! ## Double Position -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}
    {d D : Phases H} {c u : ℝ}

omit [Module ℚ H] [Countable H] in
theorem double_position (e : evaluate g k-a = (x : UnitAddCircle))
    (r : evaluate g D = a) (z : u = 0 ∨ u = 1) :
    evaluate g (2 • k-D)-a = ((2*x-u : ℝ) : UnitAddCircle) := by
  have t : (u : UnitAddCircle) = 0 := by
    rcases z with rfl|rfl
    · rw [AddCircle.coe_zero]
    exact AddCircle.coe_period 1
  rw [two_smul,map_sub,map_add,r,two_mul,AddCircle.coe_sub,AddCircle.coe_add,t,sub_zero,← e]
  abel

theorem position_inj (b : x ∈ Set.Ioo 0 1) (j : y ∈ Set.Ioo 0 1)
    (e : (x : UnitAddCircle) = (y : UnitAddCircle)) : x = y :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (show x ∈ Set.Ico (0:ℝ) (0+1) from ⟨b.1.le,by simpa using b.2⟩)
    (show y ∈ Set.Ico (0:ℝ) (0+1) from ⟨j.1.le,by simpa using j.2⟩)).mp e

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

theorem RanksBelow.shift (h : RanksBelow μ A A R R d) (p : 0 < speed g) :
    ∀ᵐ k ∂μ, ∀ᵐ v : ℝ, k+cycleFlow g v ∈ A → 2 • (k+cycleFlow g v)-d ∈ A →
      R (2 • (k+cycleFlow g v)-d) ≤ R (k+cycleFlow g v) := by
  filter_upwards [shift_all h] with k t
  have := width_pos p
  filter_upwards [scale_ae_real t (by positivity : 2*width g ≠ 0)] with v w
  rw [mul_comm (2*width g)] at w
  exact w

end Erdos197.Limits

end

/-! ## Preserving Le -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

theorem preserving_eq_of_le {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {F : X → ℝ}
    (mp : MeasurePreserving T μ μ) (m : Measurable F) (le : ∀ᵐ x ∂μ, F (T x) ≤ F x) :
    ∀ᵐ x ∂μ, F (T x) = F x := by
  have all (q : ℚ) : ∀ᵐ x ∂μ, F (T x) < q → F x < q := by
    let A := {x | F x < (q:ℝ)}
    have ma : MeasurableSet A := measurableSet_lt m measurable_const
    have eq : A =ᵐ[μ] T ⁻¹' A := by
      refine ae_eq_of_ae_subset_of_measure_ge ?_ (mp.measure_preimage ma.nullMeasurableSet).le
        ma.nullMeasurableSet (measure_ne_top _ _)
      filter_upwards [le] with x i
      exact fun v ↦ i.trans_lt v
    filter_upwards [eq] with x e
    exact (Iff.of_eq e).mpr
  filter_upwards [le,ae_all_iff.mpr all] with x e w
  refine le_antisymm e (le_of_not_gt ?_)
  intro l
  obtain ⟨q,i,j⟩ := exists_rat_btwn l
  exact (w q i).not_gt j

end Erdos197.Limits

end

/-! ## Paired Hits -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}
    {d D : Phases H} {c u : ℝ}

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

def Hit (μ : Measure (Phases H)) (A : Set (Phases H)) (R : Phases H → ℝ)
    (g : H) (D : Phases H) (u : ℝ) : Prop :=
  ∃ d c, D = d+cycleFlow g c ∧ RanksBelow μ A A R R d ∧
    ∃ r ∈ Set.Ioo (0:ℝ) (1/2), 2*r-u+c ∈ Set.Ioo 0 (1/2)

namespace Striped
variable (s : Striped μ A R g a) (o : PhaseOrder A R)
  (e : evaluate g D = a)
include s o e

theorem target_le (h : Hit μ A R g D u) (z : u = 0 ∨ u = 1) :
    ∀ᵐ k ∂μ, ∀ x, Tracks A R g a k x → 2*x-u ∈ Set.Ioo 0 1 →
      filled g a R (2 • k-D) ≤ filled g a R k := by
  obtain ⟨d,c,w,r,i⟩ := h
  have v := (twice_preserving μ D).quasiMeasurePreserving.ae (s.tracked o.meas)
  filter_upwards [v,r.shift s.pos] with k b f
  intro x j l
  obtain ⟨⟨y,t⟩,_⟩ := b
  have eq := position_inj t.1 l (t.2.2.1.symm.trans (double_position j.2.2.1 e z))
  subst y
  exact j.compare t w f i

theorem target_eq (l : Hit μ A R g D 0) (r : Hit μ A R g D 1) :
    ∀ᵐ k ∂μ, filled g a R (2 • k-D) = filled g a R k := by
  refine preserving_eq_of_le (twice_preserving μ D) (filled_meas _ _ o.rank) ?_
  filter_upwards [s.tracked o.meas,s.target_le o e l (.inl rfl),s.target_le o e r (.inr rfl)]
    with k t b c
  obtain ⟨x,h⟩ := t.1
  rcases lt_or_gt_of_ne h.2.1 with m|m
  · exact b x h ⟨by linarith [h.1.1],by linarith⟩
  exact c x h ⟨by linarith,by linarith [h.1.2]⟩

theorem no_pair (l : Hit μ A R g D 0) (r : Hit μ A R g D 1) : False := by
  have f := s.target_eq o e l r
  have u := (measurePreserving_add_right μ (cycleFlow g (1/2))).quasiMeasurePreserving.ae f
  have v := (twice_preserving μ D).quasiMeasurePreserving.ae (s.tracked o.meas)
  obtain ⟨k,m,w,b,i,j⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (s.nonempty_row o.meas o.rank) (ae_restrict_of_ae (s.support.and (v.and (f.and u))))
  have inside : evaluate g k-a ∈ halfArc := (Iff.of_eq w).mp m
  obtain ⟨x,t,z⟩ := inside
  have a' := filled_half (R := R) s.pos z.symm t
  have eq : 2 • (k+cycleFlow g (1/2))-D = 2 • k-D+cycleFlow g 1 := by
    rw [two_smul,two_smul,show cycleFlow g 1 = cycleFlow g (1/2)+cycleFlow g (1/2) by
      rw [← map_add,show (1:ℝ)/2+1/2 = 1 by norm_num]]
    abel
  rw [eq] at j
  exact b.2 (i.trans (a'.symm.trans j.symm))

end Striped

end Erdos197.Limits

end

/-! ## Parallel Ranks -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}
    {d D : Phases H} {c u : ℝ}

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

variable {J : ℝ →+ Phases H}

omit [IsProbabilityMeasure μ] in
theorem Striped.parallel_rank (s : Striped μ A R g a) (o : PhaseOrder A R)
    (cj : Continuous J) (e : ∀ t, evaluate g (J t) = 0) :
    ∀ᵐ k ∂μ, k ∈ A → k + J 1 ∈ A ∧ R (k+J 1) = R k := by
  let B := stripeSet g a
  let P := fun k ↦ (k ∈ A ↔ k ∈ B)
  have mp : MeasurableSet {k | P k} :=
    MeasurableSet.iff o.meas (stripe_open g a).measurableSet
  have w : ∀ᵐ k ∂μ, P k := s.support.mono fun _ h ↦ Iff.of_eq h
  have l : ∀ᵐ k ∂μ, ∀ᵐ t : ℝ, P (k+J t) := by
    have b : MeasurableSet {v : Phases H × ℝ | P (v.1+J v.2)} :=
      (continuous_fst.add (cj.comp continuous_snd)).measurable mp
    apply (Measure.ae_ae_comm b).mpr
    exact Eventually.of_forall fun t ↦ (measurePreserving_add_right μ (J t)).quasiMeasurePreserving.ae w
  filter_upwards [w,l,(measurePreserving_add_right μ (J 1)).quasiMeasurePreserving.ae w] with k z m u
  intro i
  have h (t : ℝ) : k+J t ∈ B := by
    change evaluate g (k+J t)-a ∈ halfArc
    rw [map_add,e,add_zero]
    exact z.mp i
  let E := {t : ℝ | k+J t ∈ A}
  let T := fun t ↦ R (k+J t)
  have ae : ∀ᵐ t : ℝ, t ∈ E := m.mono fun t v ↦ v.mpr (h t)
  have all : volume (Set.univ \ E) = 0 := by
    exact measure_mono_null (fun _ x ↦ x.2) (ae_iff.mp ae)
  have t : Ordered E T := by
    refine ⟨(continuous_const.add cj).measurable o.meas,o.rank.comp
      (continuous_const.add cj).measurable,?_⟩
    intro x ix v iv y iy ap
    apply o.extreme (k+J x) ix (k+J v) iv (k+J y) iy
    rw [show y = v+v-x by linarith,map_sub,map_add,two_smul]
    abel
  have n : k+J 1 ∈ A := u.mpr (h _)
  have z' : 0 ∈ E := by simpa [E] using i
  have f := t.full isOpen_univ isPreconnected_univ all 1 n (Set.mem_univ _) 0 z' (Set.mem_univ _)
  exact ⟨n,by simpa [T] using f⟩

theorem Striped.adjust_offset (s : Striped μ A R g a) (o : PhaseOrder A R)
    (cj : Continuous J) (e : ∀ t, evaluate g (J t) = 0)
    (r : RanksBelow μ A A R R (d-J 1)) : RanksBelow μ A A R R d := by
  have v := (twice_preserving μ d).quasiMeasurePreserving.ae (s.parallel_rank o cj e)
  unfold RanksBelow at r ⊢
  filter_upwards [v,r] with k t f
  intro i j
  obtain ⟨h,b⟩ := t j
  rw [show 2 • k-(d-J 1) = 2 • k-d+J 1 by abel] at f
  exact b.symm.trans_le (f i h)

end Erdos197.Limits

end

/-! ## Exclude Offsets -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}
    {d D : Phases H} {c u : ℝ}

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

namespace Striped
variable (s : Striped μ A R g a) (o : PhaseOrder A R)
include s o

theorem excludes_high (r : RanksBelow μ A A R R d)
    (e : evaluate g d-a = (x : UnitAddCircle)) (b : x ∈ Set.Ioo (1/2) 1) : False := by
  let D := d+cycleFlow g (1-x)
  have z : evaluate g D = a := by
    apply sub_eq_zero.mp
    rw [show D = d+cycleFlow g (1-x) from rfl,map_add,add_sub_right_comm,e,cycleFlow_eval s.pos,
      ← AddCircle.coe_add,show x+(1-x) = 1 by ring,AddCircle.coe_period]
  apply s.no_pair o z
  · exact ⟨d,1-x,rfl,r,(x-1/2)/4,by constructor <;> linarith [b.1,b.2],
      by constructor <;> linarith [b.1,b.2]⟩
  exact ⟨d,1-x,rfl,r,(1+x)/4,by constructor <;> linarith [b.1,b.2],
    by constructor <;> linarith [b.1,b.2]⟩

theorem excludes_quarter (r : RanksBelow μ A A R R d)
    (u : RanksBelow μ A A R R (d+cycleFlow g 1))
    (e : evaluate g d-a = ((1/4:ℝ) : UnitAddCircle)) : False := by
  let D := d+cycleFlow g (3/4)
  have z : evaluate g D = a := by
    apply sub_eq_zero.mp
    rw [show D = d+cycleFlow g (3/4) from rfl,map_add,add_sub_right_comm,e,cycleFlow_eval s.pos,
      ← AddCircle.coe_add,show (1:ℝ)/4+3/4 = 1 by norm_num,AddCircle.coe_period]
  apply s.no_pair o z
  · have t : D = d+cycleFlow g 1+cycleFlow g (-(1/4)) := by
      unfold D
      rw [add_assoc,← map_add,show (1:ℝ) + -(1/4) = 3/4 by norm_num]
    exact ⟨_,-(1/4),t,u,1/4,by constructor <;> norm_num,by constructor <;> norm_num⟩
  exact ⟨d,3/4,rfl,r,1/4,by constructor <;> norm_num,by constructor <;> norm_num⟩

theorem excludes_path {J : ℝ →+ Phases H} (cj : Continuous J)
    (w : ∀ t, evaluate g (J t) = (t : UnitAddCircle))
    (r : RanksBelow μ A A R R d) (u : RanksBelow μ A A R R (d+J 1))
    (e : evaluate g d-a = ((1/4:ℝ) : UnitAddCircle)) : False := by
  let K := cycleFlow g-J
  have c : Continuous (cycleFlow g) := flow_continuous.comp (continuous_id.mul continuous_const)
  have k : Continuous K := c.sub cj
  have m (t) : evaluate g (K t) = 0 := by
    change evaluate g (cycleFlow g t-J t) = 0
    rw [map_sub,cycleFlow_eval s.pos,w,sub_self]
  refine s.excludes_quarter o r (s.adjust_offset o k m ?_) e
  rw [show d+cycleFlow g 1-K 1 = d+J 1 by
    change d+cycleFlow g 1-(cycleFlow g 1-J 1) = d+J 1
    abel]
  exact u

end Striped

end Erdos197.Limits

end

/-! ## Orbit Member -/

noncomputable section
namespace Erdos197.Limits

variable {H : Type} [AddCommGroup H] {z y : Fiber H}

/-- For a polynomial in the characters it suffices to test the characters which
vanish on the generator. Every remaining difference is itself a difference
under translation by the generator. -/
theorem Trig.difference (h : ∀ a g, harmonic a g z = 1 → harmonic a g y = 1)
    {P : C(Fiber H, ℂ)} (p : Trig P) :
    ∃ Q : C(Fiber H, ℂ), ∀ x, P (x+y)-P x = Q (x+z)-Q x := by
  induction p with
  | atom a g =>
    by_cases t : harmonic a g z = 1
    · refine ⟨0,fun x ↦ ?_⟩
      change harmonic a g (x+y)-harmonic a g x = (0:ℂ)-0
      rw [harmonic_translate,h a g t,mul_one,sub_self,sub_self]
    let c := (harmonic a g y - 1)/(harmonic a g z - 1)
    refine ⟨c • wave a g,fun x ↦ ?_⟩
    change harmonic a g (x+y)-harmonic a g x = c*harmonic a g (x+z)-c*harmonic a g x
    have b : c*(harmonic a g z-1) = harmonic a g y-1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr t)
    rw [harmonic_translate,harmonic_translate]
    linear_combination -harmonic a g x * b
  | plus _ _ i j =>
    obtain ⟨Q,u⟩ := i
    obtain ⟨R,v⟩ := j
    refine ⟨Q+R,fun x ↦ ?_⟩
    simp only [ContinuousMap.add_apply]
    linear_combination u x + v x
  | scale c _ i =>
    obtain ⟨Q,u⟩ := i
    refine ⟨c • Q,fun x ↦ ?_⟩
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    linear_combination c * u x

theorem orbit_member (h : ∀ a g, harmonic a g z = 1 → harmonic a g y = 1) :
    y ∈ (AddSubgroup.zmultiples z).topologicalClosure := by
  let K := (AddSubgroup.zmultiples z).topologicalClosure
  have ck : IsClosed (K : Set (Fiber H)) := isClosed_closure
  have zk : z ∈ K := subset_closure (AddSubgroup.mem_zmultiples z)
  by_contra no
  have d : Disjoint (K : Set (Fiber H)) ((fun x ↦ x+y) '' (K : Set (Fiber H))) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ i ⟨x,m,rfl⟩
    exact no (by simpa using K.sub_mem i m)
  obtain ⟨f,l,r,_⟩ := exists_continuous_zero_one_of_isClosed ck
    (ck.isCompact.image (continuous_id.add continuous_const)).isClosed d
  let F : C(Fiber H, ℂ) := ⟨fun x ↦ (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  obtain ⟨P,p,b⟩ := Metric.mem_closure_iff.mp (trig_dense F) (1/3) (by norm_num)
  obtain ⟨Q,t⟩ := Trig.difference h p
  have a (x) : |f x-(P x).re| < 1/3 := by
    have v : dist (F x) (P x) < 1/3 := (ContinuousMap.dist_apply_le_dist x).trans_lt b
    rw [dist_eq_norm] at v
    simpa [F] using (Complex.abs_re_le_norm _).trans_lt v
  obtain ⟨x,m,u⟩ := ck.isCompact.exists_isMaxOn ⟨0,K.zero_mem⟩
    (Complex.continuous_re.comp Q.continuous).continuousOn
  have i : (Q (x+z)).re ≤ (Q x).re := u (K.add_mem m zk)
  have j := congrArg Complex.re (t x)
  rw [Complex.sub_re,Complex.sub_re] at j
  have w := (abs_lt.mp (a x)).1
  have v := (abs_lt.mp (a (x+y))).2
  rw [show f x = 0 from l m] at w
  rw [show f (x+y) = 1 from r ⟨x,m,rfl⟩] at v
  linarith

end Erdos197.Limits

end

/-! ## Winding -/

noncomputable section
namespace Erdos197.Limits

theorem separate_rate {x : ℝ} (h : ¬ ∃ q : ℚ, (q : ℝ) = x) :
    ∃ L : ℝ →ₗ[ℚ] ℝ, L x = 1 ∧ ∀ q : ℚ, L q = 0 := by
  let p := Submodule.span ℚ ({1} : Set ℝ)
  have m : x ∉ p := by
    intro i
    obtain ⟨q,e⟩ := Submodule.mem_span_singleton.mp i
    exact h ⟨q,by simpa using e⟩
  obtain ⟨L,u,v⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℝ) m (1:ℝ)
  refine ⟨L,v,fun q ↦ ?_⟩
  have n : (q : ℝ) ∈ p := Submodule.mem_span_singleton.mpr ⟨q,by simp⟩
  exact DFunLike.congr_fun u ⟨q,n⟩

variable {H : Type} [AddCommGroup H]

def winding (b : H →+ ℝ) : ℝ →+ Phases H where
  toFun v := ⟨fun g ↦ ((b g * v : ℝ) : UnitAddCircle),by
    constructor
    · simp
    intro x y
    dsimp only
    rw [map_add,add_mul,AddCircle.coe_add]⟩
  map_zero' := by
    apply characters_ext
    intro g
    change ((b g * 0 : ℝ) : UnitAddCircle) = 0
    simp
  map_add' u v := by
    apply characters_ext
    intro g
    change ((b g * (u+v) : ℝ) : UnitAddCircle) =
      ((b g * u : ℝ) : UnitAddCircle) + ((b g * v : ℝ) : UnitAddCircle)
    rw [mul_add,AddCircle.coe_add]

theorem winding_eval (b : H →+ ℝ) (g : H) (v : ℝ) :
    evaluate g (winding b v) = ((b g * v : ℝ) : UnitAddCircle) := rfl

theorem winding_continuous (b : H →+ ℝ) : Continuous (winding b) := by
  have c : Continuous (fun v : ℝ ↦ fun g : H ↦ ((b g * v : ℝ) : UnitAddCircle)) :=
    continuous_pi fun g ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul continuous_id)
  exact c.subtype_mk (fun v ↦ (winding b v).property)

end Erdos197.Limits

end

/-! ## Irrational Path -/

noncomputable section
namespace Erdos197.Limits.Spectrum

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))

def offsets : AddSubgroup (Fiber S.phase) :=
  (AddSubgroup.zmultiples (generator,toPhase S.standard)).topologicalClosure

theorem all_offsets (c : Bool) :
    (S.offsets : Set (Fiber S.phase)) = S.allowed c ∪ S.allowed (!c) := by
  have e : (S.offsets : Set (Fiber S.phase)) = closure (Set.range S.offset) := by
    change closure (Set.range (fun n : ℤ ↦ n • (generator,toPhase S.standard))) = _
    exact closure_range_zsmul_eq_nsmul _
  have b : Set.range S.offset = (S.offset '' {m | w.color m = c}) ∪
      (S.offset '' {m | w.color m = !c}) := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩
      by_cases z : w.color n = c
      · exact .inl ⟨n,z,rfl⟩
      exact .inr ⟨n,by change w.color n = !c; cases c <;> cases h : w.color n <;> simp_all,rfl⟩
    rintro (⟨n,_,rfl⟩|⟨n,_,rfl⟩) <;> exact ⟨n,rfl⟩
  rw [e,b,closure_union,allowed,allowed]

theorem path_for_irrational {g : S.phase} (h : ¬ ∃ q : ℚ, (q : ℝ) = S.standard g) :
    ∃ J : ℝ →+ Phases S.phase, Continuous J ∧
      (∀ t, evaluate g (J t) = (t : UnitAddCircle)) ∧ ∀ t, (0,J t) ∈ S.offsets := by
  obtain ⟨L,u,b⟩ := separate_rate h
  let B := L.toAddMonoidHom.comp S.standard
  refine ⟨winding B,winding_continuous _,?_,?_⟩
  · intro t
    rw [winding_eval,show B g = 1 from u,one_mul]
  intro t
  apply orbit_member
  intro a i c
  change melody (((a:ℝ) : UnitAddCircle) + (S.standard i : UnitAddCircle)) = 1 at c
  rw [← AddCircle.coe_add] at c
  have z := melody_inj (c.trans (show melody 0 = 1 by simp).symm)
  obtain ⟨n,m⟩ := (AddCircle.coe_eq_zero_iff 1).mp z
  rw [zsmul_eq_mul,mul_one] at m
  have l : B i = 0 := by
    have j := congrArg L m
    have f : L (n:ℝ) = 0 := by simpa using b (n:ℚ)
    rw [map_add,b,f] at j
    change L (S.standard i) = 0
    linarith
  change melody (evaluate a (0 : Residues) + evaluate i (winding B t)) = 1
  rw [map_zero,zero_add,winding_eval,l,zero_mul,AddCircle.coe_zero]
  simp

end Erdos197.Limits.Spectrum

end

/-! ## Complement Colour -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label} [IsMarkovKernel κ]
    {W : Set (ℝ × Residues × Phases H)} {ν : Measure (ℝ × Residues × Phases H)}
    {p q : Residues} {c : Bool} {g : H} {a v : ℝ}
    {i : H} {b u : ℝ}

theorem MovingColour.opposite (x : MovingColour κ π W c p g a v)
    (y : MovingColour κ π W (!c) p i b u) (h : Sections κ ν W) :
    i = g ∧ (b : UnitAddCircle) = (a : UnitAddCircle)+((1/2:ℝ) : UnitAddCircle) := by
  let A (t : ℝ) := ((a+speed g*(v*t) : ℝ) : UnitAddCircle)
  let B (t : ℝ) := ((b+speed i*(u*t) : ℝ) : UnitAddCircle)
  let e := ((1/2:ℝ) : UnitAddCircle)
  have o := h.time_order (!c) p
  have f : ∀ᵐ t ∂positiveTime, i = g ∧ B t = A t+e := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [x.exact_share,y.exact_share,y.motion.moving] with t r s m
    intro pt
    have k := m pt
    have n := k.nonempty_row (o.horizontal t).meas (o.horizontal t).rank
    apply k.identify (o.horizontal t).meas n x.motion.pos
    apply ae_le_set.mp
    filter_upwards [r pt,s pt,k.support,stripe_complement π x.motion.pos (A t)]
      with z f j l q
    intro w
    apply q
    intro v'
    have h1 : z ∈ stripeSet i (B t) := (Iff.of_eq l).mp w
    have m1 : share κ c (t,p,z) = 1 := f.trans (Set.indicator_of_mem v' _)
    have m2 : share κ (!c) (t,p,z) = 1 := j.trans (Set.indicator_of_mem h1 _)
    linarith [share_add κ c (t,p,z)]
  obtain ⟨t,_,⟨idg,l⟩,_,m⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioi.measure_pos volume (show (Set.Ioi (0:ℝ)).Nonempty from Set.nonempty_Ioi)).ne'
    (f.and (twice_ae f))
  have z (r s : ℝ) : ((r+s*t : ℝ) : UnitAddCircle) + ((r+s*t : ℝ) : UnitAddCircle) -
      ((r+s*(2*t) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
    rw [← AddCircle.coe_add,← AddCircle.coe_sub,show r+s*t+(r+s*t)-(r+s*(2*t)) = r by ring]
  have za : A t+A t-A (2*t) = (a : UnitAddCircle) := by
    unfold A
    convert! z a (speed g*v) using 1
    simp only [mul_assoc]
  have zb : B t+B t-B (2*t) = (b : UnitAddCircle) := by
    unfold B
    convert! z b (speed i*u) using 1
    simp only [mul_assoc]
  refine ⟨idg,?_⟩
  change (b : UnitAddCircle) = (a : UnitAddCircle)+e
  rw [← zb,← za,l,m]
  abel

end Erdos197.Limits

end

/-! ## Rational Direction -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

omit [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] in
theorem rational_at [Countable S.phase] {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W)
    (p : Residues) {c : Bool}
    (cross : ∀ i d, (p,d) ∈ S.allowed i → Cross (S.labels w hu) π i p p d)
    {g : S.phase} {a v : ℝ}
    (x : MovingColour (S.labels w hu) π W c p g a v)
    (y : ∃ j b u, MovingColour (S.labels w hu) π W (!c) p j b u) :
    ∃ q : ℚ, (q : ℝ) = S.standard g := by
  obtain ⟨j,b,u,y⟩ := y
  obtain ⟨eq,ab⟩ := x.opposite y h
  subst g
  obtain ⟨A,R,f⟩ := x.frame h
  obtain ⟨B,T,t⟩ := y.frame h
  by_contra n
  obtain ⟨J,cj,e,m⟩ := S.path_for_irrational n
  let z : UnitAddCircle := ((1/4:ℝ) : UnitAddCircle)
  have force (d) (i : (p,d) ∈ S.offsets) (l : evaluate j d-(a : UnitAddCircle) = z) :
      RanksBelow π A A R R d := by
    rw [← SetLike.mem_coe,S.all_offsets c] at i
    rcases i with k|k
    · exact (cross c d k).aligned f f rfl
    exfalso
    refine t.stripe.excludes_high t.order ((cross (!c) d k).aligned t t rfl) (x := 3/4) ?_ (by
      constructor <;> norm_num)
    rw [ab,← sub_sub,l]
    unfold z
    rw [← AddCircle.coe_sub,show (1:ℝ)/4-1/2 = 3/4-1 by norm_num,AddCircle.coe_sub,
      AddCircle.coe_period,sub_zero]
  obtain ⟨d,k⟩ := S.allowed_residue c p
  have i : (p,d) ∈ S.offsets := by
    rw [← SetLike.mem_coe,S.all_offsets c]
    exact .inl k
  obtain ⟨v',_,_,l⟩ := circle_lift (z+(a : UnitAddCircle)-evaluate j d)
  let D := d+J v'
  have w : (p,D) ∈ S.offsets := by simpa [D] using S.offsets.add_mem i (m v')
  have u' : evaluate j D-(a : UnitAddCircle) = z := by
    unfold D
    rw [map_add,e,l]
    abel
  have w' : (p,D+J 1) ∈ S.offsets := by simpa using S.offsets.add_mem w (m 1)
  have v'' : evaluate j (D+J 1)-(a : UnitAddCircle) = z := by
    rw [map_add,e,AddCircle.coe_period,add_zero,u']
  exact f.stripe.excludes_path f.order cj e (force D w u') (force _ w' v'') u'

theorem rational_directions {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W) :
    let _ : Countable S.phase := S.small
    ∀ᵐ p ∂μ, ∀ c g a v, MovingColour (S.labels w hu) π W c p g a v →
      ∃ q : ℚ, (q : ℝ) = S.standard g := by
  intro small
  obtain ⟨P,m,k⟩ := S.crossing hu μ π
  filter_upwards [m,S.both_moving hu μ π h] with p i b
  intro c g a v x
  refine S.rational_at hu μ π h p ?_ x (b (!c))
  intro j d l
  apply k p p i i j d
  rwa [two_smul,add_sub_cancel_right]

end Erdos197.Limits.Spectrum

end
