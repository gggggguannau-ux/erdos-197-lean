import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.Compact
import PhaseStripes
import RankOrder
import TimeBalance

/-! ## Series Chart -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

namespace Line

def Labelled (E : Set ℝ) (R : ℝ → ℝ) (a w r : ℝ) : Prop :=
  ∀ᵐ v : ℝ, v ∈ Set.Ioo a (a+w) → v ∈ E ∧ R v = r

variable {E : Set ℝ} {R : ℝ → ℝ} {w a b r : ℝ}

theorem Stripe.labelled (h : Stripe (core E) R r a w) (t : Tiling (core E) R) :
    Labelled E R a w r := by
  filter_upwards [h.single t] with v e
  intro m
  have u : v ∈ part (core E) (a-w) (a+2*w) := (Iff.of_eq e).mpr m
  exact ⟨u.1.1,h.order.fixed v u⟩

theorem Series.rebase (h : Series E R a w)
    (e : ((-a/(2*w) : ℝ) : UnitAddCircle) = ((-b/(2*w) : ℝ) : UnitAddCircle)) :
    Series E R b w := by
  have p : 0 < 2*w := mul_pos (by norm_num) h.pos
  have z : (((b-a)/(2*w) : ℝ) : UnitAddCircle) = 0 := by
    rw [show (b-a)/(2*w) = -a/(2*w) - -b/(2*w) by ring,AddCircle.coe_sub,e,sub_self]
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff 1).mp z
  rw [zsmul_eq_mul,mul_one,eq_div_iff p.ne'] at hj
  obtain ⟨r,g⟩ := h.runs j
  rw [show b = atIndex a w j by unfold atIndex; linarith]
  exact g.series h.tiling

theorem Series.labels (h : Series (core E) R a w) :
    ∃ r s, r ≠ s ∧ Labelled E R a w r ∧ Labelled E R (a+2*w) w s := by
  obtain ⟨r,e⟩ := h.runs 0
  have g : Stripe (core E) R r a w := by simpa [atIndex] using e
  obtain ⟨s,n,b⟩ := g.next h.tiling
  exact ⟨r,s,n,g.labelled h.tiling,b.labelled h.tiling⟩

end Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} {A : Set (Phases H)} {R : Phases H → ℝ}
    {g : H} {a : UnitAddCircle}

def width (g : H) := 1/(2*speed g)

theorem Striped.chart (h : Striped μ A R g a) (ma : MeasurableSet A) :
    ∀ᵐ k ∂μ, ∀ b : ℝ, evaluate g k - a = ((-b/(2*width g) : ℝ) : UnitAddCircle) →
      Series (core (traceSet A k)) (lineRank R k) b (width g) := by
  obtain ⟨w,p,d,s⟩ := h.lines
  have e : width g = w := by rw [width,d]; field_simp
  rw [e]
  filter_upwards [s] with k hk
  obtain ⟨y,t,z⟩ := hk
  rw [trace_inner ma] at t
  exact fun b hb ↦ t.rebase (z.symm.trans hb)

end Erdos197.Limits

end

/-! ## Phase Edge -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H] {g h : H}

theorem width_pos (p : 0 < speed g) : 0 < width g := by unfold width; positivity

theorem width_injective (e : width g = width h) : g = h := by
  simp only [width,one_div,inv_inj] at e
  exact speed_injective (by linarith)

theorem speed_width (p : 0 < speed g) : speed g = 1/(2*width g) := by
  unfold width
  field_simp

def EdgeAt (g : H) (a : UnitAddCircle) (k : Phases H) (b : ℝ) : Prop :=
  evaluate g k - a = ((-b/(2*width g) : ℝ) : UnitAddCircle)

variable {a c : UnitAddCircle} {k : Phases H} {b v : ℝ}

namespace EdgeAt

theorem unique (u : EdgeAt g a k b) (t : EdgeAt g c k b) : a = c :=
  by unfold EdgeAt at u t; exact sub_right_inj.mp (u.trans t.symm)

theorem indexed (u : EdgeAt g a k b) (p : 0 < speed g) (j : ℤ) :
    EdgeAt g a k (atIndex b (width g) j) := by
  have pos := width_pos p
  unfold EdgeAt at u ⊢
  rw [u,show -atIndex b (width g) j/(2*width g) = -b/(2*width g) - j by
    unfold atIndex; field_simp; ring,AddCircle.coe_sub,circle_int,sub_zero]

theorem along (u : EdgeAt g a k b) (p : 0 < speed g) (v : ℝ) :
    evaluate g (k + flow v) - a = (((v-b)/(2*width g) : ℝ) : UnitAddCircle) := by
  unfold EdgeAt at u
  rw [map_add,add_sub_right_comm,u,eval_flow,speed_width p,← AddCircle.coe_add]
  congr 1
  ring

theorem inside (u : EdgeAt g a k b) (p : 0 < speed g)
    (m : v ∈ Set.Ioo b (b+width g)) : k+flow v ∈ stripeSet g a := by
  have pw := width_pos p
  change evaluate g (k+flow v) - a ∈ halfArc
  rw [u.along p]
  exact ⟨(v-b)/(2*width g),⟨div_pos (sub_pos.mpr m.1) (by positivity),
    (div_lt_iff₀ (by positivity : 0 < 2*width g)).mpr (by linarith [m.2])⟩,rfl⟩

theorem gap (u : EdgeAt g a k b) (p : 0 < speed g)
    (m : v ∈ Set.Ioo (b+width g) (b+2*width g)) : k+flow v ∉ stripeSet g a := by
  have pw := width_pos p
  have z : 0 < 2*width g := by positivity
  let q := (v-b)/(2*width g)
  have t : q-1/2 ∈ Set.Ioo (0:ℝ) (1/2) := by
    refine ⟨sub_pos.mpr ((lt_div_iff₀ z).mpr (by linarith [m.1])),?_⟩
    exact sub_lt_iff_lt_add.mpr ((div_lt_iff₀ z).mpr (by linarith [m.2]))
  have d : ((q-1/2 : ℝ) : UnitAddCircle) ∈ halfArc := ⟨_,t,rfl⟩
  change evaluate g (k+flow v) - a ∉ halfArc
  rw [u.along p]
  have e := halfArc_disjoint d
  rw [← AddCircle.coe_add,sub_add_cancel] at e
  exact e

end EdgeAt
end Erdos197.Limits

end

/-! ## Stripe Fit -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter

variable {E : Set ℝ} {R : ℝ → ℝ} {a b w d r l u : ℝ}

theorem Labelled.apart (e : Labelled E R b d r) (p : 0 < d) (q : l < u)
    (g : Disjoint E (Set.Ioo l u)) :
    b+d ≤ l ∨ u ≤ b := by
  by_contra! a
  have n : (Set.Ioo (max b l) (min (b+d) u)).Nonempty :=
    Set.nonempty_Ioo.mpr (max_lt (lt_min (by linarith) a.2) (lt_min a.1 q))
  obtain ⟨t,h,f⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume n).ne' (ae_restrict_of_ae e)
  obtain ⟨bt,lt⟩ := max_lt_iff.mp h.1
  obtain ⟨tb,tu⟩ := lt_min_iff.mp h.2
  exact Set.disjoint_left.mp g (f ⟨bt,tb⟩).1 ⟨lt,tu⟩

theorem Stripe.within (h : Stripe E R r a w) (t : Tiling E R) :
    Labelled E R a w r := by
  filter_upwards [h.single t] with v e
  intro m
  have u : v ∈ part E (a-w) (a+2*w) := (Iff.of_eq e).mpr m
  exact ⟨u.1,h.order.fixed v u⟩

namespace Series
variable (h : Series E R b d)
include h

theorem max_gap (q : l < u) (g : Disjoint E (Set.Ioo l u)) : u-l ≤ d := by
  let j := ⌊(l-b)/(2*d)⌋
  have p : 0 < 2*d := mul_pos (by norm_num) h.pos
  have a : (j:ℝ)*(2*d) ≤ l-b := (le_div_iff₀ p).mp (Int.floor_le _)
  have v : l-b < ((j:ℝ)+1)*(2*d) := (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  obtain ⟨r,m⟩ := h.runs j
  obtain ⟨s,_,n⟩ := m.next h.tiling
  have x := (m.within h.tiling).apart h.pos q g
  have y := (n.within h.tiling).apart h.pos q g
  unfold atIndex at x y
  rcases x with x|x <;> rcases y with y|y <;> linarith

theorem fit (p : 0 < w) (g : Disjoint E (Set.Ioo (a-w) a))
    (v : Disjoint E (Set.Ioo (a+w) (a+2*w)))
    {t : ℝ} (c : t ∈ E) (m : t ∈ Set.Icc a (a+w)) :
    d = w ∧ ∃ j : ℤ, a = atIndex b d j := by
  have q := h.max_gap (by linarith : a-w < a) g
  obtain ⟨j,⟨l,u⟩,_⟩ := h.locate c
  obtain ⟨r,z⟩ := h.runs j
  have e := z.within h.tiling
  have b1 := e.apart h.pos (by linarith : a-w < a) g
  have b2 := e.apart h.pos (by linarith : a+w < a+2*w) v
  refine ⟨?_,j,?_⟩ <;> rcases b1 with x|x <;> rcases b2 with y|y <;> linarith [m.1,m.2]

end Series
end Erdos197.Limits.Line

end

/-! ## Edge Match -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]

def Chart (A : Set (Phases H)) (R : Phases H → ℝ) (g : H) (a : UnitAddCircle)
    (k : Phases H) : Prop :=
  ∃ b : ℝ, EdgeAt g a k b ∧ Series (core (traceSet A k)) (lineRank R k) b (width g)

variable {g h : H} {a c : UnitAddCircle} {A : Set (Phases H)} {R : Phases H → ℝ}
    {k : Phases H} {b : ℝ}

theorem Striped.charts [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} (s : Striped μ A R g a) (m : MeasurableSet A) :
    ∀ᵐ k ∂μ, Chart A R g a k := by
  obtain ⟨w,p,d,r⟩ := s.lines
  have e : width g = w := by rw [width,d]; field_simp
  filter_upwards [r] with k hk
  obtain ⟨v,t,u⟩ := hk
  rw [trace_inner m] at t
  refine ⟨v,?_,?_⟩
  · rwa [EdgeAt,e]
  rwa [e]

theorem Chart.at_edge (s : Chart A R g a k) (e : EdgeAt g a k b) :
    Series (core (traceSet A k)) (lineRank R k) b (width g) := by
  obtain ⟨v,m,h⟩ := s
  unfold EdgeAt at m e
  exact h.rebase (m.symm.trans e)

theorem Chart.match_edge (s : Chart A R h c k) (p : 0 < speed g)
    (e : EdgeAt g a k b) (u : Disjoint (core (traceSet A k)) (Set.Ioo (b-width g) b))
    (v : Disjoint (core (traceSet A k)) (Set.Ioo (b+width g) (b+2*width g)))
    (m : (0:ℝ) ∈ core (traceSet A k)) (z : (0:ℝ) ∈ Set.Icc b (b+width g)) :
    h = g ∧ c = a := by
  obtain ⟨y,r,d⟩ := s
  obtain ⟨eq,j,t⟩ := d.fit (width_pos p) u v m z
  obtain rfl := width_injective eq
  subst b
  exact ⟨rfl,(r.indexed p j).unique e⟩

end Erdos197.Limits

end

/-! ## Grid Point -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

abbrev Grid := {m : ℤ // m ∈ Set.Icc (-24:ℤ) 24}
instance gridFinite : Finite Grid := (Set.finite_Icc (-24:ℤ) 24).to_subtype

def gridPoint (w : ℝ) (m : Grid) := (m.val:ℝ)*w/4

theorem inner_point {w q : ℝ} (p : 0 < w) (l : -4*w ≤ q) (u : q ≤ 2*w) :
    ∃ m : Grid, q+w/4 < gridPoint w m ∧ gridPoint w m ≤ q+w/2 := by
  let j := ⌊4*q/w⌋
  have a : (j:ℝ)*w ≤ 4*q := (le_div_iff₀ p).mp (Int.floor_le _)
  have b : 4*q < ((j:ℝ)+1)*w := (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  have f : (-17:ℝ) < j := lt_of_mul_lt_mul_right (by linarith : -17*w < (j:ℝ)*w) p.le
  have g : (j:ℝ) ≤ 8 := le_of_mul_le_mul_right (by linarith : (j:ℝ)*w ≤ 8*w) p
  have f' : -17 < j := by exact_mod_cast f
  have g' : j ≤ 8 := by exact_mod_cast g
  refine ⟨⟨j+2,by rw [Set.mem_Icc]; omega⟩,?_⟩
  simp only [gridPoint]
  push_cast
  constructor <;> linarith

def movedEdge (w q c a : ℝ) := q + (a-c)*(2*w)

theorem point_in_stripe {w q c a t : ℝ} (pw : 0 < w)
    (e : |a-c| ≤ 1/16) (l : q+w/4 < t) (u : t ≤ q+w/2) :
    t ∈ Set.Ioo (movedEdge w q c a) (movedEdge w q c a+w) := by
  obtain ⟨s,d⟩ := abs_le.mp e
  unfold movedEdge
  exact ⟨by nlinarith,by nlinarith⟩

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a c q : ℝ} {k : Phases H}

theorem EdgeAt.move (e : EdgeAt g c k q) (p : 0 < speed g) (a : ℝ) :
    EdgeAt g a k (movedEdge (width g) q c a) := by
  have wp := width_pos p
  unfold EdgeAt at e ⊢
  rw [show -movedEdge (width g) q c a/(2*width g) = -q/(2*width g) - (a-c) by
    unfold movedEdge; field_simp; ring,AddCircle.coe_sub,AddCircle.coe_sub,← e]
  abel

end Erdos197.Limits

end

/-! ## Time Agreement -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {K : Type} [AddCommGroup K] [MeasurableSpace K]

def Agree (E : Set (ℝ × K)) (R : ℝ × K → ℝ) (t s : ℝ) (k : K) :=
  (t,k) ∈ E → (s,k) ∈ E → R (s,k) = R (t,k)

def Stable (E : Set (ℝ × K)) (R : ℝ × K → ℝ) (r t : ℝ) (k : K) :=
  ∀ᵐ s : ℝ, s ∈ band t r → Agree E R t s k

namespace TimeOrder
variable {E : Set (ℝ × K)} {R : ℝ × K → ℝ} (h : TimeOrder E R)
include h

theorem stable_meas (r : ℝ) : MeasurableSet {z : ℝ × K | Stable E R r z.1 z.2} := by
  have i : Measurable (fun w : (ℝ × K) × ℝ ↦ (w.2,w.1.2)) :=
    measurable_snd.prodMk measurable_fst.snd
  have m : MeasurableSet {w : (ℝ × K) × ℝ | w.2 ∈ band w.1.1 r →
      Agree E R w.1.1 w.2 w.1.2} := by
    simp only [mem_band]
    have q : Measurable (fun w : (ℝ × K) × ℝ ↦ |w.2-w.1.1|) :=
      continuous_abs.measurable.comp (measurable_snd.sub measurable_fst.fst)
    apply MeasurableSet.imp (measurableSet_lt q measurable_const)
    exact MeasurableSet.imp (measurable_fst h.meas) (MeasurableSet.imp (i h.meas)
      (measurableSet_eq_fun (h.rank.comp i) (h.rank.comp measurable_fst)))
  simp only [Stable,ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) m.compl) measurable_const

theorem stable (μ : Measure K) [SFinite μ] :
    ∀ᵐ t : ℝ, ∀ᵐ k ∂μ, ∃ r : ℚ, 0 < (r:ℝ) ∧ Stable E R r t k := by
  have m : MeasurableSet {z : ℝ × K | ∃ r : ℚ, 0 < (r:ℝ) ∧ Stable E R r z.1 z.2} := by
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro r
    by_cases p : 0 < (r:ℝ)
    · simp only [p,true_and]
      exact h.stable_meas _
    simp [p]
  apply (Measure.ae_ae_comm m).mpr
  apply Eventually.of_forall
  intro k
  have o := h.vertical k
  filter_upwards [(ae_restrict_iff' o.meas).mp o.locally] with t ht
  by_cases a : (t,k) ∈ E
  · obtain ⟨d,dp,e⟩ := ht a
    obtain ⟨r,p,q⟩ := exists_rat_btwn dp
    refine ⟨r,p,Eventually.of_forall fun s hs _ b ↦ e s b ?_⟩
    exact mem_band.mpr ((mem_band.mp hs).trans q)
  exact ⟨1,by norm_num,Eventually.of_forall fun _ _ u ↦ (a u).elim⟩

end TimeOrder
end Erdos197.Limits

end

/-! ## At Grid -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]

def AtGrid (A : Set (Phases H)) (g : H) (a : ℝ) (k : Phases H) :=
  ∀ m : Grid, k + flow (gridPoint (width g) m) ∈ stripeSet g a →
    gridPoint (width g) m ∈ core (traceSet A k)

variable {g : H} {a c q r : ℝ} {k : Phases H} {A : Set (Phases H)} {L : Phases H → ℝ}

theorem Striped.at_grid [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (s : Striped μ A L g a) (h : MeasurableSet A) : ∀ᵐ k ∂μ, AtGrid A g a k := by
  apply ae_all_iff.mpr
  intro m
  have u := (inner_ae (μ := μ) h).trans s.support
  filter_upwards [(measurePreserving_add_right μ (flow (gridPoint (width g) m))).quasiMeasurePreserving.ae u]
    with k hk
  rw [← trace_inner h]
  exact (Iff.of_eq hk).mpr

theorem AtGrid.sample (u : AtGrid A g a k) (p : 0 < speed g)
    (b : EdgeAt g c k q) (e : |a-c| ≤ 1/16) {m : Grid}
    (l : q+width g/4 < gridPoint (width g) m)
    (v : gridPoint (width g) m ≤ q+width g/2) :
    gridPoint (width g) m ∈ core (traceSet A k) :=
  u m ((b.move p a).inside p (point_in_stripe (width_pos p) e l v))

variable {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ} {t x d : ℝ}

def Matched (E : Set (ℝ × Phases H)) (R : ℝ × Phases H → ℝ) (g : H)
    (k : Phases H) (t x : ℝ) :=
  ∀ m : Grid, Agree E R t x (k+flow (gridPoint (width g) m))

theorem Matched.read (j : Matched E R g k t x)
    (u : AtGrid (row E t) g d k) (v : AtGrid (row E x) g a k)
    (p : 0 < speed g) (b : EdgeAt g c k q) (ed : |d-c| ≤ 1/16) (ea : |a-c| ≤ 1/16)
    {m : Grid} (l : q+width g/4 < gridPoint (width g) m)
    (z : gridPoint (width g) m ≤ q+width g/2)
    (stripe : Stripe (core (traceSet (row E x) k)) (lineRank (rowRank R x) k)
      r (movedEdge (width g) q c a) (width g)) :
    r = R (t,k+flow (gridPoint (width g) m)) := by
  have w := v.sample p b ea l z
  have i := point_in_stripe (width_pos p) ea l z
  have q' := width_pos p
  have eq := stripe.order.fixed _ ⟨w,by linarith [i.1],by linarith [i.2]⟩
  exact eq.symm.trans (j m (u.sample p b ed l z).1 w.1)

end Erdos197.Limits

end

/-! ## Grid Labels -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {t x z y a b c d q : ℝ} {g : H} {k : Phases H}

structure MatchLine (E : Set (ℝ × Phases H)) (R : ℝ × Phases H → ℝ)
    (g : H) (k : Phases H) (t x a : ℝ) : Prop where
  grid : AtGrid (row E x) g a k
  chart : Chart (row E x) (rowRank R x) g a k
  matched : Matched E R g k t x

def gridRank (R : ℝ × Phases H → ℝ) (t : ℝ) (k : Phases H) (g : H) (m : Grid) :=
  R (t,k+flow (gridPoint (width g) m))

def bandLabel (E : Set (ℝ × Phases H)) (R : ℝ × Phases H → ℝ)
    (k : Phases H) (x a w r : ℝ) :=
  Labelled (traceSet (row E x) k) (lineRank (rowRank R x) k) a w r

theorem MatchLine.labels (u : MatchLine E R g k t x a) (p : 0 < speed g)
    (s : AtGrid (row E t) g d k) (ed : |d-c| ≤ 1/16) (ea : |a-c| ≤ 1/16)
    (e : EdgeAt g c k q) {m n : Grid}
    (l : q+width g/4 < gridPoint (width g) m) (v : gridPoint (width g) m ≤ q+width g/2)
    (l' : q+2*width g+width g/4 < gridPoint (width g) n)
    (v' : gridPoint (width g) n ≤ q+2*width g+width g/2) :
    gridRank R t k g m ≠ gridRank R t k g n ∧
    bandLabel E R k x (movedEdge (width g) q c a) (width g) (gridRank R t k g m) ∧
    bandLabel E R k x (movedEdge (width g) q c a + 2*width g) (width g) (gridRank R t k g n) := by
  have h := u.chart.at_edge (e.move p a)
  obtain ⟨r,f⟩ := h.runs 0
  rw [show atIndex (movedEdge (width g) q c a) (width g) 0 =
    movedEdge (width g) q c a by simp [atIndex]] at f
  obtain ⟨r',ne,i⟩ := f.next h.tiling
  have r1 : r = gridRank R t k g m := u.matched.read s u.grid p e ed ea l v f
  have e' : EdgeAt g c k (q+2*width g) := by simpa [atIndex] using e.indexed p 1
  have r2 : r' = gridRank R t k g n := by
    apply u.matched.read s u.grid p e' ed ea l' v'
    rw [show movedEdge (width g) (q+2*width g) c a =
      movedEdge (width g) q c a + 2*width g by unfold movedEdge; ring]
    exact i
  rw [← r1,← r2]
  exact ⟨ne,f.labelled h.tiling,i.labelled h.tiling⟩

end Erdos197.Limits

end

/-! ## Label Link -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

namespace Line

def Link (X Z Y : Set ℝ) (R S T : ℝ → ℝ) :=
  ∀ u ∈ X, ∀ v ∈ Z, ∀ t ∈ Y, u+t = 2*v → Extreme (R u) (S v) (T t)

variable {X Z Y : Set ℝ} {R S T : ℝ → ℝ} (h : Link X Z Y R S T) {a b w r s : ℝ}

include h

theorem Link.force (p : 0 < w) (f : Labelled X R a w r) (g : Labelled Z S b w r)
    {t : ℝ} (ht : t ∈ Y) (m : t ∈ Set.Ioo (2*b-a-w) (2*b-a+2*w)) : T t = r := by
  let I := Set.Ioo (max a (2*b-t)) (min (a+w) (2*(b+w)-t))
  have n : I.Nonempty := Set.nonempty_Ioo.mpr (max_lt
    (lt_min (by linarith) (by linarith [m.2])) (lt_min (by linarith [m.1]) (by linarith)))
  obtain ⟨u,i,hu,hv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume n).ne' (ae_restrict_of_ae (f.and (at_mid g t)))
  obtain ⟨l,k⟩ := max_lt_iff.mp i.1
  obtain ⟨j,q⟩ := lt_min_iff.mp i.2
  obtain ⟨x,d⟩ := hu ⟨l,j⟩
  obtain ⟨z,e⟩ := hv ⟨by linarith,by linarith⟩
  have ext := h u x _ z t ht (by ring)
  rw [d,e] at ext
  exact ext.unique

theorem Link.gap (p : 0 < w) (d : r ≠ s) (f : Labelled X R a w r)
    (g : Labelled Z S b w r) (u : Labelled X R (a+2*w) w s) (v : Labelled Z S (b+2*w) w s) :
    Disjoint Y (Set.Ioo (2*b-a+w) (2*b-a+2*w)) := by
  apply Set.disjoint_left.mpr
  intro t ht m
  have i := h.force p f g ht ⟨by linarith [m.1],m.2⟩
  have j := h.force p u v ht ⟨by linarith [m.1],by linarith [m.2]⟩
  exact d (i.symm.trans j)

end Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}

theorem TimeOrder.link (h : TimeOrder E R) {x z y : ℝ} (eq : x+y = 2*z) (k : Phases H) :
    Line.Link (traceSet (row E x) k) (traceSet (row E z) k) (traceSet (row E y) k)
      (lineRank (rowRank R x) k) (lineRank (rowRank R z) k) (lineRank (rowRank R y) k) := by
  intro u a v b t c d
  apply h.extreme (x,k+flow u) a (z,k+flow v) b (y,k+flow t) c
  rw [two_smul]
  apply Prod.ext
  · change y = z+z-x
    linarith
  change k+flow t = k+flow v+(k+flow v)-(k+flow u)
  rw [show t = v+v-u by linarith,map_sub,map_add]
  abel

end Erdos197.Limits

end

/-! ## Grid Gap -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {t x z y a b c d q : ℝ} {g : H} {k : Phases H}

theorem MatchLine.gap (u : MatchLine E R g k t x a) (v : MatchLine E R g k t z b)
    (p : 0 < speed g) (s : AtGrid (row E t) g d k) (ed : |d-c| ≤ 1/16)
    (ea : |a-c| ≤ 1/16) (eb : |b-c| ≤ 1/16) (ec : c = 2*b-a)
    (e : EdgeAt g c k q) (l : -4*width g ≤ q) (h : q ≤ 0)
    (link : Link (traceSet (row E x) k) (traceSet (row E z) k) (traceSet (row E y) k)
      (lineRank (rowRank R x) k) (lineRank (rowRank R z) k) (lineRank (rowRank R y) k)) :
    Disjoint (traceSet (row E y) k) (Set.Ioo (q+width g) (q+2*width g)) := by
  have pw := width_pos p
  obtain ⟨m,lm,vm⟩ := inner_point pw l (by linarith)
  obtain ⟨n,ln,vn⟩ := inner_point pw (q := q+2*width g) (by linarith) (by linarith)
  obtain ⟨ne,f,j⟩ := u.labels p s ed ea e lm vm ln vn
  obtain ⟨_,r,i⟩ := v.labels p s ed eb e lm vm ln vn
  have out := link.gap (a := movedEdge (width g) q c a) (b := movedEdge (width g) q c b)
    pw ne f r j i
  rw [show 2*movedEdge (width g) q c b-movedEdge (width g) q c a = q by
    unfold movedEdge; rw [ec]; ring] at out
  exact out

end Erdos197.Limits

end

/-! ## Near Edge -/

noncomputable section
namespace Erdos197.Limits

theorem circle_lift (a : UnitAddCircle) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ (u : UnitAddCircle) = a := by
  let v := AddCircle.equivIco (1:ℝ) 0 a
  exact ⟨v.val,v.property.1,by simpa using v.property.2,AddCircle.coe_equivIco⟩

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H] {g : H}

theorem near_edge (p : 0 < speed g) (a : UnitAddCircle) (k : Phases H) :
    ∃ q : ℝ, EdgeAt g a k q ∧ -(2*width g) < q ∧ q ≤ 0 := by
  obtain ⟨v,l,u,e⟩ := circle_lift (evaluate g k - a)
  have d := width_pos p
  refine ⟨-v*(2*width g),?_,by nlinarith,by nlinarith⟩
  unfold EdgeAt
  rw [← e,neg_mul,neg_neg,mul_div_cancel_right₀ _ (by positivity)]

end Erdos197.Limits

end

/-! ## Grid Prediction -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {t x z y a b c d q : ℝ} {g : H} {k : Phases H}
    [MeasurableSpace (Phases H)]

theorem TimeOrder.predict (h : TimeOrder E R) (eq : x+y = 2*z)
    (u : MatchLine E R g k t x a) (v : MatchLine E R g k t z b)
    (p : 0 < speed g) (s : AtGrid (row E t) g d k) (ed : |d-c| ≤ 1/16)
    (ea : |a-c| ≤ 1/16) (eb : |b-c| ≤ 1/16) (ec : c = 2*b-a)
    {g' : H} {a' : UnitAddCircle}
    (act : Chart (row E y) (rowRank R y) g' a' k)
    (m : (0:ℝ) ∈ core (traceSet (row E y) k)) :
    g' = g ∧ a' = (c : UnitAddCircle) := by
  obtain ⟨q,e,l,r⟩ := near_edge p c k
  have pw := width_pos p
  have link := h.link eq k
  have gap := u.gap v p s ed ea eb ec e (by linarith) r link
  have e' : EdgeAt g c k (q-2*width g) := by
    convert! e.indexed p (-1) using 1
    unfold atIndex
    push_cast
    ring
  have prev := u.gap v p s ed ea eb ec e' (by linarith) (by linarith) link
  rw [sub_add_cancel,show q-2*width g+width g = q-width g by ring] at prev
  have b0 : 0 ≤ q+width g := by
    by_contra! a
    exact Set.disjoint_left.mp gap m.1 ⟨a,by linarith⟩
  exact act.match_edge p e (prev.mono_left (fun _ hx ↦ hx.1))
    (gap.mono_left (fun _ hx ↦ hx.1)) m ⟨r,b0⟩

end Erdos197.Limits

end

/-! ## Phase Distance -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology

theorem sdiff_triangle {K : Type} [MeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    (A B C : Set K) :
    μ.real (A \ C) ≤ μ.real (A \ B) + μ.real (B \ C) := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro k hk
  by_cases b : k ∈ B
  · exact .inr ⟨b,hk.2⟩
  exact .inl ⟨hk.1,b⟩

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    (μ : Measure (Phases H)) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

theorem distance_continuous {g : H} (p : 0 < speed g) (E : Set (Phases H)) :
    Continuous (fun a : ℝ ↦ μ.real (E \ stripeSet g a)) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Phases H) :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  rw [continuous_iff_continuousAt]
  intro a
  let A := stripeSet g a
  have m : MeasurableSet A := (stripe_open g a).measurableSet
  let f (b : ℝ) := flow (H := H) ((a-b)/speed g)
  have ft : Tendsto f (𝓝 a) (𝓝 0) := by
    have h : Continuous f := flow_continuous.comp (show Continuous (fun b : ℝ ↦ (a-b)/speed g) by fun_prop)
    simpa only [show f a = 0 by simp [f]] using h.tendsto a
  have e (b : ℝ) (k : Phases H) : k ∈ stripeSet g b ↔ f b + k ∈ A := by
    change evaluate g k - (b : UnitAddCircle) ∈ halfArc ↔
      evaluate g (flow ((a-b)/speed g) + k) - (a : UnitAddCircle) ∈ halfArc
    rw [map_add,eval_flow,mul_div_cancel₀ _ p.ne',AddCircle.coe_sub,
      show (a : UnitAddCircle) - b + evaluate g k - a = evaluate g k - b by abel]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have near {C : Set (Phases H)} (mc : MeasurableSet C) :
      ∀ᶠ b in 𝓝 a, μ.real {k | k ∈ C ∧ f b + k ∉ C} ≤ ε/2 := by
    filter_upwards [ft.eventually (small_shift mc (measure_ne_top μ C) (half_pos ep))] with b hb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (half_pos ep).le)
  filter_upwards [near m,near m.compl] with b hb hc
  have left : μ.real (A \ stripeSet g b) ≤ ε/2 := by
    refine (measureReal_mono ?_).trans hb
    exact fun k hk ↦ ⟨hk.1,fun v ↦ hk.2 ((e b k).mpr v)⟩
  have right : μ.real (stripeSet g b \ A) ≤ ε/2 := by
    refine (measureReal_mono ?_).trans hc
    exact fun k hk ↦ ⟨hk.2,fun v ↦ v ((e b k).mp hk.1)⟩
  rw [Real.dist_eq,abs_lt]
  change -ε < μ.real (E \ stripeSet g b) - μ.real (E \ A) ∧
    μ.real (E \ stripeSet g b) - μ.real (E \ A) < ε
  constructor <;> linarith [sdiff_triangle (μ := μ) E A (stripeSet g b),
    sdiff_triangle (μ := μ) E (stripeSet g b) A]

end Erdos197.Limits

end

/-! ## Fit Measurable -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology TopologicalSpace

theorem measurable_exact_fit {X : Type} [MeasurableSpace X] {D : X → ℝ → ℝ}
    (m : ∀ y, Measurable (fun x ↦ D x y)) (c : ∀ x, Continuous (D x))
    (p : ∀ x y, 0 ≤ D x y) {I : Set ℝ} (cp : IsCompact I) (ne : I.Nonempty) :
    MeasurableSet {x | ∃ y ∈ I, D x y = 0} := by
  let _ : Nonempty I := ne.to_subtype
  obtain ⟨u,du⟩ := exists_dense_seq I
  let G (x : X) := ∀ q : ℚ, 0 < (q:ℝ) → ∃ n : ℕ, D x (u n).val < q
  have eq (x : X) : (∃ y ∈ I, D x y = 0) ↔ G x := by
    constructor
    · rintro ⟨y,hy,e⟩ q hq
      have op : IsOpen {v : I | D x v.val < q} :=
        isOpen_lt ((c x).comp continuous_subtype_val) continuous_const
      have mem : (⟨y,hy⟩ : I) ∈ {v : I | D x v.val < q} := e.trans_lt hq
      obtain ⟨n,hn⟩ := du.exists_mem_open op ⟨_,mem⟩
      exact ⟨n,hn⟩
    intro h
    obtain ⟨y,hy,a⟩ := cp.exists_isMinOn ne (c x).continuousOn
    refine ⟨y,hy,le_antisymm ?_ (p x y)⟩
    by_contra! b
    obtain ⟨q,l,r⟩ := exists_rat_btwn b
    obtain ⟨n,t⟩ := h q l
    exact (r.trans_le (a (u n).property)).not_ge t.le
  simp_rw [eq]
  have each (q : ℚ) : MeasurableSet {x | 0 < (q:ℝ) → ∃ n, D x (u n).val < q} := by
    by_cases b : 0 < (q:ℝ)
    · simp only [b,true_implies,Set.ofPred_exists]
      exact MeasurableSet.iUnion fun n ↦ measurableSet_lt (m _) measurable_const
    simp [b]
  simp only [G,Set.ofPred_forall] at each ⊢
  exact MeasurableSet.iInter each

end Erdos197.Limits

end

/-! ## Stripe Unique -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g h : H} {a c : UnitAddCircle} {A : Set (Phases H)} {R : Phases H → ℝ}
    {k : Phases H} {b t : ℝ}

theorem edge_inside (p : 0 < speed g) (hk : k ∈ stripeSet g a) :
    ∃ b : ℝ, EdgeAt g a k b ∧ (0:ℝ) ∈ Set.Icc b (b+width g) := by
  obtain ⟨v,⟨l,u⟩,e⟩ := hk
  have pw := width_pos p
  refine ⟨-v*(2*width g),?_,by nlinarith,by nlinarith⟩
  unfold EdgeAt
  change (v : UnitAddCircle) = _ at e
  rw [← e,neg_mul,neg_neg,mul_div_cancel_right₀ _ (by positivity)]

theorem EdgeAt.previous (e : EdgeAt g a k b) (p : 0 < speed g)
    (m : t ∈ Set.Ioo (b-width g) b) : k+flow t ∉ stripeSet g a := by
  apply (e.indexed p (-1)).gap p
  unfold atIndex
  push_cast
  exact ⟨by linarith [m.1],by linarith [m.2]⟩

theorem Chart.exclude (s : Chart A R h c k)
    (sub : ∀ᵐ x : ℝ, k+flow x ∈ A → k+flow x ∈ stripeSet g a)
    {l u : ℝ} (d : ∀ x ∈ Set.Ioo l u, k+flow x ∉ stripeSet g a) :
    Disjoint (core (traceSet A k)) (Set.Ioo l u) := by
  obtain ⟨b,_,r⟩ := s
  apply Set.disjoint_left.mpr
  intro x hx tx
  have ne := r.tiling.right x hx u tx.2
  obtain ⟨y,⟨hy,iy⟩,j⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ne
    (ae_restrict_of_ae sub)
  exact d y ⟨tx.1.trans iy.1,iy.2⟩ (j hy.1)

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
  {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem Striped.identify (s : Striped μ A R h c) (m : MeasurableSet A) (n : μ A ≠ 0)
    (p : 0 < speed g) (d : μ (A \ stripeSet g a) = 0) : h = g ∧ c = a := by
  have ae : ∀ᵐ k ∂μ, k ∈ A → k ∈ stripeSet g a := ae_le_set.mpr d
  have t := flow_ae (P := fun k ↦ k ∈ A → k ∈ stripeSet g a)
    (MeasurableSet.imp m (stripe_open g a).measurableSet) ae
  obtain ⟨k,hk,i,j,f,y⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae n
    (ae_restrict_of_ae (ae.and (t.and ((s.charts m).and (inner_ae (μ := μ) m)))))
  have u : (0:ℝ) ∈ core (traceSet A k) := (Iff.of_eq y).mpr hk
  obtain ⟨b,e,w⟩ := edge_inside p (i hk)
  exact f.match_edge p e (f.exclude j (fun _ ↦ e.previous p))
    (f.exclude j (fun _ ↦ e.gap p)) u w

end Erdos197.Limits

end

/-! ## Stripe Cell -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ} {g : H}

def inCell (μ : Measure (Phases H)) (E : Set (ℝ × Phases H)) (g : H) (a b : ℝ) :=
  {t : ℝ | ∃ y ∈ Set.Icc a b, μ.real (row E t \ stripeSet g y) = 0}

theorem cell_meas (m : MeasurableSet E) (p : 0 < speed g) {a b : ℝ} (ab : a ≤ b) :
    MeasurableSet (inCell μ E g a b) := by
  let D (t y : ℝ) := μ.real (row E t \ stripeSet g y)
  apply measurable_exact_fit (D := D) _ (fun t ↦ distance_continuous μ p (row E t))
    (fun _ _ ↦ measureReal_nonneg) isCompact_Icc (Set.nonempty_Icc.mpr ab)
  intro y
  exact (measurable_measure_prodMk_left (ν := μ)
    (m.diff (measurable_snd (stripe_open g y).measurableSet))).ennreal_toReal

def HasStripe (μ : Measure (Phases H)) (E : Set (ℝ × Phases H)) (R : ℝ × Phases H → ℝ)
    (t : ℝ) :=
  μ.real (row E t) = 1/2 ∧ ∃ h c, Striped μ (row E t) (rowRank R t) h c

theorem HasStripe.read {a b t : ℝ} (v : HasStripe μ E R t) (m : MeasurableSet E)
    (p : 0 < speed g) (u : t ∈ inCell μ E g a b) :
    ∃ y ∈ Set.Icc a b, Striped μ (row E t) (rowRank R t) g y := by
  obtain ⟨y,hy,d⟩ := u
  obtain ⟨e,h,c,w⟩ := v
  have ne : μ (row E t) ≠ 0 := by
    intro z
    rw [measureReal_def,z,ENNReal.toReal_zero] at e
    norm_num at e
  obtain ⟨rfl,rfl⟩ := w.identify (measurable_prodMk_left m) ne p
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp d)
  exact ⟨y,hy,w⟩

end Erdos197.Limits

end

/-! ## Uniform Rank -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {K : Type} [AddCommGroup K] [MeasurableSpace K]
    {E : Set (ℝ × K)} {R : ℝ × K → ℝ}

omit [AddCommGroup K] [MeasurableSpace K] in
theorem Stable.shrink {t r s : ℝ} {k : K} (h : Stable E R r t k) (le : s ≤ r) :
    Stable E R s t k := by
  filter_upwards [h] with x hx
  exact fun v ↦ hx (mem_band.mpr ((mem_band.mp v).trans_le le))

theorem TimeOrder.uniform {ι : Type} [Finite ι] (h : TimeOrder E R)
    {μ : Measure K} [IsProbabilityMeasure μ] [MeasurableAdd₂ K] [μ.IsAddLeftInvariant]
    {t : ℝ} (good : ∀ᵐ k ∂μ, ∃ r : ℚ, 0 < (r:ℝ) ∧ Stable E R r t k) (a : ι → K) :
    ∃ d : ℝ, 0 < d ∧ ∃ B : Set K, MeasurableSet B ∧ 1/2 < μ.real B ∧
      ∀ᵐ s : ℝ, s ∈ band t d → ∀ᵐ k ∂μ, k ∈ B → ∀ i, Agree E R t s (k+a i) := by
  let D (n : ℕ) := 1/((n:ℝ)+1)
  let A (n : ℕ) := {k | ∀ i, Stable E R (D n) t (k+a i)}
  have m (n) : MeasurableSet (A n) := by
    simp only [A,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      (measurable_const.prodMk (measurable_add_const _)) (h.stable_meas (D n))
  have inc : Monotone A := by
    intro n j nj k hk i
    exact (hk i).shrink (one_div_le_one_div_of_le (by positivity)
      (add_le_add (by exact_mod_cast nj) le_rfl))
  have all : (⋃ n, A n) =ᵐ[μ] Set.univ := by
    have lim : Tendsto D atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ae_all_iff.mpr (fun i ↦
      (measurePreserving_add_right μ (a i)).quasiMeasurePreserving.ae good)] with k hk
    have u (i : ι) : ∀ᶠ n : ℕ in atTop, Stable E R (D n) t (k+a i) := by
      obtain ⟨r,p,v⟩ := hk i
      exact (lim.eventually (gt_mem_nhds p)).mono fun _ e ↦ v.shrink e.le
    obtain ⟨n,hn⟩ := (eventually_all.mpr u).exists
    exact propext (iff_of_true (show k ∈ ⋃ n, A n from Set.mem_iUnion.mpr ⟨n,hn⟩) (Set.mem_univ k))
  have cv := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, A n))).comp
    (tendsto_measure_iUnion_atTop inc)
  rw [measure_congr all,measure_univ,ENNReal.toReal_one] at cv
  obtain ⟨n,hb⟩ := (cv.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).exists
  refine ⟨D n,by unfold D; positivity,A n,m n,hb,?_⟩
  have each (i : ι) : ∀ᵐ s : ℝ, ∀ᵐ k ∂μ,
      k ∈ A n → s ∈ band t (D n) → Agree E R t s (k+a i) := by
    have j : Measurable (fun w : ℝ × K ↦ (w.1,w.2+a i)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    have b : Measurable (fun w : ℝ × K ↦ (t,w.2+a i)) :=
      measurable_const.prodMk (measurable_snd.add measurable_const)
    have mm : MeasurableSet {w : ℝ × K | w.2 ∈ A n → w.1 ∈ band t (D n) →
        Agree E R t w.1 (w.2+a i)} :=
      MeasurableSet.imp (measurable_snd (m n)) (MeasurableSet.imp (measurable_fst measurableSet_Ioo)
        (MeasurableSet.imp (b h.meas) (MeasurableSet.imp (j h.meas)
          (measurableSet_eq_fun (h.rank.comp j) (h.rank.comp b)))))
    apply (Measure.ae_ae_comm mm).mpr
    refine Eventually.of_forall fun k ↦ ?_
    by_cases v : k ∈ A n
    · exact (v i).mono fun _ e _ ↦ e
    exact Eventually.of_forall fun _ y ↦ (v y).elim
  filter_upwards [ae_all_iff.mpr each] with s hs
  intro w
  filter_upwards [ae_all_iff.mpr hs] with k hk
  exact fun b i ↦ hk i b w

end Erdos197.Limits

end

/-! ## Time Seed -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}

structure Seed (μ : Measure (Phases H)) (E : Set (ℝ × Phases H)) (R : ℝ × Phases H → ℝ)
    (t : ℝ) (g : H) (d : ℝ) (B : Set (Phases H)) (δ : ℝ) : Prop where
  pos : 0 < t
  size : 0 < δ
  small : δ ≤ t
  measurable : MeasurableSet B
  big : 1/2 < μ.real B
  stripe : Striped μ (row E t) (rowRank R t) g d
  agree : ∀ᵐ x : ℝ, x ∈ band t δ → ∀ᵐ k ∂μ, k ∈ B → Matched E R g k t x

theorem TimeOrder.seed (h : TimeOrder E R)
    (rows : ∀ᵐ t : ℝ, 0 < t → HasStripe μ E R t) :
    ∃ t g d B δ l, Seed μ E R t g d B δ ∧ d ∈ Set.Icc l (l+1/1000) ∧
      t ∈ core (inCell μ E g l (l+1/1000)) := by
  have all (g : H) (q : ℚ) : ∀ᵐ t : ℝ, 0 < speed g →
      t ∈ inCell μ E g q (q+1/1000) → t ∈ core (inCell μ E g q (q+1/1000)) := by
    by_cases p : 0 < speed g
    · filter_upwards [core_ae (cell_meas (μ := μ) h.meas p
        (show (q:ℝ) ≤ q+1/1000 by linarith))] with t e
      exact fun _ ↦ (Iff.of_eq e).mpr
    exact Eventually.of_forall fun _ u ↦ (p u).elim
  have full := ae_all_iff.mpr (fun g ↦ ae_all_iff.mpr (all g))
  obtain ⟨t,pt,a,b,w⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioi.measure_pos volume (show (Set.Ioi (0:ℝ)).Nonempty from Set.nonempty_Ioi)).ne'
    (ae_restrict_of_ae (rows.and (full.and (h.stable μ))))
  obtain ⟨_,g,c,z⟩ := a pt
  obtain ⟨d,_,_,rfl⟩ := circle_lift c
  obtain ⟨q,u,v⟩ := exists_rat_btwn (show d-1/1000 < d by linarith)
  obtain ⟨δ,dp,B,m,p,i⟩ := h.uniform w
    (fun j : Grid ↦ flow (gridPoint (width g) j))
  have tp : 0 < t := pt
  refine ⟨t,g,d,B,min t δ,q,⟨tp,lt_min tp dp,min_le_left _ _,m,p,z,?_⟩,⟨v.le,by linarith⟩,
    b g q z.pos ⟨d,⟨v.le,by linarith⟩,?_⟩⟩
  · filter_upwards [i] with x hx
    exact fun y ↦ hx (mem_band.mpr ((mem_band.mp y).trans_le (min_le_right t δ)))
  rw [measureReal_def,ae_le_set.mp (show row E t ≤ᵐ[μ] stripeSet g d from z.support.le),ENNReal.toReal_zero]

end Erdos197.Limits

end

/-! ## Seed Predict -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {t d δ x z y a b c : ℝ} {g : H} {B : Set (Phases H)}
    (s : Seed μ E R t g d B δ) (h : TimeOrder E R)

def Compared (μ : Measure (Phases H)) (E : Set (ℝ × Phases H)) (R : ℝ × Phases H → ℝ)
    (g : H) (B : Set (Phases H)) (t x : ℝ) :=
  ∀ᵐ k ∂μ, k ∈ B → Matched E R g k t x

namespace Seed
include h

theorem compare_row (u : Striped μ (row E x) (rowRank R x) g a)
    (v : Compared μ E R g B t x) :
    ∀ᵐ k ∂μ, k ∈ B → MatchLine E R g k t x a := by
  have m := (h.horizontal x).meas
  filter_upwards [u.at_grid m,u.charts m,v] with k j i f
  exact fun g' ↦ ⟨j,i,f g'⟩

include s in
theorem predict (ax : Striped μ (row E x) (rowRank R x) g a)
    (bz : Striped μ (row E z) (rowRank R z) g b)
    (u : Compared μ E R g B t x) (v : Compared μ E R g B t z)
    (act : HasStripe μ E R y) (eq : x+y = 2*z)
    (ed : |d-c| ≤ 1/16) (ea : |a-c| ≤ 1/16) (eb : |b-c| ≤ 1/16)
    (ec : c = 2*b-a) : Striped μ (row E y) (rowRank R y) g c := by
  obtain ⟨mass,g',a',cert⟩ := act
  have my := (h.horizontal y).meas
  have ne : μ (B ∩ row E y) ≠ 0 := by
    intro n
    have m := measureReal_inter_add_sdiff (μ := μ) (s := B) my
    rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr n,zero_add] at m
    have b' : μ.real (B \ row E y) ≤ μ.real (row E y)ᶜ :=
      measureReal_mono (fun _ w ↦ w.2)
    rw [m,measureReal_compl my,probReal_univ,mass] at b'
    linarith [s.big]
  have full := (compare_row h ax u).and ((compare_row h bz v).and
    ((s.stripe.at_grid (h.horizontal t).meas).and
      ((cert.charts my).and (inner_ae (μ := μ) my))))
  obtain ⟨k,⟨j,f⟩,mx,mz,r,cy,i⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ne
    (ae_restrict_of_ae full)
  have zero : (0:ℝ) ∈ core (traceSet (row E y) k) := (Iff.of_eq i).mpr f
  obtain ⟨rfl,rfl⟩ := h.predict eq (mx j) (mz j) s.stripe.pos r ed ea eb ec cy zero
  exact cert

end Seed
end Erdos197.Limits

end

/-! ## Core Near -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter

theorem core_near {V : Set ℝ} (m : MeasurableSet V) {t : ℝ} (ht : t ∈ core V)
    {b : ℝ} (p : 0 < b) {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, x ∈ band t b → x ∈ V → P x) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧ ∀ y ∈ band t r, ∃ x, P x ∧ P ((y+x)/2) := by
  obtain ⟨r,q,s,d⟩ := small_core ht p
  obtain ⟨N,sub,n,z⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let B := band t (16*r) \ V
  have mb : MeasurableSet B := measurableSet_Ioo.diff m
  have fb : volume B ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset (band_fin _ _)
  have fn : volume N ≠ ⊤ := z.trans_ne ENNReal.zero_ne_top
  have thin : volume.real (B ∪ N) ≤ r/2 := by
    have u : volume.real B ≤ r/100000000 := d
    apply (measureReal_union_le _ _).trans
    rw [(measureReal_eq_zero_iff fn).mpr z]
    linarith
  have mem {x : ℝ} (u : x ∈ band t r) (a : x ∉ B ∪ N) : P x := by
    have f : x ∈ V := by
      by_contra ne
      exact a (.inl ⟨⟨by linarith [u.1],by linarith [u.2]⟩,ne⟩)
    by_contra np
    exact a (.inr (sub (fun g ↦ np (g (mem_band.mpr ((mem_band.mp u).trans s)) f))))
  refine ⟨r,q,s,?_⟩
  intro y hy
  obtain ⟨x,u,l,v,a⟩ := mid_pair (mb.union n) (measure_union_ne_top fb fn) q thin hy
  exact ⟨x,mem u l,mem v a⟩

end Erdos197.Limits.Line

end

/-! ## Seed Band -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {t d δ x z y a b c : ℝ} {g : H} {B : Set (Phases H)}
    (s : Seed μ E R t g d B δ) (h : TimeOrder E R)
    {l : ℝ}

namespace Seed
include s h

theorem extrapolate (ax : Striped μ (row E x) (rowRank R x) g a)
    (bz : Striped μ (row E z) (rowRank R z) g b)
    (u : Compared μ E R g B t x) (v : Compared μ E R g B t z)
    (act : HasStripe μ E R y) (eq : x+y = 2*z)
    (md : d ∈ Set.Icc l (l+1/1000))
    (ma : a ∈ Set.Icc (l-1/1000) (l+2/1000))
    (mb : b ∈ Set.Icc (l-1/1000) (l+2/1000)) :
    Striped μ (row E y) (rowRank R y) g ((2*b-a : ℝ) : UnitAddCircle) := by
  obtain ⟨_,_⟩ := md
  obtain ⟨_,_⟩ := ma
  obtain ⟨_,_⟩ := mb
  apply s.predict h ax bz u v act eq _ _ _ rfl <;> rw [abs_le] <;> constructor <;> linarith

theorem fill (rows : ∀ᵐ x : ℝ, 0 < x → HasStripe μ E R x)
    (md : d ∈ Set.Icc l (l+1/1000)) (i : t ∈ core (inCell μ E g l (l+1/1000))) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ y ∈ band t r, HasStripe μ E R y →
      ∃ c ∈ Set.Icc (l-1/1000) (l+2/1000), Striped μ (row E y) (rowRank R y) g c := by
  let P (x : ℝ) := Compared μ E R g B t x ∧ ∃ a ∈ Set.Icc l (l+1/1000),
    Striped μ (row E x) (rowRank R x) g a
  have m := cell_meas (μ := μ) h.meas s.stripe.pos (show l ≤ l+1/1000 by linarith)
  have full : ∀ᵐ x : ℝ, x ∈ band t δ → x ∈ inCell μ E g l (l+1/1000) → P x := by
    filter_upwards [s.agree,rows] with x w v
    intro e j
    exact ⟨w e,(v (by linarith [e.1,s.small])).read h.meas s.stripe.pos j⟩
  obtain ⟨r,p,q,y⟩ := core_near m i s.size full
  refine ⟨r,p,q,?_⟩
  intro z hz act
  obtain ⟨x,⟨u,a,⟨al,au⟩,ax⟩,v,b,⟨bl,bu⟩,bz⟩ := y z hz
  exact ⟨2*b-a,⟨by linarith,by linarith⟩,s.extrapolate h ax bz u v act (by ring) md
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩⟩

end Seed
end Erdos197.Limits

end

/-! ## Midpoint Dense -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

structure MidpointData (l u : ℝ) (P : ℝ → Prop) (f : ℝ → ℝ) : Prop where
  pos : l < u
  sub : ∀ x, P x → x ∈ Set.Ioo l u
  full : ∀ᵐ x : ℝ, x ∈ Set.Ioo l u → P x
  mid : ∀ x y, P x → P y → P ((x+y)/2) → f x+f y = 2*f ((x+y)/2)

namespace MidpointData
variable {l u : ℝ} {P : ℝ → Prop} {f : ℝ → ℝ} (h : MidpointData l u P f)
include h

theorem parallelogram {x y z w : ℝ} (a : P x) (b : P y) (c : P z) (d : P w)
    (eq : x+y = z+w) : f x+f y = f z+f w := by
  obtain ⟨v,i,m,n,o,p,w1,w2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr h.pos)).ne'
    (ae_restrict_of_ae (h.full.and ((at_mid h.full x).and ((at_mid h.full y).and
      ((at_mid h.full z).and ((at_mid h.full w).and (at_mid h.full ((x+y)/2))))))))
  obtain ⟨mv,ax,by',cz,dw,e⟩ := (show P v ∧ P ((x+v)/2) ∧ P ((y+v)/2) ∧ P ((z+v)/2) ∧
      P ((w+v)/2) ∧ P (((x+y)/2+v)/2) from by
    obtain ⟨xl,xu⟩ := h.sub _ a
    obtain ⟨yl,yu⟩ := h.sub _ b
    obtain ⟨zl,zu⟩ := h.sub _ c
    obtain ⟨wl,wu⟩ := h.sub _ d
    obtain ⟨vl,vu⟩ := i
    exact ⟨m ⟨vl,vu⟩,n ⟨by linarith,by linarith⟩,o ⟨by linarith,by linarith⟩,
      p ⟨by linarith,by linarith⟩,w1 ⟨by linarith,by linarith⟩,w2 ⟨by linarith,by linarith⟩⟩)
  have r : ((x+v)/2+(y+v)/2)/2 = ((x+y)/2+v)/2 := by ring
  have s : ((z+v)/2+(w+v)/2)/2 = ((x+y)/2+v)/2 := by linarith
  have g := h.mid _ _ ax by' (r.symm ▸ e)
  have j := h.mid _ _ cz dw (s.symm ▸ e)
  rw [r] at g
  rw [s] at j
  linarith [h.mid _ _ a mv ax,h.mid _ _ b mv by',h.mid _ _ c mv cz,h.mid _ _ d mv dw]

theorem shift {x y : ℝ} (a : x ∈ Set.Ioo l u) (b : y ∈ Set.Ioo l u) :
    ∃ t, P (x+t) ∧ P (x-t) ∧ P (y+t) ∧ P (y-t) := by
  let D := {v : ℝ | x+v ∈ Set.Ioo l u ∧ x-v ∈ Set.Ioo l u ∧
    y+v ∈ Set.Ioo l u ∧ y-v ∈ Set.Ioo l u}
  have op : IsOpen D :=
    (isOpen_Ioo.preimage (continuous_const.add continuous_id)).inter
      ((isOpen_Ioo.preimage (continuous_const.sub continuous_id)).inter
        ((isOpen_Ioo.preimage (continuous_const.add continuous_id)).inter
          (isOpen_Ioo.preimage (continuous_const.sub continuous_id))))
  have n : D.Nonempty := ⟨0,by simpa only [D,Set.mem_ofPred_eq,add_zero,sub_zero] using
    (show x ∈ Set.Ioo l u ∧ x ∈ Set.Ioo l u ∧ y ∈ Set.Ioo l u ∧ y ∈ Set.Ioo l u from ⟨a,a,b,b⟩)⟩
  have add (z : ℝ) := (measurePreserving_add_left volume z).quasiMeasurePreserving.ae h.full
  have sub (z : ℝ) := (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae h.full
  obtain ⟨t,⟨m,e,j,k⟩,q,r,s,w⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (op.measure_pos volume n).ne' (ae_restrict_of_ae ((add x).and ((sub x).and
      ((add y).and (sub y)))))
  exact ⟨t,q m,r e,s j,w k⟩

end MidpointData
end Erdos197.Limits

end

/-! ## Seed Lift -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {t d δ x z y a b c : ℝ} {g : H} {B : Set (Phases H)}
    (s : Seed μ E R t g d B δ) (h : TimeOrder E R)
    {l : ℝ}

namespace Seed
include s h

theorem real_mid (ax : Striped μ (row E x) (rowRank R x) g a)
    (bz : Striped μ (row E z) (rowRank R z) g b)
    (cy : Striped μ (row E y) (rowRank R y) g c)
    (u : Compared μ E R g B t x) (v : Compared μ E R g B t z)
    (act : HasStripe μ E R y) (eq : x+y = 2*z)
    (md : d ∈ Set.Icc l (l+1/1000))
    (ma : a ∈ Set.Icc (l-1/1000) (l+2/1000))
    (mb : b ∈ Set.Icc (l-1/1000) (l+2/1000))
    (mc : c ∈ Set.Icc (l-1/1000) (l+2/1000)) : a+c = 2*b := by
  have f := s.extrapolate h ax bz u v act eq md ma mb
  have ne : μ (row E y) ≠ 0 := by
    intro n
    have m := act.1
    rw [measureReal_def,n,ENNReal.toReal_zero] at m
    norm_num at m
  have e := (cy.identify (h.horizontal y).meas ne f.pos
    (ae_le_set.mp (show row E y ≤ᵐ[μ] stripeSet g ((2*b-a : ℝ) : UnitAddCircle)
      from f.support.le))).2
  obtain ⟨_,_⟩ := ma
  obtain ⟨_,_⟩ := mb
  obtain ⟨_,_⟩ := mc
  have q := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (show c ∈ Set.Ico (l-1/2) (l-1/2+1) from ⟨by linarith,by linarith⟩)
    (show 2*b-a ∈ Set.Ico (l-1/2) (l-1/2+1) from ⟨by linarith,by linarith⟩)).mp e
  linarith

theorem midpoint_data (rows : ∀ᵐ x : ℝ, 0 < x → HasStripe μ E R x)
    (md : d ∈ Set.Icc l (l+1/1000)) (i : t ∈ core (inCell μ E g l (l+1/1000))) :
    ∃ L U P f, 0 < L ∧ MidpointData L U P f ∧
      ∀ x, P x → f x ∈ Set.Icc (l-1/1000) (l+2/1000) ∧
        Striped μ (row E x) (rowRank R x) g (f x : ℝ) := by
  obtain ⟨r,p,q,w⟩ := s.fill h rows md i
  let P (x : ℝ) := x ∈ band t r ∧ HasStripe μ E R x ∧ Compared μ E R g B t x
  have choose_phase (x : ℝ) : ∃ a : ℝ, P x → a ∈ Set.Icc (l-1/1000) (l+2/1000) ∧
      Striped μ (row E x) (rowRank R x) g a := by
    by_cases px : P x
    · obtain ⟨a,e⟩ := w x px.1 px.2.1
      exact ⟨a,fun _ ↦ e⟩
    exact ⟨0,fun k ↦ (px k).elim⟩
  let f (x : ℝ) := (choose_phase x).choose
  have cert (x : ℝ) (px : P x) : f x ∈ Set.Icc (l-1/1000) (l+2/1000) ∧
      Striped μ (row E x) (rowRank R x) g (f x) := (choose_phase x).choose_spec px
  refine ⟨t-r,t+r,P,f,by linarith [s.small],⟨by linarith,fun _ j ↦ j.1,?_,?_⟩,cert⟩
  · filter_upwards [rows,s.agree] with x m a
    intro b
    exact ⟨b,m (by linarith [b.1,s.small]),a ⟨by linarith [b.1],by linarith [b.2]⟩⟩
  intro x y a b c
  exact s.real_mid h (cert _ a).2 (cert _ c).2 (cert _ b).2 a.2.2 c.2.2 b.2.1
    (by ring) md (cert _ a).1 (cert _ c).1 (cert _ b).1

end Seed
end Erdos197.Limits

end

/-! ## Midpoint Rigid -/

noncomputable section
namespace Erdos197.Limits

theorem zero_midpoint {l u : ℝ} {F : ℝ → ℝ} (a : F l = 0) (b : F u = 0)
    {C : ℝ} (bound : ∀ x ∈ Set.Icc l u, |F x| ≤ C)
    (mid : ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc l u, F x+F y = 2*F ((x+y)/2))
    {x : ℝ} (hx : x ∈ Set.Icc l u) : F x = 0 := by
  let S := {z : ℝ | ∃ y ∈ Set.Icc l u, z = |F y|}
  have ne : S.Nonempty := ⟨_,x,hx,rfl⟩
  have bd : BddAbove S := by
    refine ⟨C,?_⟩
    rintro _ ⟨y,p,rfl⟩
    exact bound y p
  have elem {y : ℝ} (p : y ∈ Set.Icc l u) : |F y| ≤ sSup S :=
    le_csSup bd (show |F y| ∈ S from ⟨y,p,rfl⟩)
  have h : l ≤ u := hx.1.trans hx.2
  have half : sSup S ≤ sSup S / 2 := by
    apply csSup_le ne
    rintro _ ⟨y,⟨p,q⟩,rfl⟩
    obtain ⟨z,i,e⟩ : ∃ z ∈ Set.Icc l u, F z = 2*F y := by
      rcases le_total (2*y) (l+u) with le|le
      · have w : 2*y-l ∈ Set.Icc l u := ⟨by linarith,by linarith⟩
        have r := mid l ⟨le_rfl,h⟩ _ w
        rw [a,zero_add,show (l+(2*y-l))/2 = y by ring] at r
        exact ⟨_,w,r⟩
      have w : 2*y-u ∈ Set.Icc l u := ⟨by linarith,by linarith⟩
      have r := mid u ⟨h,le_rfl⟩ _ w
      rw [b,zero_add,show (u+(2*y-u))/2 = y by ring] at r
      exact ⟨_,w,r⟩
    have m := elem i
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at m
    linarith
  exact abs_nonpos_iff.mp ((elem hx).trans (by linarith))

theorem affine_midpoint {l u lo hi : ℝ} {F : ℝ → ℝ} (p : l < u)
    (bound : ∀ x ∈ Set.Icc l u, F x ∈ Set.Icc lo hi)
    (mid : ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc l u, F x+F y = 2*F ((x+y)/2)) :
    ∃ a v : ℝ, ∀ x ∈ Set.Icc l u, F x = a+v*x := by
  let v := (F u-F l)/(u-l)
  let a := F l-v*l
  let G (x : ℝ) := F x-(a+v*x)
  have L : F l = a+v*l := by unfold a; ring
  have U : F u = a+v*u := by
    have e : v*(u-l) = F u-F l := div_mul_cancel₀ _ (by linarith)
    unfold a
    linarith
  have h : ∀ x ∈ Set.Icc l u, |G x| ≤ hi-lo := by
    rintro x ⟨r,s⟩
    obtain ⟨_,_⟩ := bound _ ⟨r,s⟩
    obtain ⟨_,_⟩ := bound l ⟨le_rfl,p.le⟩
    obtain ⟨_,_⟩ := bound u ⟨p.le,le_rfl⟩
    rw [abs_le]
    unfold G
    rcases le_total 0 v with t|t
    · constructor <;> linarith [mul_le_mul_of_nonneg_left r t,mul_le_mul_of_nonneg_left s t]
    constructor <;> linarith [mul_le_mul_of_nonpos_left r t,mul_le_mul_of_nonpos_left s t]
  have m : ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc l u, G x+G y = 2*G ((x+y)/2) := by
    intro x hx y hy
    unfold G
    linarith [mid x hx y hy]
  refine ⟨a,v,fun x hx ↦ sub_eq_zero.mp ?_⟩
  exact zero_midpoint (F := G) (l := l) (u := u) (sub_eq_zero.mpr L) (sub_eq_zero.mpr U) h m hx

end Erdos197.Limits

end

/-! ## Midpoint Lift -/

noncomputable section
namespace Erdos197.Limits.MidpointData
open MeasureTheory Filter

variable {l u lo hi : ℝ} {P : ℝ → Prop} {f : ℝ → ℝ} (h : MidpointData l u P f)
include h

theorem lift_pairs :
    ∃ F : ℝ → ℝ, ∀ x ∈ Set.Ioo l u, ∀ a b, P a → P b → a+b = 2*x →
      2*F x = f a+f b := by
  have exists_value (x : ℝ) : ∃ r : ℝ, x ∈ Set.Ioo l u → ∀ a b, P a → P b →
      a+b = 2*x → 2*r = f a+f b := by
    by_cases hx : x ∈ Set.Ioo l u
    · obtain ⟨t,p,q,_⟩ := h.shift hx hx
      refine ⟨(f (x+t)+f (x-t))/2,?_⟩
      intro _ a b pa pb eq
      linarith [h.parallelogram p q pa pb (by linarith)]
    exact ⟨0,fun m ↦ (hx m).elim⟩
  exact ⟨fun x ↦ (exists_value x).choose,fun x ↦ (exists_value x).choose_spec⟩

theorem extend (bd : ∀ x, P x → f x ∈ Set.Icc lo hi) :
    ∃ F : ℝ → ℝ, (∀ x, P x → f x = F x) ∧
      (∀ x ∈ Set.Ioo l u, F x ∈ Set.Icc lo hi) ∧
      ∀ x ∈ Set.Ioo l u, ∀ y ∈ Set.Ioo l u, F x+F y = 2*F ((x+y)/2) := by
  obtain ⟨F,g⟩ := h.lift_pairs
  refine ⟨F,?_,?_,?_⟩
  · intro x px
    linarith [g x (h.sub x px) x x px px (by ring)]
  · intro x hx
    obtain ⟨t,p,q,_⟩ := h.shift hx hx
    obtain ⟨_,_⟩ := bd _ p
    obtain ⟨_,_⟩ := bd _ q
    have m := g x hx _ _ p q (by ring)
    constructor <;> linarith
  intro x hx y hy
  obtain ⟨t,p,q,r,s⟩ := h.shift hx hy
  have i : (x+y)/2 ∈ Set.Ioo l u :=
    ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  linarith [g x hx _ _ p q (by ring),g y hy _ _ r s (by ring),
    g _ i _ _ p s (by ring),g _ i _ _ q r (by ring)]

end Erdos197.Limits.MidpointData

end

/-! ## Local Motion -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}

theorem TimeOrder.local_motion (h : TimeOrder E R)
    (rows : ∀ᵐ t : ℝ, 0 < t → HasStripe μ E R t) :
    ∃ g : H, 0 < speed g ∧ ∃ a v l u : ℝ, 0 < l ∧ l < u ∧
      ∀ᵐ t : ℝ, t ∈ Set.Ioo l u →
        Striped μ (row E t) (rowRank R t) g ((a+v*t : ℝ) : UnitAddCircle) := by
  obtain ⟨t,g,d,B,δ,q,s,md,i⟩ := h.seed rows
  obtain ⟨L,U,P,f,p,m,cert⟩ := s.midpoint_data h rows md i
  obtain ⟨F,w,b,r⟩ := m.extend (fun x k ↦ (cert x k).1)
  obtain ⟨l,x,y⟩ := exists_between m.pos
  obtain ⟨u,z,j⟩ := exists_between y
  have sub : Set.Icc l u ⊆ Set.Ioo L U := fun _ a ↦ ⟨x.trans_le a.1,a.2.trans_lt j⟩
  obtain ⟨a,v,k⟩ := affine_midpoint z (fun t e ↦ b t (sub e))
    (fun t e t' e' ↦ r t (sub e) t' (sub e'))
  refine ⟨g,s.stripe.pos,a,v,l,u,p.trans x,z,?_⟩
  filter_upwards [m.full] with x hx
  intro e
  have c := Set.Ioo_subset_Icc_self e
  have px := hx (sub c)
  rw [← k x c,← w x px]
  exact (cert x px).2

end Erdos197.Limits

end

/-! ## Constant Rows -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {K : Type} [AddCommGroup K] [MeasurableSpace K]
    {E : Set (ℝ × K)} {R : ℝ × K → ℝ} {A : Set K} {μ : Measure K} [SFinite μ]
    {I : Set ℝ} {t x : ℝ}

def Static (μ : Measure K) (E : Set (ℝ × K)) (I : Set ℝ) (A : Set K) :=
  ∀ᵐ t : ℝ, t ∈ I → row E t =ᵐ[μ] A

theorem TimeOrder.columns (h : TimeOrder E R) (m : MeasurableSet I) (n : MeasurableSet A)
    (s : Static μ E I A) :
    ∀ᵐ k ∂μ, k ∈ A → volume (I \ column E k) = 0 := by
  have a : MeasurableSet {p : ℝ × K | p.1 ∈ I → p.2 ∈ A → (p.1,p.2) ∈ E} :=
    MeasurableSet.imp (measurable_fst m) (MeasurableSet.imp (measurable_snd n) h.meas)
  have b : ∀ᵐ t : ℝ, ∀ᵐ k ∂μ, t ∈ I → k ∈ A → (t,k) ∈ E := by
    filter_upwards [s] with t w
    by_cases d : t ∈ I
    · filter_upwards [w d] with k e
      exact fun _ ↦ (Iff.of_eq e).mpr
    exact Eventually.of_forall fun _ g ↦ (d g).elim
  filter_upwards [(Measure.ae_ae_comm a).mp b] with k e
  intro j
  apply ae_le_set.mp
  filter_upwards [e] with t g
  exact fun v ↦ g v j

theorem TimeOrder.agree_of_static (h : TimeOrder E R) (op : IsOpen I) (ci : IsPreconnected I)
    (n : MeasurableSet A) (s : Static μ E I A)
    (i : t ∈ I) (j : x ∈ I) (a : row E t =ᵐ[μ] A) :
    ∀ᵐ k ∂μ, Agree E R t x k := by
  filter_upwards [h.columns op.measurableSet n s,a] with k d b
  intro u v
  exact (h.vertical k).full op ci (d ((Iff.of_eq b).mp u)) x v j t u i

end Erdos197.Limits

end

/-! ## Static Step -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {g : H} {a l u x y z : ℝ}

theorem TimeOrder.static_step (h : TimeOrder E R) (p : 0 < l)
    (s : ∀ᵐ t : ℝ, t ∈ Set.Ioo l u → Striped μ (row E t) (rowRank R t) g a)
    (i : x ∈ Set.Ioo l u) (j : z ∈ Set.Ioo l u) (eq : x+y = 2*z)
    (sx : Striped μ (row E x) (rowRank R x) g a)
    (sz : Striped μ (row E z) (rowRank R z) g a)
    (sy : HasStripe μ E R y) : Striped μ (row E y) (rowRank R y) g a := by
  have fixed : Static μ E (Set.Ioo l u) (stripeSet g a) := by
    filter_upwards [s] with t w
    exact fun u ↦ (w u).support
  have all (t : ℝ) (m : t ∈ Set.Ioo l u) : Compared μ E R g Set.univ x t := by
    have v := h.agree_of_static isOpen_Ioo isPreconnected_Ioo (stripe_open g a).measurableSet
      fixed i m sx.support
    have shift (n : Grid) := (measurePreserving_add_right μ (flow (gridPoint (width g) n))).quasiMeasurePreserving.ae v
    filter_upwards [ae_all_iff.mpr shift] with k w
    exact fun _ ↦ w
  let δ := min (x-l) (u-x)
  have d : 0 < δ := lt_min (sub_pos.mpr i.1) (sub_pos.mpr i.2)
  have m : δ ≤ x-l := min_le_left _ _
  have n : δ ≤ u-x := min_le_right _ _
  have b : Seed μ E R x g a Set.univ δ := by
    refine ⟨p.trans i.1,d,by linarith,MeasurableSet.univ,by rw [probReal_univ]; norm_num,sx,?_⟩
    exact Eventually.of_forall fun t ht ↦ all t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have le : |a-a| ≤ 1/16 := by norm_num
  exact b.predict h sx sz (all x i) (all z j) sy eq le le le (by ring)

end Erdos197.Limits

end

/-! ## Propagate Rows -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

theorem propagate_rows {P Q : ℝ → Prop} {l u : ℝ} (p : 0 < l) (q : l < u)
    (rows : ∀ᵐ t : ℝ, 0 < t → Q t) (s : ∀ᵐ t : ℝ, t ∈ Set.Ioo l u → P t)
    (step : ∀ v, l < v → (∀ᵐ t : ℝ, t ∈ Set.Ioo l v → P t) →
      ∀ x y : ℝ, x ∈ Set.Ioo l v → (y+x)/2 ∈ Set.Ioo l v →
        P x → P ((y+x)/2) → Q y → P y) :
    ∀ y, Q y → P y := by
  have grow {v : ℝ} (a : l < v) (b : ∀ᵐ t : ℝ, t ∈ Set.Ioo l v → P t)
      {y : ℝ} (c : 2*l-v < y) (d : y < 2*v-l) (e : Q y) : P y := by
    have r : max l (2*l-y) < min v (2*v-y) :=
      max_lt (lt_min a (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨x,⟨m,n⟩,i,j⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr r)).ne'
      (ae_restrict_of_ae (b.and (at_mid b y)))
    obtain ⟨xl,xl'⟩ := max_lt_iff.mp m
    obtain ⟨xu,xu'⟩ := lt_min_iff.mp n
    have t : (y+x)/2 ∈ Set.Ioo l v := ⟨by linarith,by linarith⟩
    exact step v a b x y ⟨xl,xu⟩ t (i ⟨xl,xu⟩) (j t) e
  let V (n : ℕ) := u+n*(u-l)
  have lo (n : ℕ) : u ≤ V n := le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr q.le))
  have all (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Set.Ioo l (V n) → P t := by
    induction n with
    | zero => simpa [V] using s
    | succ n ih =>
      have inc : V (n+1) = V n + (u-l) := by unfold V; push_cast; ring
      filter_upwards [rows] with y w
      intro hy
      exact grow (q.trans_le (lo n)) ih (by linarith [hy.1,lo n]) (by linarith [hy.2,lo n])
        (w (p.trans hy.1))
  intro y e
  obtain ⟨n,r⟩ := exists_nat_gt (max (2*l-y) (y+l) / (u-l))
  obtain ⟨a,b⟩ := max_lt_iff.mp ((div_lt_iff₀ (sub_pos.mpr q)).mp r)
  apply grow (q.trans_le (lo n)) (all n) _ _ e
  · unfold V
    linarith
  unfold V
  linarith

end Erdos197.Limits

end

/-! ## Stripe Shift -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {A : Set (Phases H)} {L : Phases H → ℝ} {g : H} {a : UnitAddCircle}

theorem Striped.translate (s : Striped μ A L g a) (j : Phases H) :
    Striped μ ((· + j) ⁻¹' A) (fun k ↦ L (k+j)) g (a-evaluate g j) := by
  obtain ⟨w,p,e,r⟩ := s.lines
  have m := (measurePreserving_add_right μ j).quasiMeasurePreserving
  refine ⟨s.pos,?_,w,p,e,?_⟩
  · filter_upwards [m.ae s.support] with k hk
    change (k+j ∈ A) = (evaluate g k - (a-evaluate g j) ∈ halfArc)
    change (k+j ∈ A) = (evaluate g (k+j) - a ∈ halfArc) at hk
    rw [hk,map_add,show evaluate g k + evaluate g j - a = evaluate g k - (a-evaluate g j) by abel]
  filter_upwards [m.ae r] with k hk
  obtain ⟨b,u,v⟩ := hk
  refine ⟨b,?_,?_⟩
  · have tr (k : Phases H) : traceSet ((· + j) ⁻¹' A) k = traceSet A (k+j) := by
      ext x
      simp only [traceSet,Set.mem_ofPred_eq,Set.mem_preimage,add_right_comm k (flow x) j]
    have t : traceSet (innerPhase ((· + j) ⁻¹' A)) k = traceSet (innerPhase A) (k+j) := by
      ext x
      change 0 ∈ core (traceSet ((· + j) ⁻¹' A) (k+flow x)) ↔
        0 ∈ core (traceSet A (k+j+flow x))
      rw [tr,add_right_comm k (flow x) j]
    have l : lineRank (fun z ↦ L (z+j)) k = lineRank L (k+j) := by
      funext x
      simp only [lineRank,add_right_comm k (flow x) j]
    rw [t,l]
    exact u
  change evaluate g (k+j) - a = _ at v
  rw [← v,map_add]
  abel

def shear (v : ℝ) (z : ℝ × Phases H) := (z.1,z.2+flow (v*z.1))

omit [MeasurableSpace (Phases H)] [BorelSpace (Phases H)] in
theorem shear_continuous (v : ℝ) : Continuous (shear (H := H) v) :=
  continuous_fst.prodMk (continuous_snd.add (flow_continuous.comp (continuous_const.mul continuous_fst)))

theorem TimeOrder.shear (h : TimeOrder E R) (v : ℝ) :
    TimeOrder (shear v ⁻¹' E) (R ∘ shear v) := by
  have m := (shear_continuous (H := H) v).measurable
  refine ⟨m h.meas,h.rank.comp m,fun x a ↦ h.pos (Limits.shear v x) a,?_⟩
  intro x hx z hz y hy eq
  apply h.extreme _ hx _ hz _ hy
  rw [eq,two_smul,two_smul]
  apply Prod.ext
  · rfl
  change z.2+z.2-x.2+flow (v*(z.1+z.1-x.1)) =
    z.2+flow (v*z.1)+(z.2+flow (v*z.1))-(x.2+flow (v*x.1))
  rw [mul_sub,mul_add,map_sub,map_add]
  abel

end Erdos197.Limits

end

/-! ## Shear Stripe -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {t a v : ℝ} {g : H}

theorem HasStripe.shear (s : HasStripe μ E R t) (m : MeasurableSet E) (v : ℝ) :
    HasStripe μ (shear v ⁻¹' E) (R ∘ shear v) t := by
  obtain ⟨e,g,c,r⟩ := s
  let j : Phases H := flow (v*t)
  refine ⟨?_,g,c-evaluate g j,r.translate j⟩
  have f : μ ((· + j) ⁻¹' row E t) = μ (row E t) :=
    (measurePreserving_add_right μ j).measure_preimage
      (show MeasurableSet (row E t) from measurable_prodMk_left m).nullMeasurableSet
  exact (congrArg ENNReal.toReal f).trans e

theorem Striped.follow (s : Striped μ (row E t) (rowRank R t) g ((a+v*t : ℝ) : UnitAddCircle)) :
    Striped μ (row (shear (v/speed g) ⁻¹' E) t) (rowRank (R ∘ shear (v/speed g)) t) g a := by
  have m := s.translate (flow (v/speed g*t))
  rw [eval_flow,← mul_assoc,mul_div_cancel₀ _ s.pos.ne',AddCircle.coe_add,add_sub_cancel_right] at m
  exact m

theorem Striped.unshift (s : Striped μ (row (shear v ⁻¹' E) t) (rowRank (R ∘ shear v) t) g a) :
    Striped μ (row E t) (rowRank R t) g ((a+speed g*(v*t) : ℝ) : UnitAddCircle) := by
  have m := s.translate (-flow (v*t))
  rw [map_neg,eval_flow,sub_neg_eq_add,← AddCircle.coe_add] at m
  have e : (· + -flow (v*t)) ⁻¹' row (shear v ⁻¹' E) t = row E t := by
    ext k
    change (t,k + -flow (v*t) + flow (v*t)) ∈ E ↔ (t,k) ∈ E
    rw [neg_add_cancel_right]
  have f : (fun k ↦ rowRank (R ∘ shear v) t (k + -flow (v*t))) = rowRank R t := by
    funext k
    change R (t,k + -flow (v*t) + flow (v*t)) = R (t,k)
    rw [neg_add_cancel_right]
  rwa [e,f] at m

end Erdos197.Limits

end

/-! ## Global Motion -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    {g : H} {a v : ℝ}

structure Motion (μ : Measure (Phases H)) (E : Set (ℝ × Phases H)) (R : ℝ × Phases H → ℝ)
    (g : H) (a v : ℝ) : Prop where
  pos : 0 < speed g
  fixed : ∀ᵐ t : ℝ, 0 < t →
    Striped μ (row (shear v ⁻¹' E) t) (rowRank (R ∘ shear v) t) g a

theorem TimeOrder.motion (h : TimeOrder E R)
    (rows : ∀ᵐ t : ℝ, 0 < t → HasStripe μ E R t) :
    ∃ g a v, Motion μ E R g a v := by
  obtain ⟨g,p,a,v,l,u,pl,lu,s⟩ := h.local_motion rows
  let d := v/speed g
  let A := Limits.shear d ⁻¹' E
  let L := R ∘ Limits.shear d
  have order : TimeOrder A L := h.shear d
  have r : ∀ᵐ t : ℝ, 0 < t → HasStripe μ A L t := by
    filter_upwards [rows] with t b
    exact fun pt ↦ (b pt).shear h.meas d
  have m : ∀ᵐ t : ℝ, t ∈ Set.Ioo l u → Striped μ (row A t) (rowRank L t) g a := by
    filter_upwards [s] with t b
    exact fun i ↦ (b i).follow
  have all := propagate_rows pl lu r m (fun _ _ b _ _ i j sx sz ↦
    order.static_step pl b i j (by ring) sx sz)
  refine ⟨g,a,d,p,?_⟩
  filter_upwards [r] with t b
  exact fun pt ↦ all t (b pt)

namespace Motion
variable (s : Motion μ E R g a v)
include s

omit [IsProbabilityMeasure μ] in
theorem moving :
    ∀ᵐ t : ℝ, 0 < t →
      Striped μ (row E t) (rowRank R t) g ((a+speed g*(v*t) : ℝ) : UnitAddCircle) := by
  filter_upwards [s.fixed] with t b
  exact fun pt ↦ (b pt).unshift

omit [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] [BorelSpace (Phases H)] in
theorem static : Static μ (shear v ⁻¹' E) (Set.Ioi 0) (stripeSet g a) := by
  filter_upwards [s.fixed] with t b
  exact fun pt ↦ (b pt).support

omit [IsProbabilityMeasure μ] in
theorem along (h : TimeOrder E R) :
    ∀ᵐ k ∂μ, k ∈ stripeSet g a →
      ∀ x : ℝ, (x,k+flow (v*x)) ∈ E → ∀ y : ℝ, (y,k+flow (v*y)) ∈ E →
        R (x,k+flow (v*x)) = R (y,k+flow (v*y)) := by
  have m := h.shear v
  filter_upwards [m.columns isOpen_Ioi.measurableSet (stripe_open g a).measurableSet s.static]
    with k b
  intro i x hx y hy
  exact (m.vertical k).full isOpen_Ioi isPreconnected_Ioi (b i)
    x hx (h.pos _ hx) y hy (h.pos _ hy)

end Motion
end Erdos197.Limits

end
