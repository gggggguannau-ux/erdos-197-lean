import CompactModel
import LineGeometry
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Instances.AddCircle.Real

/-! ## Exact Fold -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

structure ExactFold (E : Set ℝ) (l u a b : ℝ) : Prop extends Fold E l u a b where
  eq : 2*volume.real E = volume.real (trim l u a b)

theorem at_mid {P : ℝ → Prop} (h : ∀ᵐ t, P t) (x : ℝ) : ∀ᵐ t, P ((x+t)/2) := by
  apply ae_of_ae_map (f := fun t ↦ (x+t)/2) (by fun_prop)
  rw [half_map]
  exact ae_smul_measure h _

theorem at_twice {P : ℝ → Prop} (h : ∀ᵐ t, P t) (x : ℝ) : ∀ᵐ t, P (t+t-x) := by
  apply ae_of_ae_map (f := fun t ↦ t+t-x) (by fun_prop)
  rw [double_map_real]
  exact ae_smul_measure h _

namespace ExactFold
variable {E : Set ℝ} {l u a b : ℝ} (h : ExactFold E l u a b)
include h

theorem mass : 4*volume.real E = u-l + (b-a) := by
  have m := h.eq
  rw [trim,Real.volume_real_Ioo_of_le (by linarith [h.lo,h.hi,h.pos])] at m
  linarith

theorem alternate : ∀ᵐ x : ℝ, a < x → x < u →
    (x ∈ E ↔ (l+x)/2 ∉ E) := by
  have d : ∀ᵐ z : ℝ, z ∉ E ∩ half l E := by
    simp only [ae_iff,not_not]
    exact h.left
  filter_upwards [at_mid d l,at_mid (h.toFold.fill h.eq) l] with x dx tx
  intro ax xu
  have eq : (l+x)/2 + (l+x)/2 - l = x := by ring
  have e : (l+x)/2 ∈ half l E ↔ x ∈ E := by rw [half,Set.mem_preimage,eq]
  constructor
  · exact fun mem y ↦ dx ⟨y,e.mpr mem⟩
  intro no
  have m : (l+x)/2 ∈ trim l u a b := ⟨by linarith,by linarith [h.lo,h.pos]⟩
  rcases (Iff.of_eq tx).mpr m with y|y|y
  · exact (no y).elim
  · exact e.mp y
  have p := (h.sub (show (l+x)/2 + (l+x)/2 - u ∈ E from y)).1
  linarith [h.lo]

def reflect (E : Set ℝ) : Set ℝ := (fun t ↦ -t) ⁻¹' E

theorem flip : ExactFold (reflect E) (-u) (-l) (-b) (-a) := by
  have m : MeasurableSet (reflect E) := measurable_neg h.meas
  have bound : reflect E ⊆ Set.Ioo (-b) (-a) := by
    intro x hx
    obtain ⟨p,q⟩ := h.sub (show -x ∈ E from hx)
    exact ⟨by linarith,by linarith⟩
  have f (x : ℝ) (z : volume (E ∩ half x E) = 0) :
      volume (reflect E ∩ half (-x) (reflect E)) = 0 := by
    have sub : reflect E ∩ half (-x) (reflect E) ⊆
        (fun t ↦ -t) ⁻¹' (E ∩ half x E) := by
      intro t ht
      refine ⟨ht.1,?_⟩
      change -t + -t - x ∈ E
      rw [show -t + -t - x = -(t+t- -x) by ring]
      exact ht.2
    exact measure_mono_null sub (((measurePreserving_neg volume).measure_preimage
      (h.meas.inter (mhalf h.meas x)).nullMeasurableSet).trans z)
  refine ⟨⟨m,neg_le_neg h.hi,neg_lt_neg h.pos,neg_le_neg h.lo,bound,f u h.right,f l h.left⟩,?_⟩
  have w : volume.real (reflect E) = volume.real E :=
    congrArg ENNReal.toReal ((measurePreserving_neg volume).measure_preimage
      h.meas.nullMeasurableSet)
  rw [w,trim,Real.volume_real_Ioo_of_le (by linarith [h.lo,h.hi,h.pos])]
  linarith [h.mass]

end ExactFold
end Erdos197.Limits.Line

end

/-! ## Upper Step -/

noncomputable section
namespace Erdos197.Limits.Line.ExactFold
open MeasureTheory Filter

variable {E : Set ℝ} {l u a b : ℝ} (h : ExactFold E l u a b)
include h

theorem other : ∀ᵐ x : ℝ, l < x → x < b → (x ∈ E ↔ (u+x)/2 ∉ E) := by
  have m := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [m.ae h.flip.alternate] with x hx
  intro p q
  have e := hx (neg_lt_neg q) (neg_lt_neg p)
  change -(-x) ∈ E ↔ -((-u + -x)/2) ∉ E at e
  rwa [neg_neg,show -((-u + -x)/2) = (u+x)/2 by ring] at e

theorem first_band : ∀ᵐ x : ℝ, a < x → x < u → x ≤ 2*a-l → x ∈ E := by
  filter_upwards [h.alternate] with x hx
  intro ax xu b
  exact (hx ax xu).mpr fun v ↦ (h.sub v).1.not_ge (by linarith)

theorem one_step (al : l < a) (n : ℕ) {d : ℝ} (p : 0 < d) (du : l+d ≤ u)
    (lt : d < (n:ℝ)*(a-l)) :
    ∃ c : ℝ, ∃ P : Prop, ∀ᵐ x : ℝ, l+d/2 < x → x < l+d →
      (x ∈ E ↔ (c < x ↔ P)) := by
  induction n generalizing d with
  | zero => norm_num at lt; linarith
  | succ n ih =>
    push_cast at lt
    rcases le_total (l+d/2) a with le|le
    · refine ⟨a,True,?_⟩
      filter_upwards [h.first_band] with x hx
      intro _ xl
      rw [iff_true]
      exact ⟨fun v ↦ (h.sub v).1,fun v ↦ hx v (xl.trans_le du) (by linarith)⟩
    obtain ⟨c,P,step⟩ := ih (d := d/2) (by positivity) (by linarith) (by linarith)
    refine ⟨2*c-l,¬P,?_⟩
    filter_upwards [h.alternate,at_mid step l] with x hx e
    intro xl xu
    have k := e (by linarith) (by linarith)
    rw [hx (le.trans_lt xl) (xu.trans_le du),k,show c < (l+x)/2 ↔ 2*c-l < x by
      constructor <;> intro h' <;> linarith]
    tauto

theorem upper_step (al : l < a) :
    ∃ c : ℝ, ∃ P : Prop, ∀ᵐ x : ℝ, (l+u)/2 < x → x < u →
      (x ∈ E ↔ (c < x ↔ P)) := by
  have lu := h.pos.trans_le h.hi
  obtain ⟨n,hn⟩ := exists_nat_gt ((u-l)/(a-l))
  have lt := (div_lt_iff₀ (sub_pos.mpr al)).mp hn
  obtain ⟨c,P,w⟩ := h.one_step al n (d := u-l) (by linarith) (by linarith) lt
  refine ⟨c,P,?_⟩
  filter_upwards [w] with x hx
  exact fun p q ↦ hx (by linarith) (by linarith)

end Erdos197.Limits.Line.ExactFold

end

/-! ## Prefix Mass -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter
open scoped Interval

def ink (E : Set ℝ) := E.indicator (fun _ ↦ (1:ℝ))

theorem ink_int {E : Set ℝ} (m : MeasurableSet E) (x y : ℝ) :
    IntervalIntegrable (ink E) volume x y := by
  apply intervalIntegrable_iff.mpr
  exact (intervalIntegrable_iff.mp
    (intervalIntegrable_const (c := (1:ℝ)) (a := x) (b := y) (μ := volume))).indicator m

theorem ink_mass {E : Set ℝ} (m : MeasurableSet E) {x y : ℝ} (e : x ≤ y) :
    (∫ t in x..y, ink E t) = volume.real (E ∩ Set.Ioo x y) := by
  rw [intervalIntegral.integral_of_le e,integral_Ioc_eq_integral_Ioo,ink,
    integral_indicator m,setIntegral_const,smul_eq_mul,mul_one,measureReal_restrict_apply m]

theorem ink_mid {E : Set ℝ} (m : MeasurableSet E) {d l u : ℝ}
    (anti : ∀ᵐ t : ℝ, l < t → t < u → (t ∈ E ↔ (d+t)/2 ∉ E))
    {x : ℝ} (lx : l ≤ x) (xu : x ≤ u) :
    2*(∫ t in (d+l)/2..(d+x)/2, ink E t) = (x-l) - ∫ t in l..x, ink E t := by
  have eq : (∫ t in l..x, ink E ((d+t)/2)) = ∫ t in l..x, 1-ink E t := by
    apply intervalIntegral.integral_congr_ae
    have ne : ∀ᵐ t : ℝ, t ≠ u := by simp [ae_iff]
    filter_upwards [anti,ne] with t ht nt
    rw [Set.uIoc_of_le lx]
    intro a
    have p := ht a.1 (lt_of_le_of_ne (a.2.trans xu) nt)
    by_cases v : (d+t)/2 ∈ E
    · have n := mt p.mp (not_not.mpr v)
      simp [ink,v,n]
    simp [ink,v,p.mpr v]
  rw [intervalIntegral.integral_comp_add_left (fun t ↦ ink E (t/2)) d,
    intervalIntegral.integral_comp_div (ink E) (by norm_num : (2:ℝ) ≠ 0),
    smul_eq_mul,intervalIntegral.integral_sub intervalIntegrable_const (ink_int m l x),
    intervalIntegral.integral_const,smul_eq_mul,mul_one] at eq
  exact eq

def excess (E : Set ℝ) (l x : ℝ) := (∫ t in l..x, ink E t) - (x-l)/2

variable {E : Set ℝ} {l u : ℝ} (h : ExactFold E l u l u)
include h

theorem ExactFold.left_half {x : ℝ} (lx : l ≤ x) (xu : x ≤ u) :
    excess E l ((l+x)/2) = -excess E l x / 2 := by
  have e := ink_mid h.meas h.alternate lx xu
  rw [show (l+l)/2 = l by ring] at e
  unfold excess
  linarith

theorem ExactFold.right_half {x : ℝ} (lx : l ≤ x) (xu : x ≤ u) :
    excess E l ((u+x)/2) = -excess E l x / 2 := by
  have e := ink_mid h.meas h.other lx xu
  have w := h.left_half h.pos.le le_rfl
  have s : excess E l u = 0 := by
    rw [excess,ink_mass h.meas h.pos.le,Set.inter_eq_left.mpr h.sub]
    linarith [h.mass]
  rw [s,add_comm l u] at w
  have b := intervalIntegral.integral_add_adjacent_intervals
    (ink_int h.meas l ((u+l)/2)) (ink_int h.meas _ ((u+x)/2))
  unfold excess at w ⊢
  linarith

end Erdos197.Limits.Line

end

/-! ## Prefix Zero -/

noncomputable section
namespace Erdos197.Limits.Line.ExactFold
open MeasureTheory
open scoped ENNReal

variable {E : Set ℝ} {l u : ℝ} (h : ExactFold E l u l u)
include h

theorem zero_excess (x : ℝ) (lx : l ≤ x) (xu : x ≤ u) : excess E l x = 0 := by
  let S := {z : ℝ | ∃ y ∈ Set.Icc l u, z = |excess E l y|}
  have elem (y : ℝ) (p : l ≤ y) (q : y ≤ u) : |excess E l y| ∈ S := ⟨y,⟨p,q⟩,rfl⟩
  have ne : S.Nonempty := ⟨_,elem x lx xu⟩
  have bd : BddAbove S := by
    refine ⟨u-l,?_⟩
    rintro _ ⟨y,⟨p,q⟩,rfl⟩
    have f : volume (Set.Ioo l y) ≠ ∞ := by rw [Real.volume_Ioo]; finiteness
    have b := measureReal_mono (show E ∩ Set.Ioo l y ⊆ Set.Ioo l y from Set.inter_subset_right) f
    rw [Real.volume_real_Ioo_of_le p] at b
    rw [excess,ink_mass h.meas p,abs_le]
    have z : 0 ≤ volume.real (E ∩ Set.Ioo l y) := measureReal_nonneg
    constructor <;> linarith
  have half : sSup S ≤ sSup S / 2 := by
    apply csSup_le ne
    rintro _ ⟨y,⟨p,q⟩,rfl⟩
    rcases le_total (2*y) (l+u) with le|le
    · have a : l ≤ 2*y-l := by linarith
      have b : 2*y-l ≤ u := by linarith
      have v := h.left_half a b
      rw [show (l+(2*y-l))/2 = y by ring] at v
      rw [v,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right (le_csSup bd (elem _ a b)) (by norm_num)
    have a : l ≤ 2*y-u := by linarith
    have b : 2*y-u ≤ u := by linarith
    have v := h.right_half a b
    rw [show (u+(2*y-u))/2 = y by ring] at v
    rw [v,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (le_csSup bd (elem _ a b)) (by norm_num)
  exact abs_nonpos_iff.mp ((le_csSup bd (elem x lx xu)).trans (by linarith))

theorem balance {x y : ℝ} (lx : l ≤ x) (xy : x ≤ y) (yu : y ≤ u) :
    volume.real (E ∩ Set.Ioo x y) = (y-x)/2 := by
  have f := h.zero_excess x lx (xy.trans yu)
  have g := h.zero_excess y (lx.trans xy) yu
  have e := intervalIntegral.integral_add_adjacent_intervals
    (ink_int h.meas l x) (ink_int h.meas x y)
  rw [ink_mass h.meas xy] at e
  unfold excess at f g
  linarith

end Erdos197.Limits.Line.ExactFold

end

/-! ## Quarter Gap -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter

theorem pick {a b : ℝ} (p : a < b) {P : ℝ → Prop} (h : ∀ᵐ x, P x) :
    ∃ x, (a < x ∧ x < b) ∧ P x :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr p)).ne' (ae_restrict_of_ae h)

namespace ExactFold
variable {E : Set ℝ} {l u a b : ℝ} (h : ExactFold E l u a b)
include h

theorem quarter (al : l < a) : 4*(u-b) ≥ u-l := by
  by_contra! sm
  have bu := h.hi
  have lu := al.trans (h.pos.trans_le bu)
  obtain ⟨c,P,w⟩ := h.upper_step al
  have e := w.and h.other
  obtain ⟨x,⟨lx,xu⟩,⟨wx,ox⟩,⟨wy,oy⟩,wz⟩ := pick
    (show (l+u)/2 < 2*b-u by linarith) (e.and ((at_mid e u).and (at_mid (at_mid w u) u)))
  let y := (u+x)/2
  let z := (u+y)/2
  have xy : x < y := by unfold y; linarith
  have yb : y < b := by unfold y; linarith
  have yz : y < z := by unfold z; linarith
  have zu : z < u := by unfold z; linarith
  have x0 := wx lx (by linarith)
  have y0 := wy (lx.trans xy) (yz.trans zu)
  have z0 := wz ((lx.trans xy).trans yz) zu
  have p : x ∈ E ↔ y ∉ E := ox (by linarith) (xy.trans yb)
  have q : y ∈ E ↔ z ∉ E := oy (by linarith) yb
  change y ∈ E ↔ (c < y ↔ P) at y0
  change z ∈ E ↔ (c < z ↔ P) at z0
  have contra {D F : Prop} (e : D ↔ F) (n : D ↔ ¬ F) : False := by
    by_cases d : D
    · exact n.mp d (e.mp d)
    exact d (n.mpr (mt e.mpr d))
  by_cases cy : c < y
  · have cz := cy.trans yz
    rw [iff_of_true cy cz] at y0
    exact contra (y0.trans z0.symm) q
  have cx : ¬ c < x := fun v ↦ cy (v.trans xy)
  rw [iff_of_false cx cy] at x0
  exact contra (x0.trans y0.symm) p

theorem last_band : ∀ᵐ x : ℝ, l < x → x < b → 2*b-u ≤ x → x ∈ E := by
  filter_upwards [h.other] with x hx
  intro p q t
  exact (hx p q).mpr fun v ↦ (h.sub v).2.not_ge (by linarith)

theorem edge_eq (bu : b < u) : b = 2*a-l := by
  have q := h.flip.quarter (neg_lt_neg bu)
  apply le_antisymm
  · by_contra! lt
    have lower : max (2*a-l) (2*b-u) < b := max_lt lt (by linarith)
    obtain ⟨x,⟨hx,xb⟩,fin,hx',hy⟩ := pick lower
      (h.last_band.and (h.alternate.and (at_mid h.first_band l)))
    obtain ⟨p,v⟩ := max_lt_iff.mp hx
    have z := fin (by linarith) xb v.le
    have no := (hx' (by linarith) (xb.trans bu)).mp z
    exact no (hy (by linarith) (by linarith) (by linarith))
  by_contra! lt
  obtain ⟨x,⟨bx,xu⟩,hx⟩ := pick (lt_min bu lt) h.first_band
  obtain ⟨p,v⟩ := lt_min_iff.mp xu
  exact bx.not_ge (h.sub (hx (h.pos.trans bx) p v.le)).2.le

end ExactFold
end Erdos197.Limits.Line

end

/-! ## Thirds -/

noncomputable section
namespace Erdos197.Limits.Line.ExactFold
open MeasureTheory Filter

variable {E : Set ℝ} {l u a b : ℝ}

theorem not_full (h : ExactFold E l u l u) : False := by
  have p : 0 < volume.real E := by linarith [h.mass,h.pos]
  have ne : volume (core E) ≠ 0 := by
    rw [measure_congr (core_ae h.meas)]
    intro z
    rw [Measure.real,z,ENNReal.toReal_zero] at p
    exact lt_irrefl _ p
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero ne
  have v := h.sub hx.1
  obtain ⟨r,pr,lt,hd⟩ := small_core hx
    (show 0 < min ((x-l)/16) ((u-x)/16) from lt_min
      (by linarith [v.1]) (by linarith [v.2]))
  obtain ⟨lt1,lt2⟩ := lt_min_iff.mp lt
  have q := h.balance (x := x-16*r) (y := x+16*r) (by linarith) (by linarith) (by linarith)
  have d := measureReal_sdiff_add_inter h.meas (band_fin x (16*r))
  rw [Set.inter_comm,band_volume _ (by positivity)] at d
  unfold DenseAt band at hd
  unfold band at d
  linarith

theorem gaps (h : ExactFold E l u a b) : l < a ∧ b < u := by
  rcases h.lo.eq_or_lt with e|p
  · subst a
    rcases h.hi.eq_or_lt with v|q
    · subst b
      exact h.not_full.elim
    linarith [h.edge_eq q,h.pos]
  refine ⟨p,?_⟩
  linarith [h.quarter p,h.pos,h.hi]

theorem thirds (h : ExactFold E l u a b) :
    b-a = a-l ∧ b-a = u-b ∧ E =ᵐ[volume] Set.Ioo a b := by
  obtain ⟨p,q⟩ := h.gaps
  have x := h.edge_eq q
  have y := h.flip.edge_eq (neg_lt_neg p)
  refine ⟨by linarith,by linarith,?_⟩
  filter_upwards [h.first_band] with t ht
  exact propext ⟨fun v ↦ h.sub v,fun v ↦ ht v.1 (v.2.trans q) (by linarith [v.2])⟩

end Erdos197.Limits.Line.ExactFold

end

/-! ## Neighbours -/

noncomputable section
namespace Erdos197.Limits.Line.Plateau

variable {E : Set ℝ} {R : ℝ → ℝ} {r s l u L U x : ℝ}

theorem closure_edges (cx : x ∈ closure E) (a : x ∈ Set.Ioo l u) :
    leftEdge E l u ≤ x ∧ x ≤ rightEdge E l u := by
  constructor
  · by_contra! lt
    obtain ⟨y,⟨mem,lt'⟩,e⟩ := mem_closure_iff_nhds.mp cx _
      ((isOpen_Ioo.inter isOpen_Iio).mem_nhds ⟨a,lt⟩)
    exact lt'.not_ge (csInf_le (part_lb E l u) ⟨e,mem⟩)
  by_contra! lt
  obtain ⟨y,⟨mem,lt'⟩,e⟩ := mem_closure_iff_nhds.mp cx _
    ((isOpen_Ioo.inter isOpen_Ioi).mem_nhds ⟨a,lt⟩)
  exact lt'.not_ge (le_csSup (part_ub E l u) ⟨e,mem⟩)

theorem neighbours (h : Plateau E R r l u) (g : Plateau E R s L U)
    (ne : r ≠ s) (le : l ≤ L) (lt : L < u) :
    L = rightEdge E l u ∧ u = leftEdge E L U := by
  obtain ⟨p,q⟩ := h.separate g ne le
  obtain ⟨y,hy,a,b⟩ := h.occurs
  obtain ⟨z,hz,c,d⟩ := g.occurs
  have ll : l < L := a.trans_le ((le_csSup (part_ub E l u) ⟨hy,a,b⟩).trans q)
  have uu : u < U := (p.trans (csInf_le (part_lb E L U) ⟨hz,c,d⟩)).trans_lt d
  have cl : L ∈ closure E := closure_mono (show rivals E R s ⊆ E from fun _ v ↦ v.1) g.left
  have cu : u ∈ closure E := closure_mono (show rivals E R r ⊆ E from fun _ v ↦ v.1) h.right
  exact ⟨le_antisymm (closure_edges cl ⟨ll,lt⟩).2 q,le_antisymm p (closure_edges cu ⟨lt,uu⟩).1⟩

end Erdos197.Limits.Line.Plateau

end

/-! ## Stripe Run -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter

structure Stripe (E : Set ℝ) (R : ℝ → ℝ) (r a w : ℝ) : Prop where
  pos : 0 < w
  order : Plateau E R r (a-w) (a+2*w)

variable {E : Set ℝ} {R : ℝ → ℝ} {r a w l u : ℝ} (t : Tiling E R)

include t in
theorem Plateau.exact_fold (p : Plateau E R r l u) :
    ExactFold (part E l u) l u (leftEdge E l u) (rightEdge E l u) :=
  ⟨p.fold t.toRegularLine,t.full _ _ _ p⟩

theorem Plateau.stripe (p : Plateau E R r l u) :
    Stripe E R r (l + (u-l)/3) ((u-l)/3) := by
  refine ⟨by linarith [p.length],?_⟩
  convert! p using 1 <;> ring

namespace Stripe
variable (h : Stripe E R r a w)
include t h

theorem edges :
    leftEdge E (a-w) (a+2*w) = a ∧ rightEdge E (a-w) (a+2*w) = a+w := by
  obtain ⟨p,q,_⟩ := (h.order.exact_fold t).thirds
  constructor <;> linarith

theorem single : part E (a-w) (a+2*w) =ᵐ[volume] Set.Ioo a (a+w) := by
  have e := (h.order.exact_fold t).thirds.2.2
  rwa [(h.edges t).1,(h.edges t).2] at e

theorem bounds {x : ℝ} (hx : x ∈ part E (a-w) (a+2*w)) :
    x ∈ Set.Ioo a (a+w) := by
  have e := Plateau.between t.toRegularLine hx
  rwa [(h.edges t).1,(h.edges t).2] at e

theorem next : ∃ s, r ≠ s ∧ Stripe E R s (a+2*w) w := by
  have wp := h.pos
  obtain ⟨x,⟨px,xq⟩,s,L,U,g,m⟩ := pick
    (show a+3*w/2 < a+2*w by linarith) t.cover
  have z := g.inner_sub m
  have xx : x ∈ Set.Ioo (a-w) (a+2*w) := ⟨by linarith,xq⟩
  obtain ⟨ea,eb⟩ := h.edges t
  have ne : r ≠ s := by
    intro eq
    subst s
    obtain ⟨b,d⟩ := g.same h.order z xx
    subst L
    subst U
    linarith [m.2]
  have le : a-w ≤ L := by
    by_contra! lt
    have k := (g.separate h.order ne.symm lt.le).1
    linarith [z.2]
  obtain ⟨p,q⟩ := h.order.neighbours g ne le (z.1.trans xq)
  obtain ⟨v,d,_⟩ := (g.exact_fold t).thirds
  refine ⟨s,ne,wp,?_⟩
  rw [show a+2*w-w = L by linarith,show a+2*w+2*w = U by linarith]
  exact g

theorem prev : ∃ s, r ≠ s ∧ Stripe E R s (a-2*w) w := by
  have wp := h.pos
  obtain ⟨x,⟨px,xq⟩,s,L,U,g,m⟩ := pick
    (show a-w < a-w/2 by linarith) t.cover
  have z := g.inner_sub m
  have xx : x ∈ Set.Ioo (a-w) (a+2*w) := ⟨px,by linarith⟩
  obtain ⟨ea,eb⟩ := h.edges t
  have ne : r ≠ s := by
    intro eq
    subst s
    obtain ⟨b,d⟩ := g.same h.order z xx
    subst L
    subst U
    linarith [m.1]
  have le : L ≤ a-w := by
    by_contra! lt
    have k := (h.order.separate g ne lt.le).2
    linarith [z.1]
  obtain ⟨p,q⟩ := g.neighbours h.order ne.symm le (px.trans z.2)
  obtain ⟨v,d,_⟩ := (g.exact_fold t).thirds
  refine ⟨s,ne,wp,?_⟩
  rw [show a-2*w-w = L by linarith,show a-2*w+2*w = U by linarith]
  exact g

end Stripe
end Erdos197.Limits.Line

end

/-! ## Stripe Series -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter

def atIndex (a w : ℝ) (j : ℤ) := a + (j:ℝ)*(2*w)

structure Series (E : Set ℝ) (R : ℝ → ℝ) (a w : ℝ) : Prop where
  tiling : Tiling E R
  pos : 0 < w
  runs : ∀ j : ℤ, ∃ r, Stripe E R r (atIndex a w j) w

variable {E : Set ℝ} {R : ℝ → ℝ} {r a w : ℝ}

theorem Stripe.series (h : Stripe E R r a w) (t : Tiling E R) : Series E R a w := by
  refine ⟨t,h.pos,?_⟩
  intro j
  induction j using Int.induction_on with
  | zero => exact ⟨r,by simpa [atIndex] using h⟩
  | succ i ih =>
    obtain ⟨s,g⟩ := ih
    obtain ⟨z,_,e⟩ := g.next t
    refine ⟨z,?_⟩
    convert! e using 1
    unfold atIndex
    push_cast
    ring
  | pred i ih =>
    obtain ⟨s,g⟩ := ih
    obtain ⟨z,_,e⟩ := g.prev t
    refine ⟨z,?_⟩
    convert! e using 1
    unfold atIndex
    push_cast
    ring

namespace Series
variable (h : Series E R a w)
include h

theorem locate {x : ℝ} (hx : x ∈ E) :
    ∃ j : ℤ, x ∈ Set.Ioo (atIndex a w j) (atIndex a w j+w) ∧
      start E R x = atIndex a w j-w ∧ stop E R x = atIndex a w j+2*w := by
  let j := ⌊(x-a)/(2*w)⌋
  have p : 0 < 2*w := mul_pos (by norm_num) h.pos
  have l : (j:ℝ)*(2*w) ≤ x-a := (le_div_iff₀ p).mp (Int.floor_le _)
  have u : x-a < ((j:ℝ)+1)*(2*w) := (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  obtain ⟨s,g⟩ := h.runs j
  have v : x ∈ Set.Ioo (atIndex a w j-w) (atIndex a w j+2*w) :=
    ⟨by unfold atIndex; linarith,by unfold atIndex; linarith⟩
  obtain ⟨l',u',b⟩ := h.tiling.bounds hx
  have e := g.order.fixed x ⟨hx,v⟩
  rw [e] at b
  exact ⟨j,g.bounds h.tiling ⟨hx,v⟩,b.same g.order ⟨l',u'⟩ v⟩

theorem chart (j : ℤ) : ∃ r s, r ≠ s ∧
    Stripe E R r (atIndex a w j) w ∧ Stripe E R s (atIndex a w (j+1)) w := by
  obtain ⟨r,g⟩ := h.runs j
  obtain ⟨s,e,v⟩ := g.next h.tiling
  refine ⟨r,s,e,g,?_⟩
  rw [show atIndex a w (j+1) = atIndex a w j+2*w by unfold atIndex; push_cast; ring]
  exact v

end Series
end Erdos197.Limits.Line

end

/-! ## Arc Eigen -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.WeaklyRegular]

theorem arc_eigen {w : ℝ} (pw : 0 < w) {b : Phases H → ℝ} (mb : Measurable b)
    (move : ∀ v : ℝ, ∀ᵐ k ∂μ, ∃ j : ℤ, b (k+flow v) = atIndex (b k) w j - v) :
    ∃ g : H, ∃ a : UnitAddCircle, speed g = 1/(2*w) ∧
      ∀ᵐ k ∂μ, evaluate g k - a = ((-b k/(2*w) : ℝ) : UnitAddCircle) := by
  let y (k) := -b k/(2*w)
  let f (k) := tone (y k)
  have m : Measurable f := by unfold f tone y; fun_prop
  have bd : ∀ᵐ k ∂μ, ‖f k‖ ≤ 1 := Eventually.of_forall fun _ ↦ (tone_norm _).le
  have i : Integrable f μ := (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable bd
  have ne : ¬ f =ᵐ[μ] 0 := by
    intro e
    obtain ⟨k,hk⟩ := e.exists
    have n : ‖f k‖ = 1 := tone_norm _
    rw [hk,Pi.zero_apply,norm_zero] at n
    exact zero_ne_one n
  have h : Along μ f (1/(2*w)) := by
    intro v
    filter_upwards [move v] with k hk
    obtain ⟨j,hj⟩ := hk
    have t : y (k + flow v) = 1/(2*w)*v + y k - j := by
      unfold y
      rw [hj,atIndex]
      field_simp
      ring
    unfold f
    rw [t,tone_sub_int,tone_add]
  obtain ⟨g,c,hg,_,e⟩ := h.unique i bd zero_lt_one ne
  obtain ⟨x,hx⟩ := e.exists
  refine ⟨g,evaluate g x - (y x : UnitAddCircle),hg,?_⟩
  filter_upwards [e] with k hk
  have r : evaluate g k + (y x : UnitAddCircle) = evaluate g x + (y k : UnitAddCircle) := by
    apply melody_inj
    rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,melody_coe,melody_coe]
    change note g k * f x = note g x * f k
    rw [hx,hk]
    ring
  change _ = (y k : UnitAddCircle)
  rw [sub_sub_eq_add_sub,r,add_sub_cancel_left]

end Erdos197.Limits

end

/-! ## Part Move -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory

theorem shift_eq (x : ℝ) (S : Set ℝ) :
    (x+·) ⁻¹' S = OrderIso.addLeft (-x) '' S := by
  ext t
  constructor
  · intro ht
    exact ⟨x+t,ht,show -x+(x+t) = t by ring⟩
  rintro ⟨y,hy,rfl⟩
  change x+(-x+y) ∈ S
  rwa [add_neg_cancel_left]

theorem move_low {S : Set ℝ} (p : S.Nonempty) (b : BddBelow S) (x : ℝ) :
    sInf ((x+·) ⁻¹' S) = sInf S - x := by
  rw [shift_eq,← (OrderIso.addLeft (-x)).map_csInf' p b]
  change -x+sInf S = _
  ring

theorem move_high {S : Set ℝ} (p : S.Nonempty) (b : BddAbove S) (x : ℝ) :
    sSup ((x+·) ⁻¹' S) = sSup S - x := by
  rw [shift_eq,← (OrderIso.addLeft (-x)).map_csSup' p b]
  change -x+sSup S = _
  ring

variable {E : Set ℝ} {R : ℝ → ℝ} {r l u : ℝ}

theorem move_box (x l u : ℝ) : Set.Ioo (l-x) (u-x) = (x+·) ⁻¹' Set.Ioo l u := by
  ext t
  simp only [Set.mem_Ioo,Set.mem_preimage]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem Plateau.move_inner (h : Plateau E R r l u) (x : ℝ) :
    inner ((x+·) ⁻¹' E) (l-x) (u-x) = (x+·) ⁻¹' inner E l u := by
  have eq : part ((x+·) ⁻¹' E) (l-x) (u-x) = (x+·) ⁻¹' part E l u := by
    rw [part,move_box]
    rfl
  have a : leftEdge ((x+·) ⁻¹' E) (l-x) (u-x) = leftEdge E l u - x := by
    rw [leftEdge,eq,move_low h.occurs (part_lb _ _ _)]
    rfl
  have b : rightEdge ((x+·) ⁻¹' E) (l-x) (u-x) = rightEdge E l u - x := by
    rw [rightEdge,eq,move_high h.occurs (part_ub _ _ _)]
    rfl
  unfold inner trim
  rw [a,b,← move_box]
  congr 1 <;> ring

theorem move_ends (h : Returns E R) (x : ℝ) :
    start ((x+·) ⁻¹' E) (R ∘ (x+·)) 0 = start E R x - x ∧
    stop ((x+·) ⁻¹' E) (R ∘ (x+·)) 0 = stop E R x - x := by
  have e (y : ℝ) : x+y < x ↔ y < 0 := by simp
  have g (y : ℝ) : x < x+y ↔ 0 < y := by simp
  have p : prior ((x+·) ⁻¹' E) (R ∘ (x+·)) 0 = (x+·) ⁻¹' prior E R x := by
    ext t
    simp only [prior,rivals,Function.comp_apply,Set.mem_inter_iff,Set.mem_Iio,
      Set.mem_ofPred_eq,Set.mem_preimage,add_zero,e]
  have q : later ((x+·) ⁻¹' E) (R ∘ (x+·)) 0 = (x+·) ⁻¹' later E R x := by
    ext t
    simp only [later,rivals,Function.comp_apply,Set.mem_inter_iff,Set.mem_Ioi,
      Set.mem_ofPred_eq,Set.mem_preimage,add_zero,g]
  rw [start,stop,p,q]
  exact ⟨move_high (nonempty_of_measure_ne_zero (h x (R x)).2)
    ⟨x,fun _ a ↦ a.1.le⟩ x,move_low (nonempty_of_measure_ne_zero (h x (R x)).1)
    ⟨x,fun _ a ↦ a.1.le⟩ x⟩

end Erdos197.Limits.Line

end

/-! ## Phase Shift -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {A : Set (Phases H)} {R : Phases H → ℝ} {k : Phases H}

theorem trace_add (A : Set (Phases H)) (k : Phases H) (x : ℝ) :
    traceSet A (k + flow x) = (x+·) ⁻¹' traceSet A k := by
  ext y
  simp [traceSet,map_add,add_assoc]

theorem lineRank_add (R : Phases H → ℝ) (k : Phases H) (x : ℝ) :
    lineRank R (k + flow x) = lineRank R k ∘ (x+·) := by
  ext y
  simp [lineRank,map_add,add_assoc]

theorem zone_move (g : RegularLine (traceSet A k) (lineRank R k)) {x : ℝ}
    (hx : x ∈ traceSet A k) :
    zone A R (k + flow x) = (x+·) ⁻¹' window (traceSet A k) (lineRank R k) x := by
  obtain ⟨a,b⟩ := move_ends g.returns x
  rw [zone,trace_add,lineRank_add,window,a,b,(g.bounds hx).2.2.move_inner]
  rfl

theorem zone_volume (g : RegularLine (traceSet A k) (lineRank R k)) {x : ℝ}
    (hx : x ∈ traceSet A k) :
    volume (zone A R (k + flow x)) = volume (window (traceSet A k) (lineRank R k) x) := by
  rw [zone_move g hx]
  exact (measurePreserving_add_left volume x).measure_preimage
    (show MeasurableSet (window (traceSet A k) (lineRank R k) x) from
      measurableSet_Ioo).nullMeasurableSet

end Erdos197.Limits

end

/-! ## Phase Send -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line
open scoped ENNReal

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {A : Set (Phases H)} {R : Phases H → ℝ}

def sent (A : Set (Phases H)) (R : Phases H → ℝ) : Phases H × ℝ → ℝ≥0∞ :=
  {p : Phases H × ℝ | p.1 ∈ A ∧ p.2 ∈ zone A R p.1}.indicator
    (fun p ↦ (volume (zone A R p.1))⁻¹)

def received (A : Set (Phases H)) (R : Phases H → ℝ) (k : Phases H) :=
  ∫⁻ t : ℝ, sent A R (k + flow t,-t)

theorem PhaseOrder.meas_sent (ord : PhaseOrder A R) : Measurable (sent (innerPhase A) R) := by
  have m : Measurable (fun k ↦ volume (zone (innerPhase A) R k)) :=
    measurable_measure_prodMk_left ord.meas_zone
  exact (m.inv.comp measurable_fst).indicator
    ((measurable_fst (inner_meas ord.meas)).inter ord.meas_zone)

theorem PhaseOrder.meas_shifted (ord : PhaseOrder A R) :
    Measurable (fun p : Phases H × ℝ ↦ sent (innerPhase A) R (p.1 + flow p.2,-p.2)) :=
  ord.meas_sent.comp ((measurable_fst.add (flow_continuous.measurable.comp measurable_snd)).prodMk
    measurable_snd.neg)

theorem PhaseOrder.meas_received (ord : PhaseOrder A R) :
    Measurable (received (innerPhase A) R) :=
  ord.meas_shifted.lintegral_prod_right'

theorem PhaseOrder.transport {μ : Measure (Phases H)} [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] (ord : PhaseOrder A R) :
    (∫⁻ k, received (innerPhase A) R k ∂μ) =
      ∫⁻ k, ∫⁻ t : ℝ, sent (innerPhase A) R (k,t) ∂volume ∂μ := by
  let f := sent (innerPhase A) R
  unfold received
  rw [lintegral_lintegral_swap ord.meas_shifted.aemeasurable,
    lintegral_lintegral_swap (f := fun k t ↦ f (k,t)) ord.meas_sent.aemeasurable]
  have eq (t : ℝ) : (∫⁻ k, f (k + flow t,-t) ∂μ) = ∫⁻ k, f (k,-t) ∂μ :=
    lintegral_add_right_eq_self (fun k ↦ f (k,-t)) (flow t)
  change (∫⁻ t : ℝ, ∫⁻ k, f (k + flow t,-t) ∂μ) = _
  simp_rw [eq]
  exact lintegral_neg_eq_self (fun t : ℝ ↦ ∫⁻ k, f (k,t) ∂μ)

end Erdos197.Limits

end

/-! ## Phase Amount -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line
open scoped ENNReal

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {A : Set (Phases H)} {R : Phases H → ℝ} {k : Phases H}
    (g : RegularLine (traceSet A k) (lineRank R k))
include g

theorem sent_unit :
    (∫⁻ t : ℝ, sent A R (k,t)) = A.indicator (fun _ ↦ (1:ℝ≥0∞)) k := by
  by_cases h : k ∈ A
  · have m : MeasurableSet (zone A R k) := measurableSet_Ioo
    have e : (fun t ↦ sent A R (k,t)) =
        (zone A R k).indicator (fun _ ↦ (volume (zone A R k))⁻¹) := by
      funext t
      by_cases z : t ∈ zone A R k <;> simp [sent,h,z]
    have hx : 0 ∈ traceSet A k := by simpa [traceSet] using h
    have a : volume (zone A R k) ≠ 0 := (g.bounds hx).2.2.inner_ne g
    have b : volume (zone A R k) ≠ ∞ := inner_finite _ _ _
    rw [e,lintegral_indicator m,setLIntegral_const,Set.indicator_of_mem h,
      ENNReal.inv_mul_cancel a b]
  simp [sent,h]

theorem sent_shift (x y : ℝ) :
    sent A R (k + flow y,x-y) =
      {z | z ∈ traceSet A k ∧ x ∈ window (traceSet A k) (lineRank R k) z}.indicator
        (fun z ↦ (volume (window (traceSet A k) (lineRank R k) z))⁻¹) y := by
  by_cases h : k + flow y ∈ A
  · have m : y ∈ traceSet A k := h
    have e : x-y ∈ zone A R (k + flow y) ↔ x ∈ window (traceSet A k) (lineRank R k) y := by
      rw [zone_move g m,Set.mem_preimage,show y + (x-y) = x by ring]
    by_cases v : x ∈ window (traceSet A k) (lineRank R k) y
    · rw [Set.indicator_of_mem (show y ∈ {z | z ∈ traceSet A k ∧
        x ∈ window (traceSet A k) (lineRank R k) z} from ⟨m,v⟩)]
      unfold sent
      have h1 : (k + flow y,x-y) ∈ {p : Phases H × ℝ | p.1 ∈ A ∧ p.2 ∈ zone A R p.1} :=
        ⟨h,e.mpr v⟩
      rw [Set.indicator_of_mem h1]
      exact congrArg Inv.inv (zone_volume g m)
    have t := mt e.mp v
    simp [sent,t,v]
  have ne : y ∉ traceSet A k := h
  simp [sent,h,ne]

theorem received_line (x : ℝ) :
    received A R (k + flow x) = receipt (traceSet A k) (lineRank R k) x := by
  trans ∫⁻ y : ℝ, sent A R (k + flow y,x-y)
  · rw [← lintegral_add_left_eq_self (fun y : ℝ ↦ sent A R (k + flow y,x-y)) x]
    apply lintegral_congr
    intro t
    simp [map_add,add_assoc]
  apply lintegral_congr
  exact fun y ↦ sent_shift g x y

end Erdos197.Limits

end

/-! ## Phase Bound -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line
open scoped ENNReal

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.WeaklyRegular]
    {A : Set (Phases H)} {R : Phases H → ℝ}
    (ord : PhaseOrder A R) (non : Varies μ A R)

namespace PhaseOrder
include ord non

theorem total :
    (∫⁻ k, received (innerPhase A) R k ∂μ) = μ A := by
  rw [ord.transport]
  have e : (∫⁻ k, ∫⁻ t : ℝ, sent (innerPhase A) R (k,t) ∂volume ∂μ) =
      ∫⁻ k, (innerPhase A).indicator (fun _ ↦ (1:ℝ≥0∞)) k ∂μ :=
    lintegral_congr_ae ((ord.regular non).mono fun _ g ↦ sent_unit g)
  rw [e,lintegral_indicator (inner_meas ord.meas),setLIntegral_const,one_mul]
  exact measure_congr (inner_ae ord.meas)

theorem ceiling : ∀ᵐ k ∂μ, received (innerPhase A) R k ≤ (2:ℝ≥0∞)⁻¹ := by
  filter_upwards [ord.regular non] with k g
  have e := received_line g 0
  rw [map_zero,add_zero] at e
  exact e.trans_le (receipt_bound g _)

theorem half_bound : μ A ≤ (2:ℝ≥0∞)⁻¹ := by
  rw [← ord.total non]
  exact (lintegral_mono_ae (ord.ceiling non)).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

theorem half_real : μ.real A ≤ 1/2 := by
  have e := ENNReal.toReal_mono (by simp) (ord.half_bound non)
  rw [ENNReal.toReal_inv,ENNReal.toReal_ofNat] at e
  rw [one_div]
  exact e

theorem sharp (h : 1/2 ≤ μ.real A) :
    ∀ᵐ k ∂μ, received (innerPhase A) R k = (2:ℝ≥0∞)⁻¹ := by
  have eq : (2:ℝ≥0∞)⁻¹ ≤ μ A := by
    apply (ENNReal.toReal_le_toReal (by simp) (measure_ne_top μ A)).mp
    rw [ENNReal.toReal_inv,ENNReal.toReal_ofNat,← one_div]
    exact h
  have b : received (innerPhase A) R ≤ᵐ[μ] (fun _ ↦ (2:ℝ≥0∞)⁻¹) := ord.ceiling non
  refine ae_eq_of_ae_le_of_lintegral_le b ?_ measurable_const.aemeasurable ?_
  · rw [ord.total non]
    exact measure_ne_top μ A
  rw [lintegral_const,measure_univ,mul_one,ord.total non]
  exact eq

end PhaseOrder
end Erdos197.Limits

end

/-! ## Phase Tiles -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line
open scoped ENNReal

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem flow_ae {P : Phases H → Prop} (m : MeasurableSet {k | P k}) (a : ∀ᵐ k ∂μ, P k) :
    ∀ᵐ k ∂μ, ∀ᵐ t : ℝ, P (k + flow t) := by
  have b : MeasurableSet {p : Phases H × ℝ | P (p.1 + flow p.2)} :=
    (continuous_fst.add (flow_continuous.comp continuous_snd)).measurable m
  apply (Measure.ae_ae_comm b).mpr
  exact Eventually.of_forall fun t ↦ (measurePreserving_add_right μ (flow t)).quasiMeasurePreserving.ae a

theorem PhaseOrder.tiling [μ.WeaklyRegular] {A : Set (Phases H)} {R : Phases H → ℝ}
    (ord : PhaseOrder A R) (non : Varies μ A R) (h : 1/2 ≤ μ.real A) :
    ∀ᵐ k ∂μ, Tiling (traceSet (innerPhase A) k) (lineRank R k) := by
  have q := flow_ae (measurableSet_eq_fun ord.meas_received measurable_const) (ord.sharp non h)
  filter_upwards [ord.regular non,q] with k g e
  apply g.tiling
  filter_upwards [e] with x hx
  rw [← received_line g]
  exact hx

end Erdos197.Limits

end

/-! ## Pick Shift -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.WeaklyRegular]
    {A : Set (Phases H)}

theorem shift_cover (m : MeasurableSet A) (p : μ A ≠ 0) :
    ∃ f : ℕ → ℝ, ∀ᵐ k ∂μ, ∃ n, k + flow (f n) ∈ A := by
  let F (t : ℝ) := {k | k + flow t ∈ A}
  have mf (t : ℝ) : MeasurableSet (F t) := (measurable_add_const _) m
  obtain ⟨D,sub,c,h⟩ := Measure.exists_ae_subset_biUnion_countable μ
    (C := Set.range F) (by rintro _ ⟨t,rfl⟩; exact mf t)
  let _ : Countable D := c.to_subtype
  have a : ∀ S : D, ∃ t, F t = S.val := fun S ↦ sub S.property
  choose g hg using a
  obtain ⟨f,hf⟩ := ((Set.countable_range g).insert 0).exists_eq_range (Set.insert_nonempty _ _)
  have b : MeasurableSet (⋃₀ D) := MeasurableSet.sUnion c (by
    intro S hs
    obtain ⟨t,rfl⟩ := sub hs
    exact mf t)
  have e : ∀ᵐ k ∂μ, ∀ᵐ t : ℝ, k + flow t ∈ A → k ∈ ⋃₀ D := by
    have mb : MeasurableSet {z : Phases H × ℝ | z.1 + flow z.2 ∈ A → z.1 ∈ ⋃₀ D} := by
      simp only [imp_iff_not_or,Set.ofPred_or]
      exact (trace_joint m).compl.union (measurable_fst b)
    exact (Measure.ae_ae_comm mb).mpr (Eventually.of_forall fun t ↦ h _ ⟨t,rfl⟩)
  refine ⟨f,?_⟩
  filter_upwards [e,flow_after m p 0] with k hk pos
  have kd : k ∈ ⋃₀ D := by
    by_contra ne
    apply pos
    apply measure_mono_null _ (ae_iff.mp hk)
    exact fun _ y v ↦ ne (v y.2)
  obtain ⟨S,s,t⟩ := Set.mem_sUnion.mp kd
  have j : g ⟨S,s⟩ ∈ Set.range f := by rw [← hf]; exact .inr ⟨_,rfl⟩
  obtain ⟨n,hn⟩ := j
  exact ⟨n,show k ∈ F (f n) by rw [hn,hg]; exact t⟩

theorem pick_shift (m : MeasurableSet A) (p : μ A ≠ 0) :
    ∃ f : Phases H → ℝ, Measurable f ∧ ∀ᵐ k ∂μ, k + flow (f k) ∈ A := by
  classical
  obtain ⟨f,h⟩ := shift_cover m p
  let F (n : ℕ) := {k | k + flow (f n) ∈ A}
  have mf (n : ℕ) : MeasurableSet (F n) := (measurable_add_const _) m
  let P (n : ℕ) (k : Phases H) := k ∈ F n ∨ k ∉ ⋃ i, F i
  have a (n) : MeasurableSet {k | P n k} := (mf n).union (MeasurableSet.iUnion mf).compl
  have e (k) : ∃ n, P n k := by
    by_cases v : k ∈ ⋃ i, F i
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp v
      exact ⟨n,.inl hn⟩
    exact ⟨0,.inr v⟩
  refine ⟨fun k ↦ f (Nat.find (e k)),Measurable.find (f := fun n _ ↦ f n)
    (fun _ ↦ measurable_const) a e,?_⟩
  filter_upwards [h] with k hk
  exact (Nat.find_spec (e k)).resolve_right (not_not.mpr (Set.mem_iUnion.mpr hk))

end Erdos197.Limits

end

/-! ## Position -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

structure Place where
  first : ℝ
  last : ℝ

namespace Place
def width (q : Place) := (q.last - q.first)/3
def edge (q : Place) := q.first + q.width
end Place

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {A : Set (Phases H)} {R : Phases H → ℝ}

def origin (A : Set (Phases H)) (R : Phases H → ℝ) (k : Phases H) : Place :=
  ⟨start (traceSet A k) (lineRank R k) 0,stop (traceSet A k) (lineRank R k) 0⟩

def position (A : Set (Phases H)) (R : Phases H → ℝ) (f : Phases H → ℝ)
    (k : Phases H) : Place :=
  let q := origin A R (k + flow (f k))
  ⟨q.first + f k,q.last + f k⟩

theorem origin_move {k : Phases H} (g : Returns (traceSet A k) (lineRank R k)) (x : ℝ) :
    origin A R (k + flow x) =
      ⟨start (traceSet A k) (lineRank R k) x - x,stop (traceSet A k) (lineRank R k) x - x⟩ := by
  obtain ⟨a,b⟩ := move_ends g x
  rw [origin,trace_add,lineRank_add,a,b]

theorem position_eq {k : Phases H} (g : Returns (traceSet A k) (lineRank R k))
    (f : Phases H → ℝ) :
    position A R f k =
      ⟨start (traceSet A k) (lineRank R k) (f k),stop (traceSet A k) (lineRank R k) (f k)⟩ := by
  simp only [position,origin_move g,sub_add_cancel]

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]

theorem PhaseOrder.meas_position (ord : PhaseOrder A R) {f : Phases H → ℝ} (mf : Measurable f) :
    Measurable (fun k ↦ (position (innerPhase A) R f k).width) ∧
    Measurable (fun k ↦ (position (innerPhase A) R f k).edge) := by
  have m : Measurable (fun k ↦ k + flow (f k)) :=
    measurable_id.add (flow_continuous.measurable.comp mf)
  obtain ⟨a,b⟩ := ord.meas_ends
  have l := (a.comp m).add mf
  have u := (b.comp m).add mf
  have w := (u.sub l).div_const (3:ℝ)
  exact ⟨w,l.add w⟩

end Erdos197.Limits

end

/-! ## Position Move -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {A : Set (Phases H)} {R : Phases H → ℝ} {f : Phases H → ℝ} {k : Phases H}

def Located (A : Set (Phases H)) (R : Phases H → ℝ) (f : Phases H → ℝ) (k : Phases H) :=
  Tiling (traceSet A k) (lineRank R k) ∧ f k ∈ traceSet A k

theorem Located.series (e : Located A R f k) :
    Series (traceSet A k) (lineRank R k) (position A R f k).edge (position A R f k).width := by
  rw [position_eq e.1.returns]
  exact (e.1.bounds e.2).2.2.stripe.series e.1

theorem Located.shift (e : Located A R f k) (v : ℝ) (d : Located A R f (k + flow v)) :
    (position A R f (k + flow v)).width = (position A R f k).width ∧
      ∃ j : ℤ, (position A R f (k + flow v)).edge =
        atIndex (position A R f k).edge (position A R f k).width j - v := by
  let y := f (k + flow v)
  have mem : v+y ∈ traceSet A k := by
    have h := d.2
    rw [trace_add] at h
    exact h
  obtain ⟨j,_,l,u⟩ := e.series.locate mem
  have p : position A R f (k + flow v) =
      ⟨atIndex (position A R f k).edge (position A R f k).width j -
        (position A R f k).width - (v+y) + y,
       atIndex (position A R f k).edge (position A R f k).width j +
        2*(position A R f k).width - (v+y) + y⟩ := by
    change (let q := origin A R (k + flow v + flow y); Place.mk (q.first+y) (q.last+y)) = _
    rw [add_assoc,← map_add,origin_move e.1.returns,l,u]
  have w : (position A R f (k + flow v)).width = (position A R f k).width := by
    rw [p]
    simp only [Place.width]
    ring
  refine ⟨w,j,?_⟩
  rw [Place.edge,w,p]
  dsimp only
  ring

end Erdos197.Limits

end

/-! ## Flow Scalar -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.WeaklyRegular]

theorem flow_scalar {b : Phases H → ℝ} (m : Measurable b)
    (pos : ∀ᵐ k ∂μ, 0 < b k)
    (inv : ∀ v : ℝ, ∀ᵐ k ∂μ, b (k + flow v) = b k) :
    ∃ w : ℝ, 0 < w ∧ ∀ᵐ k ∂μ, b k = w := by
  let f (k) := (((b k + 1)⁻¹ : ℝ) : ℂ)
  have mf : Measurable f := by unfold f; fun_prop
  have bd : ∀ᵐ k ∂μ, ‖f k‖ ≤ 1 := by
    filter_upwards [pos] with k hk
    rw [show f k = (((b k + 1)⁻¹ : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have i : Integrable f μ := (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable bd
  have e (v : ℝ) : ∀ᵐ k ∂μ, f (k + flow v) = f k := by
    filter_upwards [inv v] with k hk
    simp only [f,hk]
  have eq := flow_invariant i bd zero_lt_one e
  obtain ⟨x,hx,g⟩ := (pos.and eq).exists
  refine ⟨b x,hx,?_⟩
  filter_upwards [eq] with k hk
  exact add_right_cancel (inv_injective (Complex.ofReal_injective (hk.trans g.symm)))

end Erdos197.Limits

end

/-! ## Phase Lines -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.WeaklyRegular]
    {A : Set (Phases H)} {R : Phases H → ℝ}

theorem PhaseOrder.lines (ord : PhaseOrder A R) (non : Varies μ A R) (ge : 1/2 ≤ μ.real A) :
    ∃ w : ℝ, 0 < w ∧ ∃ b : Phases H → ℝ, Measurable b ∧
      (∀ᵐ k ∂μ, Series (traceSet (innerPhase A) k) (lineRank R k) (b k) w) ∧
      (∀ v : ℝ, ∀ᵐ k ∂μ, ∃ j : ℤ, b (k+flow v) = atIndex (b k) w j - v) := by
  let D := innerPhase A
  have p : μ D ≠ 0 := by
    rw [show μ D = μ A from measure_congr (inner_ae ord.meas)]
    intro e
    rw [measureReal_def,e,ENNReal.toReal_zero] at ge
    norm_num at ge
  obtain ⟨f,mf,hf⟩ := pick_shift (inner_meas ord.meas) p
  have h : ∀ᵐ k ∂μ, Located D R f k := (ord.tiling non ge).and hf
  have move (v : ℝ) : ∀ᵐ k ∂μ, Located D R f (k+flow v) :=
    (measurePreserving_add_right μ (flow v)).quasiMeasurePreserving.ae h
  obtain ⟨m,n⟩ := ord.meas_position mf
  obtain ⟨w,t,u⟩ := flow_scalar m (μ := μ) (h.mono fun k hk ↦ hk.series.pos) (by
    intro v
    filter_upwards [h,move v] with k e d
    exact (e.shift v d).1)
  refine ⟨w,t,fun k ↦ (position D R f k).edge,n,?_,?_⟩
  · filter_upwards [h,u] with k e d
    rw [← d]
    exact e.series
  intro v
  filter_upwards [h,u,move v] with k e r d
  rw [← r]
  exact (e.shift v d).2

end Erdos197.Limits

end

/-! ## Half Arc -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory

def halfArc : Set UnitAddCircle :=
  (fun x : ℝ ↦ (x : UnitAddCircle)) '' Set.Ioo 0 (1/2)

theorem open_halfArc : IsOpen halfArc := by
  have o : IsOpenMap (fun x : ℝ ↦ (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1:ℝ))
  exact o _ isOpen_Ioo

theorem halfArc_disjoint {x : UnitAddCircle} (h : x ∈ halfArc) :
    x + ((1/2:ℝ) : UnitAddCircle) ∉ halfArc := by
  obtain ⟨a,⟨p,q⟩,rfl⟩ := h
  rintro ⟨b,⟨t,u⟩,e⟩
  rw [← AddCircle.coe_add] at e
  have v := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (show b ∈ Set.Ico (0:ℝ) (0+1) from ⟨t.le,by linarith⟩)
    (show a+1/2 ∈ Set.Ico (0:ℝ) (0+1) from ⟨by linarith,by linarith⟩)).mp e
  linarith

theorem circle_int (n : ℤ) : ((n:ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff 1).mpr ⟨n,by rw [zsmul_eq_mul,mul_one]⟩

variable {H : Type} [AddCommGroup H]

def stripeSet (g : H) (a : UnitAddCircle) :=
  {k : Phases H | evaluate g k - a ∈ halfArc}

theorem stripe_open (g : H) (a : UnitAddCircle) : IsOpen (stripeSet g a) :=
  open_halfArc.preimage ((evaluate_continuous g).sub continuous_const)

variable [Module ℚ H] [Countable H] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    (μ : Measure (Phases H)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem stripe_cap {g : H} (p : 0 < speed g) (a : UnitAddCircle) :
    μ.real (stripeSet g a) ≤ 1/2 := by
  let v := flow (H := H) ((1/2)/speed g)
  let B := stripeSet g a
  let C := (fun k ↦ k + v) ⁻¹' B
  have m := measurePreserving_add_right μ v
  have b : MeasurableSet B := (stripe_open g a).measurableSet
  have c : MeasurableSet C := m.measurable b
  have e : μ.real C = μ.real B := congrArg ENNReal.toReal (m.measure_preimage b.nullMeasurableSet)
  have dis : Disjoint B C := by
    refine Set.disjoint_left.mpr fun k hk h ↦ halfArc_disjoint hk ?_
    change evaluate g (k+v) - a ∈ halfArc at h
    have s : evaluate g v = ((1/2:ℝ) : UnitAddCircle) := by
      rw [show v = flow ((1/2)/speed g) from rfl,eval_flow,mul_div_cancel₀ _ p.ne']
    rw [map_add,s,add_sub_right_comm] at h
    exact h
  have cap := measureReal_mono (μ := μ) (Set.subset_univ (B ∪ C))
  rw [measureReal_union dis c,probReal_univ,e] at cap
  change μ.real B ≤ _
  linarith

end Erdos197.Limits

end

/-! ## Phase Stripe -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

theorem Line.Series.zero_arc {E : Set ℝ} {R : ℝ → ℝ} {a w : ℝ}
    (h : Series E R a w) (m : (0:ℝ) ∈ E) :
    ((-a/(2*w) : ℝ) : UnitAddCircle) ∈ halfArc := by
  obtain ⟨j,⟨l,u⟩,_,_⟩ := h.locate m
  have p : 0 < 2*w := mul_pos (by norm_num) h.pos
  unfold atIndex at l u
  refine ⟨-a/(2*w)-j,⟨sub_pos.mpr ((lt_div_iff₀ p).mpr (by linarith)),
    sub_lt_iff_lt_add.mpr ((div_lt_iff₀ p).mpr (by linarith))⟩,?_⟩
  dsimp only
  rw [AddCircle.coe_sub,circle_int,sub_zero]

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} {A : Set (Phases H)} {R : Phases H → ℝ}

structure Striped (μ : Measure (Phases H)) (A : Set (Phases H)) (R : Phases H → ℝ)
    (g : H) (a : UnitAddCircle) : Prop where
  pos : 0 < speed g
  support : A =ᵐ[μ] stripeSet g a
  lines : ∃ w : ℝ, 0 < w ∧ speed g = 1/(2*w) ∧
    ∀ᵐ k ∂μ, ∃ b : ℝ, Series (traceSet (innerPhase A) k) (lineRank R k) b w ∧
      evaluate g k - a = ((-b/(2*w) : ℝ) : UnitAddCircle)

variable [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.WeaklyRegular]

theorem PhaseOrder.stripes (ord : PhaseOrder A R) (non : Varies μ A R) (ge : 1/2 ≤ μ.real A) :
    ∃ g : H, ∃ a : UnitAddCircle, Striped μ A R g a := by
  obtain ⟨w,p,b,m,s,t⟩ := ord.lines non ge
  obtain ⟨g,a,e,h⟩ := arc_eigen p m t
  have q : 0 < speed g := by rw [e]; positivity
  refine ⟨g,a,q,?_,w,p,e,?_⟩
  · have cap : μ (stripeSet g a) ≤ μ A :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
        ((stripe_cap μ q a).trans ge)
    refine ae_eq_of_ae_subset_of_measure_ge ?_ cap ord.meas.nullMeasurableSet (measure_ne_top _ _)
    change ∀ᵐ k ∂μ, k ∈ A → k ∈ stripeSet g a
    filter_upwards [s,h,inner_ae (μ := μ) ord.meas] with k z y d
    intro hk
    change evaluate g k - a ∈ halfArc
    rw [y]
    apply z.zero_arc
    change k + flow 0 ∈ innerPhase A
    rw [map_zero,add_zero]
    exact (Iff.of_eq d).mpr hk
  filter_upwards [s,h] with k z y
  exact ⟨b k,z,y⟩

end Erdos197.Limits

end
