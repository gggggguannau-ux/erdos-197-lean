import FixedEnds
import LineGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import PhaseStripes
import RankOrder
import StripeMotion
import TimeBalance

/-! ## Moving Colour -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label} [IsMarkovKernel κ]
    {W : Set (ℝ × Residues × Phases H)} {ν : Measure (ℝ × Residues × Phases H)}
    {p q : Residues} {c : Bool} {g : H} {a v : ℝ}

structure MovingColour (κ : Kernel (ℝ × Residues × Phases H) Label) (π : Measure (Phases H))
    (W : Set (ℝ × Residues × Phases H)) (c : Bool) (p : Residues) (g : H) (a v : ℝ) : Prop where
  motion : Motion π (colourSet κ W c p) (colourRank κ c p) g a v
  exact_share : ∀ᵐ t : ℝ, 0 < t → ∀ᵐ k ∂π, share κ c (t,p,k) =
    (stripeSet g ((a+speed g*(v*t) : ℝ) : UnitAddCircle)).indicator (fun _ ↦ (1:ℝ)) k

omit [IsMarkovKernel κ] in
theorem StripeRows.moving (s : StripeRows κ π W c p) (h : Sections κ ν W)
    (half : ∀ᵐ t : ℝ, 0 < t → mix κ π c p t = 1/2) :
    ∃ g a v, MovingColour κ π W c p g a v := by
  have o := h.time_order c p
  have rows : ∀ᵐ t : ℝ, 0 < t → HasStripe π (colourSet κ W c p) (colourRank κ c p) t := by
    filter_upwards [s,half] with t m u
    intro pt
    obtain ⟨e,f⟩ := m pt
    refine ⟨?_,e⟩
    have eq := integral_congr_ae f
    exact (eq.trans (integral_indicator_one (o.horizontal t).meas)).symm.trans (u pt)
  obtain ⟨g,a,v,b⟩ := o.motion rows
  refine ⟨g,a,v,b,?_⟩
  filter_upwards [s,b.moving] with t m u
  intro pt
  filter_upwards [(m pt).2,(u pt).support] with k e z
  rw [e]
  have r : k ∈ row (colourSet κ W c p) t ↔ k ∈ stripeSet g ((a+speed g*(v*t) : ℝ) : UnitAddCircle) := Iff.of_eq z
  by_cases m : k ∈ row (colourSet κ W c p) t
  · rw [Set.indicator_of_mem m,Set.indicator_of_mem (r.mp m)]
  rw [Set.indicator_of_notMem m,Set.indicator_of_notMem (mt r.mpr m)]

end Erdos197.Limits

end

/-! ## Moving Frame -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label}
    {W : Set (ℝ × Residues × Phases H)} {ν : Measure (ℝ × Residues × Phases H)}
    {p q : Residues} {c : Bool} {g : H} {a v : ℝ}

structure Frame (κ : Kernel (ℝ × Residues × Phases H) Label) (π : Measure (Phases H))
    (c : Bool) (p : Residues) (g : H) (a v : ℝ)
    (A : Set (Phases H)) (R : Phases H → ℝ) : Prop where
  order : PhaseOrder A R
  stripe : Striped π A R g a
  follows : ∀ᵐ t : ℝ, 0 < t → ∀ᵐ k ∂π, k ∈ A →
    share κ c (t,p,k+flow (v*t)) = 1 ∧ rating κ c (t,p,k+flow (v*t)) = R k

theorem MovingColour.frame (m : MovingColour κ π W c p g a v) (h : Sections κ ν W) :
    ∃ A R, Frame κ π c p g a v A R := by
  let E := colourSet κ W c p
  let R := colourRank κ c p
  have o : TimeOrder E R := h.time_order c p
  obtain ⟨x,xp,f⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioi.measure_pos volume (show (Set.Ioi (0:ℝ)).Nonempty from Set.nonempty_Ioi)).ne'
    (ae_restrict_of_ae m.motion.fixed)
  have s := f xp
  refine ⟨_,_,(o.shear v).horizontal x,s,?_⟩
  filter_upwards [m.motion.fixed,m.exact_share] with t u r
  intro pt
  have d := (measurePreserving_add_right π (flow (v*t))).quasiMeasurePreserving.ae (r pt)
  filter_upwards [s.support,(u pt).support,d,m.motion.along o] with k b e j l
  intro z
  have a' : k ∈ stripeSet g a := (Iff.of_eq b).mp z
  have i : (t,k+flow (v*t)) ∈ E := (Iff.of_eq e).mpr a'
  refine ⟨?_,l a' t i x z⟩
  have inside : k+flow (v*t) ∈ stripeSet g ((a+speed g*(v*t) : ℝ) : UnitAddCircle) := by
    change evaluate g (k+flow (v*t))-((a+speed g*(v*t) : ℝ) : UnitAddCircle) ∈ halfArc
    rw [map_add,eval_flow,AddCircle.coe_add,add_sub_add_right_eq_sub]
    exact a'
  exact j.trans (Set.indicator_of_mem inside _)

end Erdos197.Limits

end

/-! ## Frame Slice -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label}
    {W : Set (ℝ × Residues × Phases H)} {ν : Measure (ℝ × Residues × Phases H)}
    {p q : Residues} {c : Bool} {g : H} {a v : ℝ}

theorem MovingColour.slices (m : MovingColour κ π W c p g a v) (h : Sections κ ν W) :
    ∀ᵐ t : ℝ, 0 < t → Frame κ π c p g a v
      (row (shear v ⁻¹' colourSet κ W c p) t) (rowRank (colourRank κ c p ∘ shear v) t) := by
  obtain ⟨A,R,x⟩ := m.frame h
  filter_upwards [x.follows,m.motion.fixed] with t r b
  intro pt
  refine ⟨((h.time_order c p).shear v).horizontal t,b pt,?_⟩
  filter_upwards [x.follows] with y z
  intro py
  have eq := (b pt).support.trans x.stripe.support.symm
  filter_upwards [eq,r pt,z py] with k e i j
  intro u
  have w : k ∈ A := (Iff.of_eq e).mp u
  exact ⟨(j w).1,(j w).2.trans (i w).2.symm⟩

def PhaseLink (A B C : Set (Phases H)) (R T V : Phases H → ℝ) :=
  ∀ x ∈ A, ∀ z ∈ B, ∀ y ∈ C, y = 2 • z - x → Extreme (R x) (T z) (V y)

omit [BorelSpace (Phases H)] [Countable H] [Module ℚ H] in
theorem Sections.phase_link (h : Sections κ ν W) (c : Bool) (p q : Residues) (t : ℝ)
    (j : Phases H) :
    PhaseLink {k | (t,k+j) ∈ colourSet κ W c p} {k | (t,k+j) ∈ colourSet κ W c q}
      {k | (t,k+j) ∈ colourSet κ W c (2 • q-p)}
      (fun k ↦ colourRank κ c p (t,k+j)) (fun k ↦ colourRank κ c q (t,k+j))
      (fun k ↦ colourRank κ c (2 • q-p) (t,k+j)) := by
  intro x hx z hz y hy eq
  apply h.strong _ hx.1 _ hz.1 _ hy.1 _ c hx.2 hz.2 hy.2
  rw [two_smul,two_smul]
  apply Prod.ext
  · change t = t+t-t
    ring
  apply Prod.ext
  · rfl
  change y+j = z+j+(z+j)-(x+j)
  rw [eq,two_smul]
  abel

omit [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)] in
theorem PhaseLink.trace {A B C : Set (Phases H)} {R T V : Phases H → ℝ}
    (link : PhaseLink A B C R T V) (x z : Phases H) :
    Line.Link (traceSet A x) (traceSet B z) (traceSet C (2 • z-x))
      (lineRank R x) (lineRank T z) (lineRank V (2 • z-x)) := by
  intro u a v b t d e
  apply link (x+flow u) a (z+flow v) b (2 • z-x+flow t) d
  rw [show t = v+v-u by linarith,map_sub,map_add,two_smul,two_smul]
  abel

end Erdos197.Limits

end

/-! ## Label Side -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

theorem Extreme.lt_iff {r s t : ℝ} (h : Extreme r s t) : r < s ↔ t < s := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> intro <;> linarith

namespace Line
variable {X Z Y : Set ℝ} {R S T : ℝ → ℝ} (h : Link X Z Y R S T)
    {a b c w d f r s t u : ℝ}

include h in
theorem Link.impose (p : 0 < w) (q : 0 < d) (l : Labelled X R a w r)
    (m : Labelled Z S b d s) (ht : t ∈ Y) (i : t ∈ Set.Ioo (2*b-a-w) (2*b-a+2*d)) :
    Extreme r s (T t) := by
  let I := Set.Ioo (max a (2*b-t)) (min (a+w) (2*(b+d)-t))
  have n : I.Nonempty := Set.nonempty_Ioo.mpr (max_lt
    (lt_min (by linarith) (by linarith [i.2])) (lt_min (by linarith [i.1]) (by linarith)))
  obtain ⟨v,j,hv,hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume n).ne' (ae_restrict_of_ae (l.and (at_mid m t)))
  obtain ⟨k,e⟩ := max_lt_iff.mp j.1
  obtain ⟨x,y⟩ := lt_min_iff.mp j.2
  obtain ⟨vx,vr⟩ := hv ⟨k,x⟩
  obtain ⟨vz,vs⟩ := hm ⟨by linarith,by linarith⟩
  rw [← vr,← vs]
  exact h v vx _ vz t ht (by ring)

theorem Series.meet (g : Series (core Y) T c f) {l u : ℝ} (e : f < u-l) :
    ∃ t ∈ Y, t ∈ Set.Ioo l u := by
  by_contra! none
  have dj : Disjoint (core Y) (Set.Ioo l u) :=
    Set.disjoint_left.mpr fun _ hy ↦ none _ hy.1
  exact e.not_ge (g.max_gap (by linarith [g.pos]) dj)

include h in
theorem Link.same_side (p : 0 < w) (q : w < d) (e : f ≤ d)
    (l : Labelled X R a w r) (n : Labelled X R (a+2*w) w u)
    (m : Labelled Z S b d s) (g : Series (core Y) T c f) :
    r < s ↔ u < s := by
  obtain ⟨x,hx,i,j⟩ := g.meet (l := 2*b-a-w) (u := 2*b-a+2*d-2*w) (by linarith)
  exact (h.impose p (p.trans q) l m hx ⟨i,by linarith⟩).lt_iff.trans
    (h.impose p (p.trans q) n m hx ⟨by linarith,by linarith⟩).lt_iff.symm

end Line
end Erdos197.Limits

end

/-! ## Series Side -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

theorem Extreme.gt_iff {r s t : ℝ} (h : Extreme r s t) : s < r ↔ s < t := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> constructor <;> intro <;> linarith

namespace Line
variable {X Z Y : Set ℝ} {R S T : ℝ → ℝ} (h : Link X Z Y R S T)
    {a b c w d f r s t u : ℝ}

theorem Series.locate_rank (g : Series (core X) R a w) {x : ℝ} (m : x ∈ core X) :
    ∃ j : ℤ, Stripe (core X) R (R x) (atIndex a w j) w := by
  obtain ⟨j,i,_⟩ := g.locate m
  obtain ⟨z,l⟩ := g.runs j
  have v := l.order.fixed x ⟨m,by linarith [i.1,g.pos],by linarith [i.2,g.pos]⟩
  exact ⟨j,v.symm ▸ l⟩

include h

theorem Link.gt_side (p : 0 < w) (q : w < d) (e : f ≤ d)
    (l : Labelled X R a w r) (n : Labelled X R (a+2*w) w u)
    (m : Labelled Z S b d s) (g : Series (core Y) T c f) :
    s < r ↔ s < u := by
  obtain ⟨x,hx,i,j⟩ := g.meet (l := 2*b-a-w) (u := 2*b-a+2*d-2*w) (by linarith)
  exact (h.impose p (p.trans q) l m hx ⟨i,by linarith⟩).gt_iff.trans
    (h.impose p (p.trans q) n m hx ⟨by linarith,by linarith⟩).gt_iff.symm

theorem Link.series_side (q : w < d) (e : f ≤ d)
    (l : Series (core X) R a w) (m : Labelled Z S b d s) (g : Series (core Y) T c f) :
    (∀ x ∈ core X, R x < s) ∨ (∀ x ∈ core X, s < R x) := by
  let P (j : ℤ) (r : ℝ) := Stripe (core X) R r (atIndex a w j) w
  have step (j : ℤ) {r u : ℝ} (a' : P j r) (b' : P (j+1) u) :
      (r < s ↔ u < s) ∧ (s < r ↔ s < u) := by
    have n := b'.labelled l.tiling
    rw [show atIndex a w (j+1) = atIndex a w j+2*w by unfold atIndex; push_cast; ring] at n
    have t := a'.labelled l.tiling
    exact ⟨h.same_side l.pos q e t n m g,h.gt_side l.pos q e t n m g⟩
  obtain ⟨r,u,ne,i,k⟩ := l.chart 0
  have nr : r ≠ s := by
    intro eq
    have t := step 0 i k
    rcases lt_or_gt_of_ne ne with z|z
    · exact eq.symm.not_lt (t.2.mpr (eq.symm.trans_lt z))
    exact eq.not_lt (t.1.mpr (z.trans_eq eq))
  have all (j : ℤ) : ∀ v, P j v → (r < s ↔ v < s) ∧ (s < r ↔ s < v) := by
    induction j using Int.induction_on with
    | zero =>
      intro v nv
      have d := step 0 i k
      have y := step 0 nv k
      exact ⟨d.1.trans y.1.symm,d.2.trans y.2.symm⟩
    | succ j ih =>
      intro v nv
      obtain ⟨b,p⟩ := l.runs j
      have t := ih b p
      have j' := step j p nv
      exact ⟨t.1.trans j'.1,t.2.trans j'.2⟩
    | pred j ih =>
      intro v nv
      obtain ⟨b,p⟩ := l.runs (-(j:ℤ))
      have t := ih b p
      have j' := step (-(j:ℤ)-1) nv (u := b) (by rw [sub_add_cancel]; exact p)
      exact ⟨t.1.trans j'.1.symm,t.2.trans j'.2.symm⟩
  rcases lt_or_gt_of_ne nr with t|t
  · left
    intro x hx
    obtain ⟨j,jx⟩ := l.locate_rank hx
    exact (all j _ jx).1.mp t
  right
  intro x hx
  obtain ⟨j,jx⟩ := l.locate_rank hx
  exact (all j _ jx).2.mp t

end Line
end Erdos197.Limits

end

/-! ## All Cuts -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {X : Type} [MeasurableSpace X] (μ : Measure X) (A : Set X) (R : X → ℝ)

def BelowAll (r : ℝ) := ∀ᵐ x ∂μ, x ∈ A → r < R x
def AboveAll (r : ℝ) := ∀ᵐ x ∂μ, x ∈ A → R x < r

theorem below_simultaneous :
    ∀ᵐ x ∂μ, x ∈ A → ∀ r, BelowAll μ A R r → r < R x := by
  by_cases h : ∃ m, BelowAll μ A R m ∧ ∀ r, BelowAll μ A R r → r ≤ m
  · obtain ⟨m,w,b⟩ := h
    unfold BelowAll at w
    filter_upwards [w] with x e
    exact fun a r t ↦ (b r t).trans_lt (e a)
  have rational (q : ℚ) : ∀ᵐ x ∂μ, BelowAll μ A R q → x ∈ A → (q:ℝ) < R x := by
    by_cases b : BelowAll μ A R q
    · unfold BelowAll at b
      exact b.mono fun _ i _ ↦ i
    exact Eventually.of_forall fun _ n ↦ (b n).elim
  filter_upwards [ae_all_iff.mpr rational] with x j
  intro a r t
  have more : ∃ z, BelowAll μ A R z ∧ r < z := by
    by_contra! fail
    exact h ⟨r,t,fail⟩
  obtain ⟨z,g,e⟩ := more
  obtain ⟨q,m,n⟩ := exists_rat_btwn e
  apply m.trans (j q _ a)
  unfold BelowAll at g ⊢
  exact g.mono fun _ v f ↦ n.trans (v f)

theorem above_simultaneous :
    ∀ᵐ x ∂μ, x ∈ A → ∀ r, AboveAll μ A R r → R x < r := by
  filter_upwards [below_simultaneous μ A (fun x ↦ -R x)] with x b
  intro a r t
  apply neg_lt_neg_iff.mp
  apply b a (-r)
  unfold AboveAll at t
  exact t.mono fun _ v f ↦ neg_lt_neg (v f)

end Erdos197.Limits

end

/-! ## Test Line -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A B C : Set (Phases H)} {R S T : Phases H → ℝ}
    {g h i : H} {a b c : UnitAddCircle} {d : Phases H}

theorem core_hit (ma : MeasurableSet A) (mn : MeasurableSet B) (ne : μ (A ∩ B) ≠ 0) :
    ∀ᵐ x ∂μ, ∃ t ∈ core (traceSet A x), x+flow t ∈ B := by
  let _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  filter_upwards [flow_after (ma.inter mn) ne 0] with x hx
  obtain ⟨t,⟨_,i⟩,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hx
    (ae_restrict_of_ae (core_ae (trace_meas ma x)))
  exact ⟨t,(Iff.of_eq e).mpr i.1,i.2⟩

theorem test_above (ma : MeasurableSet A) (mr : Measurable R) (r : ℝ) :
    ∀ᵐ x ∂μ, (∀ t ∈ core (traceSet A x), lineRank R x t < r) → AboveAll μ A R r := by
  by_cases p : AboveAll μ A R r
  · exact Eventually.of_forall fun _ _ ↦ p
  have ne : μ (A ∩ {k | r ≤ R k}) ≠ 0 := by
    intro n
    apply p
    simp only [AboveAll,ae_iff,not_forall,exists_prop,not_lt]
    exact n
  filter_upwards [core_hit ma (measurableSet_le measurable_const mr) ne] with x w
  obtain ⟨t,h,e⟩ := w
  exact fun u ↦ (not_lt.mpr e (u t h)).elim

theorem test_below (ma : MeasurableSet A) (mr : Measurable R) (r : ℝ) :
    ∀ᵐ x ∂μ, (∀ t ∈ core (traceSet A x), r < lineRank R x t) → BelowAll μ A R r := by
  by_cases p : BelowAll μ A R r
  · exact Eventually.of_forall fun _ _ ↦ p
  have ne : μ (A ∩ {k | R k ≤ r}) ≠ 0 := by
    intro n
    apply p
    simp only [BelowAll,ae_iff,not_forall,exists_prop,not_lt]
    exact n
  filter_upwards [core_hit ma (measurableSet_le mr measurable_const) ne] with x w
  obtain ⟨t,h,e⟩ := w
  exact fun u ↦ (not_lt.mpr e (u t h)).elim

end Erdos197.Limits

end

/-! ## Phase Separate -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A B C : Set (Phases H)} {R S T : Phases H → ℝ}
    {g h i : H} {a b c : UnitAddCircle} {d : Phases H}

omit [μ.IsAddHaarMeasure] in
theorem Striped.at_zero [μ.IsAddLeftInvariant] (y : Striped μ B S h b) (m : MeasurableSet B) :
    ∀ᵐ z ∂μ, z ∈ B → ∃ l, Labelled (traceSet B z) (lineRank S z) l (width h) (S z) := by
  filter_upwards [y.charts m,inner_ae (μ := μ) m] with z u v
  intro k
  obtain ⟨_,_,f⟩ := u
  obtain ⟨j,w⟩ := f.locate_rank (x := 0) ((Iff.of_eq v).mpr k)
  have e : lineRank S z 0 = S z := by simp [lineRank]
  rw [e] at w
  exact ⟨_,w.labelled f.tiling⟩

theorem PhaseLink.separate (l : PhaseLink A B C R S T)
    (x : Striped μ A R g a) (y : Striped μ B S h b) (z : Striped μ C T i c)
    (ma : MeasurableSet A) (mb : MeasurableSet B) (mc : MeasurableSet C)
    (mr : Measurable R) (lt : width g < width h) (le : width i ≤ width h) :
    ∀ᵐ k ∂μ, k ∈ B → AboveAll μ A R (S k) ∨ BelowAll μ A R (S k) := by
  filter_upwards [y.at_zero mb] with k j
  intro m
  obtain ⟨u,sk⟩ := j m
  have yc := (Measure.measurePreserving_sub_left μ (2 • k)).quasiMeasurePreserving.ae (z.charts mc)
  obtain ⟨v,⟨_,_,X⟩,⟨_,_,Y⟩,hi,lo⟩ :=
    ((x.charts ma).and (yc.and ((test_above (μ := μ) ma mr (S k)).and
      (test_below (μ := μ) ma mr (S k))))).exists
  exact ((l.trace v k).series_side lt le X sk Y).imp hi lo

end Erdos197.Limits

end

/-! ## Double Meet -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter

variable {X Z : Set ℝ} {R S : ℝ → ℝ} {a b w d s : ℝ}

theorem Series.find_ae (h : Series (core X) R a w) {l u : ℝ} (q : w < u-l)
    {P : ℝ → Prop} (m : ∀ᵐ x : ℝ, P x) :
    ∃ x ∈ X, x ∈ Set.Ioo l u ∧ P x := by
  obtain ⟨x,t,i⟩ : ∃ x ∈ core X, x ∈ Set.Ioo l u := by
    by_contra! n
    have dj : Disjoint (core X) (Set.Ioo l u) := Set.disjoint_left.mpr (fun _ hx ↦ n _ hx)
    exact q.not_ge (h.max_gap (by linarith [h.pos]) dj)
  obtain ⟨y,⟨e,j⟩,k⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (h.tiling.right x t u i.2)
    (ae_restrict_of_ae m)
  exact ⟨y,e.1,⟨i.1.trans j.1,j.2⟩,k⟩

theorem Series.double_meet (h : Series (core X) R a w) (q : w < d)
    (m : Labelled Z S b d s) {P Q : ℝ → Prop}
    (f : ∀ᵐ x : ℝ, P x) (g : ∀ᵐ z : ℝ, Q z) :
    ∃ z ∈ Z, S z = s ∧ 2*z ∈ X ∧ P (2*z) ∧ Q z := by
  obtain ⟨x,hx,i,p,u,v⟩ := h.find_ae (l := 2*b) (u := 2*(b+d)) (by linarith [h.pos])
    (f.and (at_mid (m.and g) 0))
  obtain ⟨hz,e⟩ := u ⟨by linarith [i.1],by linarith [i.2]⟩
  refine ⟨_,hz,e,?_⟩
  rw [show 2*((0+x)/2) = x by ring]
  exact ⟨hx,p,v⟩

end Erdos197.Limits.Line

end

/-! ## Shift All -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A B C : Set (Phases H)} {R S T : Phases H → ℝ}
    {g h i : H} {a b c : UnitAddCircle} {d : Phases H}

theorem shift_all {P : Phases H → Prop} (h : ∀ᵐ k ∂μ, P k) :
    ∀ᵐ k ∂μ, ∀ᵐ t : ℝ, P (k+flow t) := by
  obtain ⟨N,m,n,w⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have z : ∀ᵐ k ∂μ, k ∈ Nᶜ := by simpa [ae_iff] using w
  filter_upwards [flow_ae n.compl z] with k e
  filter_upwards [e] with t a
  exact Classical.byContradiction fun bad ↦ a (m bad)

theorem PhaseLink.transfer (l : PhaseLink A B C R S T)
    (x : Striped μ A R g a) (ma : MeasurableSet A)
    {z : Phases H} {q r : ℝ} (lt : width g < r)
    (sz : Labelled (traceSet B z) (lineRank S z) q r (S z))
    (s : AboveAll μ A R (S z)) : AboveAll μ C T (S z) := by
  have mp := (Measure.measurePreserving_sub_left μ (2 • z)).quasiMeasurePreserving
  unfold AboveAll at s ⊢
  filter_upwards [mp.ae (x.charts ma),mp.ae (shift_all s)] with y u v
  intro hy
  obtain ⟨_,_,j⟩ := u
  obtain ⟨t,hz,e,m,p,_⟩ := j.double_meet lt sz v (Eventually.of_forall fun _ ↦ True.intro)
  have f := (l.trace (2 • z-y) z) (2*t) m t hz 0 (by
    change 2 • z - (2 • z-y) + flow 0 ∈ C
    rw [sub_sub_cancel,map_zero,add_zero]
    exact hy) (by ring)
  rw [e,sub_sub_cancel,show lineRank T y 0 = T y by simp [lineRank]] at f
  exact f.lt_iff.mp (p m)

end Erdos197.Limits

end

/-! ## Velocity Hit -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

theorem scale_ae_real {P : ℝ → Prop} (h : ∀ᵐ t : ℝ, P t) {c : ℝ} (n : c ≠ 0) :
    ∀ᵐ t : ℝ, P (c*t) := by
  apply ae_of_ae_map (measurable_const_mul _).aemeasurable
  rw [Real.map_volume_mul_left n]
  apply ae_iff.mpr
  rw [Measure.smul_apply,ae_iff.mp h,smul_zero]

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddLeftInvariant]
    {A B : Set (Phases H)} {d : Phases H} {c : ℝ}

theorem twice_preserving (π : Measure (Phases H)) [IsProbabilityMeasure π] [π.IsAddLeftInvariant]
    (d : Phases H) : MeasurePreserving (fun k : Phases H ↦ 2 • k-d) π π := by
  refine ⟨?_,twice_phase_map π d⟩
  simp only [two_smul]
  exact (measurable_id.add measurable_id).sub measurable_const

theorem velocity_zero [π.WeaklyRegular] (ma : MeasurableSet A) (mb : MeasurableSet B)
    (pa : π A ≠ 0) (pb : π B ≠ 0)
    (miss : ∀ᵐ t : ℝ, 0 < t → ∀ᵐ k ∂π, k ∈ A → 2 • k-d+flow (c*t) ∉ B) :
    c = 0 := by
  by_contra ne
  have m : Measurable (fun z : ℝ × Phases H ↦ 2 • z.2-d+flow (c*z.1)) :=
    ((twice_preserving π d).measurable.comp measurable_snd).add
      (flow_continuous.measurable.comp (measurable_const.mul measurable_fst))
  have n : MeasurableSet {z : ℝ × Phases H | 0 < z.1 → z.2 ∈ A →
      2 • z.2-d+flow (c*z.1) ∉ B} :=
    MeasurableSet.imp (measurable_fst measurableSet_Ioi)
      (MeasurableSet.imp (measurable_snd ma) (m mb).compl)
  have none : ∀ᵐ t : ℝ, ∀ᵐ k ∂π, 0 < t → k ∈ A → 2 • k-d+flow (c*t) ∉ B := by
    filter_upwards [miss] with t h
    by_cases ht : 0 < t
    · exact (h ht).mono fun _ y _ ↦ y
    exact Eventually.of_forall fun _ r ↦ (ht r).elim
  have h := (twice_preserving π d).quasiMeasurePreserving.ae (flow_rays mb pb)
  obtain ⟨k,a,b,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pa
    (ae_restrict_of_ae (h.and ((Measure.ae_ae_comm n).mp none)))
  have f := scale_ae_real e (inv_ne_zero ne)
  simp only [mul_inv_cancel_left₀ ne] at f
  rcases lt_or_gt_of_ne ne with l|r
  · obtain ⟨t,⟨i,j⟩,w⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (b 0).2
      (ae_restrict_of_ae f)
    exact w (mul_pos_of_neg_of_neg (inv_lt_zero.mpr l) i) a j
  obtain ⟨t,⟨i,j⟩,w⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (b 0).1
    (ae_restrict_of_ae f)
  exact w (mul_pos (inv_pos.mpr r) i) a j

end Erdos197.Limits

end

/-! ## Frame Cross -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label}
    {A B : Set (Phases H)} {R T : Phases H → ℝ}
    {d : Phases H} {g' : H} {b u : ℝ}
    {p q : Residues} {c : Bool} {g : H} {a v : ℝ}

def RanksBelow (π : Measure (Phases H)) (A B : Set (Phases H)) (R T : Phases H → ℝ)
    (d : Phases H) : Prop :=
  ∀ᵐ k ∂π, k ∈ A → 2 • k-d ∈ B → T (2 • k-d) ≤ R k

namespace Cross
variable (h : Cross κ π c p q d)
    (x : Frame κ π c p g a v A R) (y : Frame κ π c q g' b u B T)
include h x y

theorem frames :
    ∀ᵐ t : ℝ, 0 < t → ∀ᵐ k ∂π, k ∈ A →
      2 • k-d+flow (2*(v-u)*t) ∈ B → T (2 • k-d+flow (2*(v-u)*t)) ≤ R k := by
  unfold Cross at h
  have e := twice_ae ((ae_restrict_iff' measurableSet_Ioi).mpr y.follows)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (Measure.ae_ae_of_ae_prod h),
    x.follows,(ae_restrict_iff' measurableSet_Ioi).mp e] with t h' fx fy
  intro pt
  have m := (measurePreserving_add_right π (flow (v*t))).quasiMeasurePreserving.ae (h' pt)
  have n := (twice_preserving π d).quasiMeasurePreserving.ae
    ((measurePreserving_add_right π (flow (2*(v-u)*t))).quasiMeasurePreserving.ae (fy pt))
  filter_upwards [fx pt,n,m] with k l r j
  intro ak bk
  obtain ⟨lx,rx⟩ := l ak
  obtain ⟨ly,ry⟩ := r bk
  have eq : 2 • (k+flow (v*t))-d = 2 • k-d+flow (2*(v-u)*t)+flow (u*(2*t)) := by
    rw [add_assoc,← map_add,show 2*(v-u)*t+u*(2*t) = v*t+v*t by ring,map_add,two_smul,two_smul]
    abel
  change rating κ c (t,p,k+flow (v*t)) < rating κ c (2*t,q,2 • (k+flow (v*t))-d) →
    share κ c (t,p,k+flow (v*t)) + share κ c (2*t,q,2 • (k+flow (v*t))-d) ≤ 1 at j
  rw [eq,lx,ly,rx,ry] at j
  exact le_of_not_gt fun lt ↦ (by norm_num : ¬ (1:ℝ)+1 ≤ 1) (j lt)

theorem aligned (eq : v = u) : RanksBelow π A B R T d := by
  obtain ⟨t,pt,f⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioi.measure_pos volume (show (Set.Ioi (0:ℝ)).Nonempty from Set.nonempty_Ioi)).ne'
    (ae_restrict_of_ae (h.frames x y))
  unfold RanksBelow
  simpa only [eq,sub_self,mul_zero,zero_mul,map_zero,add_zero] using f pt

end Cross
end Erdos197.Limits

end

/-! ## Rank Side -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A B C : Set (Phases H)} {R S T : Phases H → ℝ}
    {g h i : H} {a b c : UnitAddCircle} {d : Phases H}

theorem RanksBelow.not_low (cmp : RanksBelow μ B A S R d)
    (x : Striped μ A R g a) (y : Striped μ B S h b)
    (ma : MeasurableSet A) (mb : MeasurableSet B) (lt : width g < width h) :
    ∀ᵐ z ∂μ, z ∈ B → ¬ BelowAll μ A R (S z) := by
  have mp := (twice_preserving μ d).quasiMeasurePreserving
  unfold RanksBelow at cmp
  filter_upwards [y.at_zero mb,shift_all cmp,mp.ae (x.charts ma),
    mp.ae (shift_all (below_simultaneous μ A R))] with z i f ⟨_,_,u⟩ w
  intro bz low
  obtain ⟨q,m⟩ := i bz
  obtain ⟨t,hz,e,hx,v,k⟩ := u.double_meet lt m w f
  have eq : 2 • (z+flow t)-d = 2 • z-d+flow (2*t) := by
    rw [two_smul,two_smul,two_mul,map_add]
    abel
  specialize k hz
  rw [eq] at k
  exact (v hx _ low).not_ge ((k hx).trans_eq e)

theorem PhaseLink.ordered (l : PhaseLink A B C R S T)
    (x : Striped μ A R g a) (y : Striped μ B S h b) (z : Striped μ C T i c)
    (ma : MeasurableSet A) (mb : MeasurableSet B) (mc : MeasurableSet C)
    (mr : Measurable R) (lt : width g < width h) (le : width i ≤ width h)
    (cmp : RanksBelow μ B A S R d) :
    ∀ᵐ k ∂μ, k ∈ B → AboveAll μ A R (S k) ∧ AboveAll μ C T (S k) := by
  filter_upwards [l.separate x y z ma mb mc mr lt le,cmp.not_low x y ma mb lt,
    y.at_zero mb] with k p q j
  intro m
  have e := (p m).resolve_right (q m)
  obtain ⟨_,f⟩ := j m
  exact ⟨e,l.transfer x ma lt f e⟩

end Erdos197.Limits

end

/-! ## Arc Boundary -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

theorem off_arc {x : UnitAddCircle} (l : x ≠ 0) (r : x ≠ ((1/2:ℝ) : UnitAddCircle))
    (n : x ∉ halfArc) : x-((1/2:ℝ) : UnitAddCircle) ∈ halfArc := by
  obtain ⟨u,p,q,rfl⟩ := circle_lift x
  have t : 0 < u := p.lt_of_ne (fun e ↦ l (by rw [← e]; simp))
  have a : 1/2 < u := by
    rcases lt_trichotomy u (1/2) with h|h|h
    · exact (n ⟨u,⟨t,h⟩,rfl⟩).elim
    · exact (r (by rw [h])).elim
    exact h
  exact ⟨u-1/2,⟨by linarith,by linarith⟩,AddCircle.coe_sub _ _ _⟩

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    (μ : Measure (Phases H)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] {g : H}

theorem evaluation_avoids (p : 0 < speed g) (a : UnitAddCircle) :
    ∀ᵐ k ∂μ, evaluate g k ≠ a := by
  have q : ∀ᵐ k ∂μ, ∀ᵐ t : ℝ, evaluate g (k+flow t) ≠ a := by
    apply Eventually.of_forall
    intro k
    obtain ⟨u,_,_,e⟩ := circle_lift (a-evaluate g k)
    have z := (Set.countable_range (fun j : ℤ ↦ (u+j)/speed g)).measure_zero volume
    apply ae_iff.mpr
    apply measure_mono_null _ z
    intro t ht
    have b : evaluate g (k+flow t) = a := not_not.mp ht
    have h : ((speed g*t-u : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub,e,← eval_flow,← b,map_add]
      abel
    obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
    rw [zsmul_eq_mul,mul_one] at hj
    exact ⟨j,(div_eq_iff p.ne').mpr (by linarith)⟩
  have m : MeasurableSet {z : Phases H × ℝ | evaluate g (z.1+flow z.2) ≠ a} :=
    (measurableSet_eq_fun ((evaluate_continuous g).comp
      (continuous_fst.add (flow_continuous.comp continuous_snd))).measurable measurable_const).compl
  obtain ⟨t,v⟩ := ((Measure.ae_ae_comm m).mp q).exists
  filter_upwards [(measurePreserving_add_right μ (-flow t)).quasiMeasurePreserving.ae v] with k hk
  simpa only [add_assoc,neg_add_cancel,add_zero] using hk

theorem stripe_complement (p : 0 < speed g) (a : UnitAddCircle) :
    ∀ᵐ k ∂μ, k ∉ stripeSet g a → k ∈ stripeSet g (a+((1/2:ℝ) : UnitAddCircle)) := by
  filter_upwards [evaluation_avoids μ p a,evaluation_avoids μ p (((1/2:ℝ) : UnitAddCircle)+a)] with k l r
  intro n
  change evaluate g k - (a+((1/2:ℝ) : UnitAddCircle)) ∈ halfArc
  rw [← sub_sub]
  exact off_arc (sub_ne_zero.mpr l) (fun e ↦ r (sub_eq_iff_eq_add.mp e)) n

end Erdos197.Limits

end

/-! ## Forced Double -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A B C : Set (Phases H)} {R S T : Phases H → ℝ}
    {g h i : H} {a b c : UnitAddCircle} {d : Phases H}

theorem RanksBelow.no_overlap (e : RanksBelow μ A B R S d)
    (ord : ∀ᵐ k ∂μ, k ∈ B → AboveAll μ A R (S k)) :
    ∀ᵐ k ∂μ, k ∈ A → 2 • k-d ∉ B := by
  unfold RanksBelow at e
  filter_upwards [e,(twice_preserving μ d).quasiMeasurePreserving.ae ord,
    above_simultaneous μ A R] with k f j m
  exact fun x y ↦ (m x _ (j y)).not_ge (f x y)

theorem Striped.forced_double (x : Striped μ A R g a) (y : Striped μ B S h b)
    (ma : MeasurableSet A) (n : μ A ≠ 0)
    (e : ∀ᵐ k ∂μ, k ∈ A → 2 • k-d ∉ B) : g = 2 • h := by
  have w := (twice_preserving μ d).quasiMeasurePreserving
  have p : 0 < speed (2 • h) := by rw [two_smul,map_add]; exact add_pos y.pos y.pos
  let z := b+evaluate h d
  have cut : A ≤ᵐ[μ] stripeSet (2 • h) (z+((1/2 : ℝ) : UnitAddCircle)) := by
    filter_upwards [e,w.ae y.support,stripe_complement μ p z] with k f j l
    intro i
    apply l
    intro m
    apply f i
    apply (Iff.of_eq j).mpr
    change evaluate h (2 • k-d)-b ∈ halfArc
    change evaluate (2 • h) k-z ∈ halfArc at m
    have u : evaluate (2 • h) k = evaluate h k + evaluate h k := by
      rw [two_smul]
      exact k.property.2 _ _
    rw [two_smul,map_sub,map_add,← u,sub_sub,add_comm (evaluate h d)]
    exact m
  exact (x.identify ma n p (ae_le_set.mp cut)).1

end Erdos197.Limits

end

/-! ## Stripe Varies -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {A : Set (Phases H)} {R : Phases H → ℝ} {g : H} {a : UnitAddCircle}

theorem Line.Labelled.unique {E : Set ℝ} {F : ℝ → ℝ} {b w r s : ℝ}
    (x : Labelled E F b w r) (p : 0 < w)
    (y : ∀ᵐ t : ℝ, t ∈ E → F t = s) : r = s := by
  obtain ⟨t,i,m,n⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr (show b < b+w by linarith))).ne'
    (ae_restrict_of_ae (x.and y))
  exact (m i).2.symm.trans (n (m i).1)

theorem Striped.varies (s : Striped μ A R g a) (m : MeasurableSet A) (n : Measurable R) :
    Varies μ A R := by
  rintro ⟨r,h⟩
  have v := flow_ae (MeasurableSet.imp m (measurableSet_eq_fun n measurable_const)) h
  obtain ⟨w,p,_,f⟩ := s.lines
  obtain ⟨k,i,b,j,_⟩ := (v.and f).exists
  rw [trace_inner m] at j
  obtain ⟨u,t,d,l,q⟩ := j.chart 0
  exact d (((l.labelled j.tiling).unique p i).trans ((q.labelled j.tiling).unique p i).symm)

end Erdos197.Limits

end

/-! ## Phase Cell -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label}
    {W : Set (ℝ × Residues × Phases H)} {ν : Measure (ℝ × Residues × Phases H)}
    {p q : Residues} {c : Bool} {g : H} {a v : ℝ}

def direction (κ : Kernel (ℝ × Residues × Phases H) Label) (π : Measure (Phases H))
    (W : Set (ℝ × Residues × Phases H)) (c : Bool) (g : H) :=
  {p : Residues | 0 < speed g ∧ ∀ᵐ t : ℝ, 0 < t →
    t ∈ inCell π (colourSet κ W c p) g 0 1}

theorem direction_meas (m : MeasurableSet W) :
    MeasurableSet (direction κ π W c g) := by
  by_cases pg : 0 < speed g
  · let D (z : Residues × ℝ) (y : ℝ) :=
      π.real (row (colourSet κ W c z.1) z.2 \ stripeSet g y)
    have n : MeasurableSet {z : Residues × ℝ | ∃ y ∈ Set.Icc (0:ℝ) 1, D z y = 0} := by
      apply measurable_exact_fit (D := D) _ (fun z ↦ distance_continuous π pg
        (row (colourSet κ W c z.1) z.2)) (fun _ _ ↦ measureReal_nonneg)
        isCompact_Icc (Set.nonempty_Icc.mpr zero_le_one)
      intro y
      have f : Measurable (fun z : (Residues × ℝ) × Phases H ↦ (z.1.2,z.1.1,z.2)) :=
        measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
      exact (measurable_measure_prodMk_left (ν := π)
        (((f m).inter (measurableSet_lt measurable_const ((measurable_share κ c).comp f))).diff
          (measurable_snd (stripe_open g y).measurableSet))).ennreal_toReal
    have r : MeasurableSet {z : Residues × ℝ | 0 < z.2 → ∃ y ∈ Set.Icc (0:ℝ) 1, D z y = 0} :=
      MeasurableSet.imp (measurable_snd measurableSet_Ioi) n
    simp only [direction,pg,true_and,ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) r.compl) measurable_const
  simp [direction,pg]

omit [MeasurableSpace Residues] in
theorem Striped.nonempty_row {A : Set (Phases H)} {R : Phases H → ℝ} {u : UnitAddCircle}
    (s : Striped π A R g u) (m : MeasurableSet A) (r : Measurable R) : π A ≠ 0 := by
  obtain ⟨_,n,_⟩ := (s.varies m r).cut
  exact fun e ↦ n (measure_mono_null (fun _ i ↦ i.1) e)

theorem MovingColour.direction_iff (w : MovingColour κ π W c p g a v) (h : Sections κ ν W)
    (i : H) : p ∈ direction κ π W c i ↔ i = g := by
  have o := h.time_order c p
  constructor
  · rintro ⟨pos,s⟩
    obtain ⟨t,pt,m,f⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_Ioi.measure_pos volume (show (Set.Ioi (0:ℝ)).Nonempty from Set.nonempty_Ioi)).ne'
      (ae_restrict_of_ae (w.motion.moving.and s))
    have b := m pt
    obtain ⟨y,_,e⟩ := f pt
    have n := b.nonempty_row (o.horizontal t).meas (o.horizontal t).rank
    exact (b.identify (o.horizontal t).meas n pos
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp e)).1.symm
  rintro rfl
  refine ⟨w.motion.pos,?_⟩
  filter_upwards [w.motion.moving] with t m
  intro pt
  obtain ⟨y,l,r,e⟩ := circle_lift ((a+speed i*(v*t) : ℝ) : UnitAddCircle)
  refine ⟨y,⟨l,r.le⟩,?_⟩
  rw [e,measureReal_def,ae_le_set.mp (show row (colourSet κ W c p) t ≤ᵐ[π]
    stripeSet i ((a+speed i*(v*t) : ℝ) : UnitAddCircle) from (m pt).support.le),ENNReal.toReal_zero]

end Erdos197.Limits

end

/-! ## Half Overlap -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    (π : Measure (Phases H)) [IsProbabilityMeasure π] [π.IsAddLeftInvariant]

theorem complement_overlap {g : H} (p : 0 < speed g) (a b : UnitAddCircle) (d : Phases H) :
    ¬ (∀ᵐ k ∂π, k ∉ stripeSet g a → 2 • k-d ∈ stripeSet g b) := by
  intro h
  let j := flow (H := H) ((1/2)/speed g)
  have e : evaluate g j = ((1/2:ℝ) : UnitAddCircle) := by
    unfold j
    rw [eval_flow,mul_div_cancel₀ _ p.ne']
  have s : evaluate g (2 • j) = 0 := by
    rw [two_smul,map_add,e,← AddCircle.coe_add,show (1/2:ℝ)+1/2 = (1:ℤ) by norm_num]
    exact circle_int 1
  have all : ∀ᵐ k ∂π, 2 • k-d ∈ stripeSet g b := by
    filter_upwards [h,(measurePreserving_add_right π j).quasiMeasurePreserving.ae h] with k u v
    by_cases m : k ∈ stripeSet g a
    · have n : k+j ∉ stripeSet g a := by
        intro f
        change evaluate g (k+j)-a ∈ halfArc at f
        rw [map_add,e,add_sub_right_comm] at f
        exact halfArc_disjoint m f
      have z := v n
      change evaluate g (2 • (k+j)-d)-b ∈ halfArc at z
      rw [smul_add,add_sub_right_comm,map_add,s,add_zero] at z
      exact z
    exact u m
  have m : Measurable (fun k : Phases H ↦ 2 • k-d) := by
    simp only [two_smul]
    exact (measurable_id.add measurable_id).sub measurable_const
  have full : ∀ᵐ k ∂π, k ∈ stripeSet g b := by
    rw [← twice_phase_map π d]
    exact (ae_map_iff m.aemeasurable (stripe_open g b).measurableSet).mpr all
  have sub : Set.univ ≤ᵐ[π] stripeSet g b := full.mono fun _ x _ ↦ x
  have le := measure_mono_ae sub
  rw [measure_univ] at le
  have q := ENNReal.toReal_mono (measure_ne_top _ _) le
  rw [ENNReal.toReal_one] at q
  have z := stripe_cap π p b
  rw [measureReal_def] at z
  linarith

end Erdos197.Limits

end

/-! ## Fixed Comparison -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label} [IsMarkovKernel κ]
    {W : Set (ℝ × Residues × Phases H)} {ν : Measure (ℝ × Residues × Phases H)}
    {p q : Residues} {c : Bool} {g : H} {a v : ℝ}
    {r s b u : ℝ} {d : Phases H}

theorem Cross.fixed_le (h : Cross κ π c p q d)
    (fr : FixedRank κ π c p (Set.Ioi 0) r)
    (fs : FixedRank κ π c q (Set.Ioi 0) s)
    (x : MovingColour κ π W (!c) p g a v)
    (y : MovingColour κ π W (!c) q g b u) : s ≤ r := by
  by_contra! lt
  unfold Cross at h
  unfold FixedRank at fr fs
  have left := (ae_restrict_iff' measurableSet_Ioi).mpr x.exact_share
  have right := twice_ae ((ae_restrict_iff' measurableSet_Ioi).mpr y.exact_share)
  obtain ⟨t,pt,l,m,f⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioi.measure_pos volume (show (Set.Ioi (0:ℝ)).Nonempty from Set.nonempty_Ioi)).ne'
    (left.and (right.and (Measure.ae_ae_of_ae_prod (h.and (fr.and (phase_ae π d fs))))))
  have map : MeasurePreserving (fun k : Phases H ↦ 2 • k-d) π π := by
    refine ⟨?_,twice_phase_map π d⟩
    simp only [two_smul]
    exact (measurable_id.add measurable_id).sub measurable_const
  apply complement_overlap π x.motion.pos ((a+speed g*(v*t) : ℝ) : UnitAddCircle)
    ((b+speed g*(u*(2*t)) : ℝ) : UnitAddCircle) d
  filter_upwards [l,map.quasiMeasurePreserving.ae m,f] with k e z h'
  intro n
  by_contra w
  rw [Set.indicator_of_notMem n] at e
  change share κ (!c) (2*t,q,2 • k-d) =
    (stripeSet g ((b+speed g*(u*(2*t)) : ℝ) : UnitAddCircle)).indicator (fun _ ↦ (1:ℝ)) (2 • k-d) at z
  rw [Set.indicator_of_notMem w] at z
  have qx := share_add κ c (t,p,k)
  have qy := share_add κ c (2*t,q,2 • k-d)
  rw [e,add_zero] at qx
  rw [z,add_zero] at qy
  obtain ⟨cmp,rx,ry⟩ := h'
  have er : rating κ c (t,p,k) = r := rx pt (by rw [qx]; norm_num)
  have es : rating κ c (2*t,q,2 • k-d) = s :=
    ry (show 0 < 2*t by exact mul_pos (by norm_num) pt) (by change 0 < share κ c (2*t,q,2 • k-d); rw [qy]; norm_num)
  have cl : share κ c (t,p,k) + share κ c (2*t,q,2 • k-d) ≤ 1 :=
    cmp (er.trans_lt (lt.trans_eq es.symm))
  linarith

end Erdos197.Limits

end

/-! ## Both Moving -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem no_fixed_other {W : Set (ℝ × Residues × Phases S.phase)} (c : Bool) :
    let _ : Countable S.phase := S.small
    ∀ᵐ p ∂μ, ∀ g a v, MovingColour (S.labels w hu) π W (!c) p g a v →
      ¬ ∃ r, FixedRank (S.labels w hu) π c p (Set.Ioi 0) r := by
  intro small
  obtain ⟨P,hp,cross⟩ := S.crossing hu μ π
  apply ae_all_iff.mpr
  intro g
  let D (p : Residues) (r : ℝ) :=
    P p ∧ (∃ a v, MovingColour (S.labels w hu) π W (!c) p g a v) ∧
      FixedRank (S.labels w hu) π c p (Set.Ioi 0) r
  have unique {p q : Residues} {r s : ℝ} (x : D p r) (y : D q s) : s ≤ r := by
    obtain ⟨d,i⟩ := S.choose_offset c p q
    obtain ⟨a,v,b⟩ := x.2.1
    obtain ⟨a',v',b'⟩ := y.2.1
    exact (cross p q x.1 y.1 c d i).fixed_le x.2.2 y.2.2 b b'
  by_cases ne : ∃ p r, D p r
  · obtain ⟨p,r,x⟩ := ne
    have sub : Set.Ioo (0:ℝ) 1 ⊆ Set.Ioi 0 := fun _ e ↦ e.1
    filter_upwards [hp,S.fixed_null hu μ π c r le_rfl zero_lt_one sub] with q i n
    rintro a v b ⟨s,m⟩
    have y : D q s := ⟨i,⟨a,v,b⟩,m⟩
    exact n ((le_antisymm (unique x y) (unique y x) : s = r) ▸ m)
  filter_upwards [hp] with p i
  rintro a v b ⟨r,m⟩
  exact ne ⟨p,r,i,⟨a,v,b⟩,m⟩

theorem both_moving {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W) :
    let _ : Countable S.phase := S.small
    ∀ᵐ p ∂μ, ∀ c, ∃ g a v, MovingColour (S.labels w hu) π W c p g a v := by
  intro small
  filter_upwards [S.time_stripes hu μ π h,S.mix_half hu μ π h,
    ae_all_iff.mpr (S.no_fixed_other (W := W) hu μ π)] with p s m n
  have move (c : Bool) (b : StripeRows (S.labels w hu) π W c p) :=
    b.moving h (m.mono fun _ i t ↦ i t c)
  intro c
  rcases s.2 c with f|b
  · obtain ⟨d,i⟩ := s.1
    by_cases e : d = c
    · exact move c (e ▸ i)
    have j : d = !c := by cases d <;> cases c <;> first | rfl | exact (e rfl).elim
    obtain ⟨g,a,v,y⟩ := move (!c) (j ▸ i)
    exact (n c g a v y f).elim
  exact move c b

end Erdos197.Limits.Spectrum

end

/-! ## Frame Velocity -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label}
    {A B : Set (Phases H)} {R T : Phases H → ℝ}
    {d : Phases H} {g' : H} {b u : ℝ}
    {p q : Residues} {c : Bool} {g : H} {a v : ℝ}

theorem Frame.varies (x : Frame κ π c p g a v A R) : Varies π A R :=
  x.stripe.varies x.order.meas x.order.rank

theorem Cross.velocity_of_cut (h : Cross κ π c p q d) (x : Frame κ π c p g a v A R)
    (y : Frame κ π c q g' b u B T) {l r : ℝ} (e : l ≤ r)
    (n : π {k | k ∈ A ∧ R k < l} ≠ 0) (m : π {k | k ∈ B ∧ r ≤ T k} ≠ 0) : v = u := by
  let _ : π.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have ml : MeasurableSet {k | k ∈ A ∧ R k < l} := x.order.meas.inter (measurableSet_lt x.order.rank measurable_const)
  have mr : MeasurableSet {k | k ∈ B ∧ r ≤ T k} := y.order.meas.inter (measurableSet_le measurable_const y.order.rank)
  have zero : 2*(v-u) = 0 := by
    apply velocity_zero (d := d) ml mr n m
    filter_upwards [h.frames x y] with t j
    intro pt
    filter_upwards [j pt] with k w
    rintro ⟨i,a⟩ ⟨o,b⟩
    exact (a.trans_le (e.trans b)).not_ge (w i o)
  linarith

theorem Cross.velocity {d' : Phases H} (h : Cross κ π c p q d) (j : Cross κ π c q p d')
    (x : Frame κ π c p g a v A R) (y : Frame κ π c q g' b u B T) : v = u := by
  obtain ⟨z,n,m⟩ := x.varies.cut
  obtain ⟨z',n',m'⟩ := y.varies.cut
  rcases le_total (z:ℝ) (z':ℝ) with e|e
  · exact h.velocity_of_cut x y e n m'
  exact (j.velocity_of_cut y x e n' m).symm

end Erdos197.Limits

end

/-! ## Uniform Motion -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem uniform_motion {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W) (c : Bool) :
    let _ : Countable S.phase := S.small
    ∃ v : ℝ, ∀ᵐ p ∂μ, ∃ g a, MovingColour (S.labels w hu) π W c p g a v := by
  intro small
  have full := S.both_moving hu μ π h
  obtain ⟨P,f,j⟩ := S.crossing hu μ π
  obtain ⟨q,b,m⟩ := (f.and full).exists
  obtain ⟨g,a,v,x⟩ := m c
  obtain ⟨A,R,r⟩ := x.frame h
  refine ⟨v,?_⟩
  filter_upwards [f,full] with p i k
  obtain ⟨g',a',v',y⟩ := k c
  obtain ⟨B,T,s⟩ := y.frame h
  obtain ⟨d,u⟩ := S.choose_offset c p q
  obtain ⟨e,t⟩ := S.choose_offset c q p
  have eq := (j p q i b c d u).velocity (j q p b i c e t) s r
  exact ⟨g',a',eq ▸ y⟩

end Erdos197.Limits.Spectrum

end

/-! ## Direction Rule -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label}
    {W : Set (ℝ × Residues × Phases H)} {ν : Measure (ℝ × Residues × Phases H)}
    {p q : Residues} {c : Bool} {g : H} {a v : ℝ}
    {h i : H} {b u : ℝ} {d e f : Phases H}

theorem Sections.direction_rule (o : Sections κ ν W)
    (x : MovingColour κ π W c p g a v) (y : MovingColour κ π W c q h b v)
    (z : MovingColour κ π W c (2 • q-p) i u v)
    (ba : Cross κ π c q p d) (ab : Cross κ π c p q e)
    (cb : Cross κ π c (2 • q-p) q f)
    (lt : width g < width h) (le : width i ≤ width h) : g = 2 • h ∧ i = 2 • h := by
  obtain ⟨t,pt,k,l,m⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioi.measure_pos volume (show (Set.Ioi (0:ℝ)).Nonempty from Set.nonempty_Ioi)).ne'
    (ae_restrict_of_ae ((x.slices o).and ((y.slices o).and (z.slices o))))
  have X := k pt
  have Y := l pt
  have Z := m pt
  have link := o.phase_link c p q t (flow (v*t))
  have r := link.ordered X.stripe Y.stripe Z.stripe X.order.meas Y.order.meas Z.order.meas
    X.order.rank lt le (ba.aligned Y X rfl)
  have n := (ab.aligned X Y rfl).no_overlap (r.mono fun _ j w ↦ (j w).1)
  have j := (cb.aligned Z Y rfl).no_overlap (r.mono fun _ j w ↦ (j w).2)
  exact ⟨X.stripe.forced_double Y.stripe X.order.meas
    (X.stripe.nonempty_row X.order.meas X.order.rank) n,
    Z.stripe.forced_double Y.stripe Z.order.meas
    (Z.stripe.nonempty_row Z.order.meas Z.order.rank) j⟩

end Erdos197.Limits

end

/-! ## Directions -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {G : Residues → H} {D : Set Residues}

structure Directions (μ : Measure Residues) (D : Set Residues) (G : Residues → H) : Prop where
  full : ∀ᵐ p ∂μ, p ∈ D
  meas : ∀ g, MeasurableSet {p | p ∈ D ∧ G p = g}
  pos : ∀ p ∈ D, 0 < speed (G p)
  rule : ∀ p ∈ D, ∀ q ∈ D, 2 • q-p ∈ D →
    width (G p) < width (G q) → width (G (2 • q-p)) ≤ width (G q) →
      G p = 2 • G q ∧ G (2 • q-p) = 2 • G q

namespace Directions
variable (h : Directions μ D G)
include h

omit [BorelSpace Residues] [μ.IsAddHaarMeasure] in
theorem finite_majority :
    ∃ F : Finset H, (∀ g ∈ F, ∃ p ∈ D, G p = g) ∧
      MeasurableSet {p | p ∈ D ∧ G p ∈ F} ∧ 3/4 < μ.real {p | p ∈ D ∧ G p ∈ F} := by
  classical
  let B (F : Finset H) := {p | p ∈ D ∧ G p ∈ F}
  have mb (F) : MeasurableSet (B F) := by
    have e : B F = ⋃ g ∈ F, {p | p ∈ D ∧ G p = g} := by
      ext p
      simp only [B,Set.mem_ofPred_eq,Set.mem_iUnion]
      exact ⟨fun x ↦ ⟨G p,x.2,x.1,rfl⟩,fun ⟨_,m,t,y⟩ ↦ ⟨t,y.symm ▸ m⟩⟩
    rw [e]
    exact MeasurableSet.biUnion F.countable_toSet (fun g _ ↦ h.meas g)
  have inc : Monotone B := fun _ _ e _ v ↦ ⟨v.1,e v.2⟩
  have all : (⋃ F, B F) =ᵐ[μ] Set.univ := by
    filter_upwards [h.full] with p m
    exact propext (iff_of_true (show p ∈ ⋃ F, B F from
      Set.mem_iUnion.mpr ⟨{G p},m,Finset.mem_singleton_self _⟩) (Set.mem_univ p))
  have cv := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ F, B F))).comp
    (tendsto_measure_iUnion_atTop inc)
  rw [measure_congr all,measure_univ,ENNReal.toReal_one] at cv
  obtain ⟨F,p⟩ := (cv.eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1))).exists
  let L := F.filter (fun g ↦ ∃ p ∈ D, G p = g)
  have e : B L = B F := by
    ext x
    exact ⟨fun v ↦ ⟨v.1,(Finset.mem_filter.mp v.2).1⟩,fun v ↦
      ⟨v.1,Finset.mem_filter.mpr ⟨v.2,x,v.1,rfl⟩⟩⟩
  refine ⟨L,fun _ m ↦ (Finset.mem_filter.mp m).2,mb L,?_⟩
  change 3/4 < μ.real (B L)
  rw [e]
  exact p

end Directions
end Erdos197.Limits

end

/-! ## Directions Exist -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem directions {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W) (c : Bool) :
    let _ : Countable S.phase := S.small
    ∃ D G v, Directions μ D G ∧
      (∀ p ∈ D, ∃ a, MovingColour (S.labels w hu) π W c p (G p) a v) ∧
      (∀ p ∈ D, ∀ q ∈ D, ∀ d, (2 • p-q,d) ∈ S.allowed c → Cross (S.labels w hu) π c p q d) := by
  intro small
  obtain ⟨v,m⟩ := S.uniform_motion hu μ π h c
  obtain ⟨P,full,ok⟩ := S.crossing hu μ π
  obtain ⟨N,inc,mn,n⟩ := exists_measurable_superset_of_null (ae_iff.mp (full.and m))
  let D := Nᶜ
  let κ := S.labels w hu
  have good (p : Residues) (i : p ∈ D) :
      P p ∧ ∃ g a, MovingColour κ π W c p g a v :=
    Classical.byContradiction (fun e ↦ i (inc e))
  have pick (p : Residues) : ∃ g, p ∈ D → ∃ a, MovingColour κ π W c p g a v := by
    by_cases i : p ∈ D
    · obtain ⟨g,b⟩ := (good p i).2
      exact ⟨g,fun _ ↦ b⟩
    exact ⟨0,fun j ↦ (i j).elim⟩
  let G := fun p ↦ (pick p).choose
  have f (p : Residues) (i : p ∈ D) : ∃ a, MovingColour κ π W c p (G p) a v :=
    (pick p).choose_spec i
  have cross (p : Residues) (i : p ∈ D) (q : Residues) (j : q ∈ D) :=
    ok p q (good p i).1 (good q j).1 c
  refine ⟨D,G,v,⟨?_,?_,?_,?_⟩,f,cross⟩
  · simpa [D,ae_iff] using n
  · intro g
    have e : {p | p ∈ D ∧ G p = g} = D ∩ direction κ π W c g := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff]
      apply and_congr_right
      intro i
      obtain ⟨_,a⟩ := f p i
      exact eq_comm.trans (a.direction_iff h g).symm
    rw [e]
    exact mn.compl.inter (direction_meas h.meas)
  · intro p i
    obtain ⟨_,a⟩ := f p i
    exact a.motion.pos
  intro p i q j k
  obtain ⟨_,x⟩ := f p i
  obtain ⟨_,y⟩ := f q j
  obtain ⟨_,z⟩ := f _ k
  obtain ⟨d,o⟩ := S.choose_offset c q p
  obtain ⟨e,r⟩ := S.choose_offset c p q
  obtain ⟨u,t⟩ := S.choose_offset c (2 • q-p) q
  exact h.direction_rule x y z (cross q j p i d o) (cross p i q j e r) (cross _ k q j u t)

end Erdos197.Limits.Spectrum

end

/-! ## Reflection Meet -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A : Set Residues}

theorem reflection_meet (m : MeasurableSet A) (p : 3/4 < μ.real A) (q z : Residues) :
    ∃ x ∈ A, 2 • q-x ∈ A ∧ 2 • z-x ∈ A := by
  let R (y : Residues) := (fun x ↦ 2 • y-x) ⁻¹' Aᶜ
  have eq (y : Residues) : μ.real (R y) = μ.real Aᶜ :=
    congrArg ENNReal.toReal ((Measure.measurePreserving_sub_left μ (2 • y)).measure_preimage
      m.compl.nullMeasurableSet)
  have s : μ.real (Aᶜ ∪ (R q ∪ R z)) < 1 := by
    have a := measureReal_union_le (μ := μ) Aᶜ (R q ∪ R z)
    have b := measureReal_union_le (μ := μ) (R q) (R z)
    rw [eq,eq] at b
    have w := measureReal_compl (μ := μ) m
    rw [probReal_univ] at w
    linarith
  by_contra! h
  have e : Aᶜ ∪ (R q ∪ R z) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases u : x ∈ A
    · by_cases v : 2 • q-x ∈ A
      · exact .inr (.inr (h x u v))
      exact .inr (.inl v)
    exact .inl u
  rw [e,probReal_univ] at s
  exact (lt_irrefl _ s)

end Erdos197.Limits

end

/-! ## Max Direction -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {G : Residues → H} {D : Set Residues}

namespace Directions
variable (h : Directions μ D G)
include h

theorem largest : ∃ q ∈ D, ∀ p ∈ D, width (G p) ≤ width (G q) := by
  classical
  obtain ⟨F,all,m,p⟩ := h.finite_majority
  obtain ⟨x,⟨_,i⟩,_⟩ := reflection_meet m p 0 0
  have n : F.Nonempty := ⟨G x,i⟩
  obtain ⟨g,a,b⟩ := F.exists_max_image width n
  obtain ⟨q,d,rfl⟩ := all g a
  by_cases u : ∀ z ∈ D, width (G z) ≤ width (G q)
  · exact ⟨q,d,u⟩
  push Not at u
  obtain ⟨z,k,v⟩ := u
  refine ⟨z,k,?_⟩
  intro y j
  by_contra! lt
  obtain ⟨l,⟨dl,fl⟩,⟨dz,fz⟩,⟨dy,fy⟩⟩ := reflection_meet m p z y
  have s := (h.rule l dl z k dz ((b _ fl).trans_lt v) ((b _ fz).trans v.le)).1
  have t := (h.rule l dl y j dy ((b _ fl).trans_lt (v.trans lt))
    ((b _ fy).trans (v.trans lt).le)).1
  have e := congrArg (speed (H := H)) (s.symm.trans t)
  rw [two_smul,two_smul,map_add,map_add] at e
  exact lt.ne (congrArg width (speed_injective (by linarith : speed (G z) = speed (G y))))

omit [IsProbabilityMeasure μ] in
theorem two {q : Residues} (mq : q ∈ D) (maxi : ∀ p ∈ D, width (G p) ≤ width (G q)) :
    ∀ᵐ p ∂μ, G p = G q ∨ (G p = 2 • G q ∧ G (2 • q-p) = 2 • G q) := by
  filter_upwards [h.full,(Measure.measurePreserving_sub_left μ (2 • q)).quasiMeasurePreserving.ae h.full]
    with p i j
  rcases (maxi p i).eq_or_lt with e|l
  · exact .inl (width_injective e)
  exact .inr (h.rule p i q mq j l (maxi _ j))

end Directions
end Erdos197.Limits

end

/-! ## Reflect Periods -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A : Set Residues} {x y : Residues}

def Reflects (μ : Measure Residues) (A : Set Residues) :=
  ∀ y ∈ A, ∀ᵐ p ∂μ, 2 • y-p ∈ A ↔ p ∈ A

def IsShift (μ : Measure Residues) (A : Set Residues) (x : Residues) :=
  ∀ᵐ p ∂μ, x+p ∈ A ↔ p ∈ A

omit [IsProbabilityMeasure μ] in
theorem Directions.reflects {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {D : Set Residues} {G : Residues → H} (h : Directions μ D G) (q : Residues)
    (m : ∀ p ∈ D, width (G p) ≤ width (G q)) :
    Reflects μ {p | p ∈ D ∧ G p = G q} := by
  intro z hz
  have t := h.two hz.1 (by rw [hz.2]; exact m)
  have p := h.pos z hz.1
  have ne : 2 • G z ≠ G z := by
    intro e
    have r := congrArg (speed (H := H)) e
    rw [two_smul,map_add] at r
    linarith
  have n : ∀ᵐ x ∂μ, 2 • z-x ∈ D → G (2 • z-x) = G z → G x = G z := by
    filter_upwards [t] with x k
    intro _ a
    exact k.resolve_right (fun b ↦ ne (b.2.symm.trans a))
  have u := (Measure.measurePreserving_sub_left μ (2 • z)).quasiMeasurePreserving
  filter_upwards [h.full,u.ae h.full,n,u.ae n] with x hx hy a b
  change 2 • z-(2 • z-x) ∈ D → G (2 • z-(2 • z-x)) = G z → G (2 • z-x) = G z at b
  rw [sub_sub_cancel] at b
  rw [← hz.2]
  exact ⟨fun k ↦ ⟨hx,a hy k.2⟩,fun k ↦ ⟨hy,b hx k.2⟩⟩

omit [IsProbabilityMeasure μ] in
theorem Reflects.diff (h : Reflects μ A) (u : x ∈ A) (v : y ∈ A) :
    IsShift μ A (2 • (x-y)) := by
  filter_upwards [h y v,(Measure.measurePreserving_sub_left μ (2 • y)).quasiMeasurePreserving.ae
    (h x u)] with p a b
  rw [show 2 • (x-y)+p = 2 • x-(2 • y-p) by rw [smul_sub]; abel]
  exact b.trans a

omit [IsProbabilityMeasure μ] in
theorem IsShift.double (h : IsShift μ A x) : IsShift μ A (2 • x) := by
  unfold IsShift at h ⊢
  filter_upwards [h,(measurePreserving_add_left μ x).quasiMeasurePreserving.ae h] with p a b
  rw [two_smul,add_assoc]
  exact b.trans a

end Erdos197.Limits

end

/-! ## Large Period -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A : Set Residues} {x y : Residues}

def flagAt (A : Set Residues) := A.indicator (fun _ ↦ (1:ℝ))

theorem flag_int (m : MeasurableSet A) (x : Residues) :
    Integrable (fun p ↦ flagAt A (x+p)) μ := by
  have i : Integrable (flagAt A) μ := (integrable_const _).indicator m
  have j : Integrable (flagAt A) (μ.map (x+·)) := by
    rw [(measurePreserving_add_left μ x).map_eq]
    exact i
  exact j.comp_measurable (measurable_const_add x)

omit [IsProbabilityMeasure μ] in
theorem flag_mean (m : MeasurableSet A) (x : Residues) :
    (∫ p, flagAt A (x+p) ∂μ) = μ.real A := by
  rw [integral_add_left_eq_self]
  exact integral_indicator_one m

theorem Reflects.four (h : Reflects μ A) (m : MeasurableSet A) (b : 1/3 < μ.real A)
    (x : Residues) : IsShift μ A (4 • x) := by
  by_contra no
  have miss (p : Residues) (i : p ∈ A) (j : x+p ∈ A) : False := by
    apply no
    have e := (h.diff j i).double
    rw [add_sub_cancel_right,smul_smul] at e
    exact e
  have miss' (p : Residues) (i : p ∈ A) (j : 2 • x+p ∈ A) : False := by
    apply no
    have e := h.diff j i
    rw [add_sub_cancel_right,smul_smul] at e
    exact e
  have sum (p : Residues) : flagAt A (0+p) + flagAt A (x+p) + flagAt A (2 • x+p) ≤ 1 := by
    by_cases i : p ∈ A
    · have j : x+p ∉ A := miss p i
      have k : 2 • x+p ∉ A := miss' p i
      simp [flagAt,i,j,k]
    by_cases j : x+p ∈ A
    · have k : 2 • x+p ∉ A := by rw [two_smul,add_assoc]; exact miss _ j
      simp [flagAt,i,j,k]
    by_cases k : 2 • x+p ∈ A <;> simp [flagAt,i,j,k]
  have f := flag_int (μ := μ) m
  have j : Integrable (fun p ↦ flagAt A (0+p)+flagAt A (x+p)) μ := (f 0).add (f x)
  have k : Integrable (fun p ↦ flagAt A (0+p)+flagAt A (x+p)+flagAt A (2 • x+p)) μ :=
    j.add (f (2 • x))
  have le := integral_mono k (integrable_const (1:ℝ)) (fun p ↦ sum p)
  rw [integral_add j (f (2 • x)),integral_add (f 0) (f x),
    flag_mean m,flag_mean m,flag_mean m,integral_const,probReal_univ,one_smul] at le
  linarith

end Erdos197.Limits

end

/-! ## Quarter Mean -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem invariant_mean (F : Residues → ℝ) (m : Measurable F)
    (g : ∀ᵐ p ∂μ, F (generator+p) = F p)
    (q : ∀ t : Residues, ∀ᵐ p ∂μ, F (4 • t+p) = F p) :
    ∀ᵐ p ∂μ, F p = ∫ z, F z ∂μ := by
  have u (n : ℕ) : ∀ᵐ p ∂μ, F (n • generator+p) = F p := by
    induction n with
    | zero => simp
    | succ n h =>
      filter_upwards [h,(measurePreserving_add_left μ (n • generator)).quasiMeasurePreserving.ae g]
        with p a b
      rw [succ_nsmul,add_comm (n • generator),add_assoc]
      exact b.trans a
  have every (t : Residues) : ∀ᵐ p ∂μ, F (t+p) = F p := by
    let r := residueMap 4 t
    obtain ⟨z,hz⟩ := (rescale_range 4 r.val t).mp (show r = (r.val : ZMod 4) by simp)
    filter_upwards [q z,(measurePreserving_add_left μ (4 • z)).quasiMeasurePreserving.ae
      (u r.val)] with p a b
    change r.val • generator + 4 • z = t at hz
    rw [← hz,add_assoc]
    exact b.trans a
  have n : MeasurableSet {z : Residues × Residues | F (z.1+z.2) = F z.2} :=
    measurableSet_eq_fun (m.comp (measurable_fst.add measurable_snd)) (m.comp measurable_snd)
  have j : ∀ᵐ d ∂μ, ∀ᵐ p ∂μ, F (d+p) = F p := Eventually.of_forall every
  filter_upwards [(Measure.ae_ae_comm n).mp j] with p hp
  rw [← integral_add_right_eq_self F p,integral_congr_ae hp,integral_const,probReal_univ,one_smul]

end Erdos197.Limits

end

/-! ## Mass Gap -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A : Set Residues} {x y : Residues}

theorem Reflects.mass_gap (h : Reflects μ A) (m : MeasurableSet A) :
    μ.real A ≤ 1/3 ∨ 1/2 ≤ μ.real A := by
  by_cases e : μ.real A ≤ 1/3
  · exact .inl e
  right
  let g := generator
  let f (x p : Residues) := flagAt A (x+p)
  let F (p : Residues) := f 0 p + f g p + f (2 • g) p + f (3 • g) p
  have fm (x : Residues) : Measurable (f x) :=
    (measurable_const.indicator m).comp (measurable_const_add x)
  have ft (x : Residues) : ∀ᵐ p ∂μ, flagAt A (4 • x+p) = flagAt A p := by
    filter_upwards [h.four m (not_le.mp e) x] with p a
    by_cases u : p ∈ A <;> simp [flagAt,a,u]
  have mu : Measurable F := (((fm 0).add (fm g)).add (fm (2 • g))).add (fm (3 • g))
  have perm : ∀ᵐ p ∂μ, F (generator+p) = F p := by
    filter_upwards [ft g] with p k
    change F (g+p) = F p
    unfold F f
    rw [zero_add,zero_add,← add_assoc g g p,← add_assoc (2 • g) g p,← add_assoc (3 • g) g p,
      show g+g = 2 • g by rw [two_smul],show 2 • g + g = 3 • g by exact (succ_nsmul g 2).symm,
      show 3 • g + g = 4 • g by exact (succ_nsmul g 3).symm]
    rw [k]
    ring
  have fix (x : Residues) : ∀ᵐ p ∂μ, F (4 • x+p) = F p := by
    have u (y : Residues) : ∀ᵐ p ∂μ, f y (4 • x+p) = f y p := by
      filter_upwards [(measurePreserving_add_left μ y).quasiMeasurePreserving.ae (ft x)]
        with p i
      unfold f
      rw [add_left_comm y]
      exact i
    filter_upwards [u 0,u g,u (2 • g),u (3 • g)] with p a b c d
    unfold F
    rw [a,b,c,d]
  obtain ⟨p,b⟩ := (invariant_mean F mu perm fix).exists
  have j (x) : Integrable (f x) μ := flag_int m x
  have avg (x) : (∫ y, f x y ∂μ) = μ.real A := flag_mean m x
  have j2 : Integrable (fun p ↦ f 0 p + f g p) μ := (j 0).add (j g)
  have j3 : Integrable (fun p ↦ f 0 p + f g p + f (2 • g) p) μ := j2.add (j (2 • g))
  unfold F at b
  rw [integral_add j3 (j (3 • g)),integral_add j2 (j (2 • g)),integral_add (j 0) (j g),
    avg,avg,avg,avg] at b
  have flag (x) : f x p = 0 ∨ f x p = 1 := by by_cases i : x+p ∈ A <;> simp [f,flagAt,i]
  rcases flag 0 with i|i <;> rcases flag g with l|l <;>
    rcases flag (2 • g) with r|r <;> rcases flag (3 • g) with s|s <;> linarith

end Erdos197.Limits

end

/-! ## Two Directions -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem two_directions {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W) (c : Bool) :
    let _ : Countable S.phase := S.small
    ∃ (g : S.phase) (v : ℝ) (A : Set Residues), 0 < speed g ∧ MeasurableSet A ∧
      (μ.real A ≤ 1/3 ∨ 1/2 ≤ μ.real A) ∧
      ∀ᵐ p ∂μ, (∀ d, (p,d) ∈ S.allowed c → Cross (S.labels w hu) π c p p d) ∧
        (p ∈ A → ∃ a, MovingColour (S.labels w hu) π W c p g a v) ∧
        (p ∉ A → ∃ a, MovingColour (S.labels w hu) π W c p (2 • g) a v) := by
  intro small
  obtain ⟨D,G,v,f,m,r⟩ := S.directions hu μ π h c
  obtain ⟨q,i,t⟩ := f.largest
  let A := {p | p ∈ D ∧ G p = G q}
  exact ⟨G q,v,A,f.pos q i,f.meas _,(f.reflects q t).mass_gap (f.meas _),by
    filter_upwards [f.full,f.two i t] with p j b
    refine ⟨?_,?_,?_⟩
    · intro d l
      apply r p j p j d
      rwa [two_smul,add_sub_cancel_right]
    · intro k
      rw [← (show G p = G q from k.2)]
      exact m p j
    intro k
    have e := (b.resolve_left (fun a ↦ k ⟨j,a⟩)).1
    rw [← e]
    exact m p j⟩

end Erdos197.Limits.Spectrum

end
