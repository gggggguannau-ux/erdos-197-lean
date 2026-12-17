import CompactModel
import Density
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMod
import Statement
import TripleCounts

/-! ## Realized -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] (κ : Kernel (ℝ × K) Label)

def admits (x : ℝ × K) (l : Label) : Prop :=
  ∀ T : Test, (x,l) ∈ T.window K → 0 < T.prob κ x

theorem ae_admits [IsMarkovKernel κ] (x : ℝ × K) :
    ∀ᵐ l ∂κ x, admits κ x l := by
  unfold admits
  apply ae_all_iff.mpr
  intro T
  by_cases p : 0 < T.prob κ x
  · exact Eventually.of_forall (fun _ _ ↦ p)
  have zero := le_antisymm (le_of_not_gt p) (T.prob_bounds κ x).1
  have hz : κ x (Prod.mk x ⁻¹' T.window K) = 0 := (measureReal_eq_zero_iff).mp zero
  apply ae_iff.mpr
  refine measure_mono_null ?_ hz
  intro l hl
  exact of_not_not (fun h ↦ hl (fun mem ↦ (h mem).elim))

variable [TopologicalSpace K] [SecondCountableTopology K] [BorelSpace K] [IsMarkovKernel κ]

theorem measurable_admits : MeasurableSet {p : (ℝ × K) × Label | admits κ p.1 p.2} := by
  unfold admits
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro T
  have eq : {p : (ℝ × K) × Label | (p.1,p.2) ∈ T.window K → 0 < T.prob κ p.1} =
      (T.window K)ᶜ ∪ {p | 0 < T.prob κ p.1} := by
    ext p
    simp [imp_iff_not_or]
  rw [eq]
  exact (T.window_open K).measurableSet.compl.union
    (measurableSet_lt measurable_const ((T.prob_measurable κ).comp measurable_fst))

theorem joint_admits (ν : Measure (ℝ × K)) :
    ∀ᵐ p ∂(ν ⊗ₘ κ), admits κ p.1 p.2 :=
  Measure.ae_compProd_of_ae_ae (measurable_admits κ) (Eventually.of_forall (ae_admits κ))

end Erdos197.Limits

end

/-! ## Rows -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

namespace Test

def Ordered (A B C : Test) : Prop :=
  0 < (A.start : ℝ) ∧ 0 < (B.start : ℝ) ∧ 0 < (C.start : ℝ) ∧
  A.color = B.color ∧ C.color = B.color ∧ A.hi ≤ B.lo ∧ B.hi ≤ C.lo

variable {K : Type} [AddCommGroup K] [MeasurableSpace K]

def row (κ : Kernel (ℝ × K) Label) (x z : ℝ × K) : Prop :=
  ∀ A B C : Test, A.Ordered B C → 0 < A.prob κ x → 0 < B.prob κ z →
    0 < C.prob κ (2 • z-x) → False

end Test

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
  [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
  (hu : Diverges U) (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ]
  [μ.IsAddHaarMeasure]

theorem null_row {A B C : Test} (ord : A.Ordered B C) :
    ∀ᵐ z ∂(volume.prod μ), ∀ᵐ x ∂(volume.prod μ),
      A.prob (S.labels w hu) x * B.prob (S.labels w hu) z *
        C.prob (S.labels w hu) (2 • z-x) = 0 := by
  let _ : Countable S.phase := S.small
  obtain ⟨a,b,c,ca,cc,l,r⟩ := ord
  obtain ⟨k,hk⟩ := exists_nat_gt (max (A.stop : ℝ) (max (B.stop : ℝ) (C.stop : ℝ)))
  obtain ⟨a',h⟩ := max_lt_iff.mp hk
  obtain ⟨b',c'⟩ := max_lt_iff.mp h
  let κ := S.labels w hu
  let ν := (volume : Measure ℝ).prod μ
  have fA := A.prob_factor μ κ a.le a'.le
  have fB := B.prob_factor μ κ b.le b'.le
  have fC := C.prob_factor μ κ c.le c'.le
  let F := fun (x z : S.Axis) ↦ A.prob κ x * B.prob κ z * C.prob κ (2 • z-x)
  have nn (x z : S.Axis) : 0 ≤ F x z := mul_nonneg
    (mul_nonneg (A.prob_bounds κ x).1 (B.prob_bounds κ z).1) (C.prob_bounds κ _).1
  have hi : Integrable (Function.uncurry F) (ν.prod ν) := fA.triple_int fB fC
  have zero : (∫ z, ∫ x, F x z ∂ν ∂ν) = 0 := by
    rw [← integral_integral_swap (f := F) hi]
    exact S.ordered_zero hu μ A B C a b c ca cc l r
  have hn : 0 ≤ (fun z ↦ ∫ x, F x z ∂ν) := fun z ↦ integral_nonneg (fun x ↦ nn x z)
  have aeZ := (integral_eq_zero_iff_of_nonneg hn hi.integral_prod_right).mp zero
  filter_upwards [aeZ] with z hz
  have i : Integrable (fun x ↦ F x z) ν := fA.section_int fC _ _
  exact (integral_eq_zero_iff_of_nonneg (f := fun x ↦ F x z) (fun x ↦ nn x z) i).mp hz

theorem rows :
    ∀ᵐ z ∂(volume.prod μ), ∀ᵐ x ∂(volume.prod μ),
      Test.row (S.labels w hu) x z ∧ Test.row (S.labels w hu) (2 • z-x) z := by
  let _ : Countable S.phase := S.small
  let _ : TopologicalSpace.PseudoMetrizableSpace S.Axis :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let ν := (volume : Measure ℝ).prod μ
  let _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  let _ : ν.IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  let κ := S.labels w hu
  have one : ∀ᵐ z ∂ν, ∀ᵐ x ∂ν, Test.row κ x z := by
    unfold Test.row
    simp only [ae_all_iff]
    intro A B C ord
    filter_upwards [S.null_row hu μ ord] with z hz
    filter_upwards [hz] with x hx
    intro pa pb pc
    exact (mul_pos (mul_pos pa pb) pc).ne' hx
  filter_upwards [one] with z hz
  exact hz.and ((Measure.measurePreserving_sub_left ν (2 • z)).quasiMeasurePreserving.ae hz)

end Spectrum
end Erdos197.Limits

end

/-! ## Threshold -/

section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory

variable {K : Type} [MeasurableSpace K] {κ : Kernel (ℝ × K) Label}
  {x z : ℝ × K} {l m : Label}

theorem admits_window (h : admits κ x l) (t : 0 < x.1) (a b : ℚ)
    (ha : (a : ℝ) < l.2.val) (hb : l.2.val < (b : ℝ)) :
    ∃ T : Test, 0 < (T.start : ℝ) ∧ T.color = l.1 ∧ T.lo = a ∧ T.hi = b ∧ 0 < T.prob κ x := by
  obtain ⟨s,ps,st⟩ := exists_rat_btwn t
  obtain ⟨u,tu⟩ := exists_rat_gt x.1
  exact ⟨⟨s,u,l.1,a,b⟩,ps,rfl,rfl,rfl,h _ ⟨st,tu,rfl,ha,hb⟩⟩

namespace Test
variable [AddCommGroup K]

theorem row.no_lower (h : row κ x z) (hx : admits κ x l) (hz : admits κ z m)
    (tx : 0 < x.1) (tz : 0 < z.1) (col : l.1 = m.1)
    (C : Test) (tc : 0 < (C.start : ℝ)) (cc : C.color = m.1) (high : m.2.val < C.lo)
    (hit : 0 < C.prob κ (2 • z-x)) : m.2.val ≤ l.2.val := by
  by_contra! bad
  obtain ⟨q,lq,qm⟩ := exists_rat_btwn bad
  obtain ⟨A,a,ca,_,ra,pa⟩ := admits_window hx tx (-1) q
    (by push_cast; linarith [l.2.property.1]) lq
  obtain ⟨B,b,cb,lb,rb,pb⟩ := admits_window hz tz q C.lo qm high
  exact h A B C ⟨a,b,tc,ca.trans (col.trans cb.symm),cc.trans cb.symm,
    (ra.trans lb.symm).le,rb.le⟩ pa pb hit

theorem row.no_higher (h : row κ (2 • z-x) z) (hx : admits κ x l) (hz : admits κ z m)
    (tx : 0 < x.1) (tz : 0 < z.1) (col : l.1 = m.1)
    (A : Test) (ta : 0 < (A.start : ℝ)) (ca : A.color = m.1) (low : (A.hi : ℝ) < m.2.val)
    (hit : 0 < A.prob κ (2 • z-x)) : l.2.val ≤ m.2.val := by
  by_contra! bad
  obtain ⟨q,mq,ql⟩ := exists_rat_btwn bad
  obtain ⟨B,b,cb,lb,rb,pb⟩ := admits_window hz tz A.hi q low mq
  obtain ⟨C,c,cc,lc,_,pc⟩ := admits_window hx tx q 2 ql
    (by push_cast; linarith [l.2.property.2])
  apply h A B C ⟨ta,b,c,ca.trans cb.symm,cc.trans (col.trans cb.symm),
    lb.symm.le,(rb.trans lc.symm).le⟩ hit pb
  rw [sub_sub_cancel]
  exact pc

end Test
end Erdos197.Limits

end

/-! ## On Sections -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

abbrev Point (K : Type) := (ℝ × K) × Label

variable {K : Type} [MeasurableSpace K] [AddCommGroup K]
    {κ : Kernel (ℝ × K) Label} {J : Measure (Point K)}

def value (p : Point K) := p.2.2.val

def Reaches (κ : Kernel (ℝ × K) Label) (J : Measure (Point K))
    (r : Point K → ℝ) (p y : Point K) : Prop :=
  ∀ T : Test, 0 < T.prob κ y.1 → ∀ ok : Point K → Prop, (∀ᵐ q ∂J, ok q) →
    ∃ q, ok q ∧ q.2.1 = p.2.1 ∧ r q < r p ∧ 0 < T.prob κ (p.1 - q.1 + y.1)

def ValidRow (κ : Kernel (ℝ × K) Label) (z q : Point K) : Prop :=
  0 < q.1.1 ∧ admits κ q.1 q.2 ∧ Test.row κ q.1 z.1 ∧ Test.row κ (2 • z.1-q.1) z.1

structure RichSet (κ : Kernel (ℝ × K) Label) (J : Measure (Point K)) (D : Point K → Prop) :
    Prop where
  full : ∀ᵐ p ∂J, D p
  pos : ∀ p, D p → 0 < p.1.1
  supp : ∀ p, D p → admits κ p.1 p.2
  row : ∀ p, D p → ∀ᵐ q ∂J, ValidRow κ p q
  down : ∀ p y, D p → D y → Reaches κ J value p y
  up : ∀ p y, D p → D y → Reaches κ J (fun q ↦ -value q) p y

namespace RichSet

variable {D : Point K → Prop} (h : RichSet κ J D)
    {p z y : Point K}

include h

theorem last_high (hp : D p) (hz : D z) (hy : D y) (ap : y.1 = 2 • z.1 - p.1)
    (cp : p.2.1 = z.2.1) (cy : y.2.1 = z.2.1)
    (high : value z < value y) : value z < value p := by
  obtain ⟨b,zb,by'⟩ := exists_rat_btwn high
  obtain ⟨T,a,c,l,_,hit⟩ := admits_window (h.supp y hy) (h.pos y hy) b 2 by'
    (by push_cast; linarith [y.2.2.property.2])
  obtain ⟨q,⟨t,s,row,_⟩,co,lt,pq⟩ := h.down p y hp hy T hit _ (h.row z hz)
  rw [ap,show p.1 - q.1 + (2 • z.1 - p.1) = 2 • z.1 - q.1 by abel] at pq
  exact lt_of_le_of_lt (row.no_lower s (h.supp z hz) t (h.pos z hz) (co.trans cp)
    T a (c.trans cy) (by rw [l]; exact zb) pq) lt

theorem last_low (hp : D p) (hz : D z) (hy : D y) (ap : y.1 = 2 • z.1 - p.1)
    (cp : p.2.1 = z.2.1) (cy : y.2.1 = z.2.1)
    (low : value y < value z) : value p < value z := by
  obtain ⟨b,yb,bz⟩ := exists_rat_btwn low
  obtain ⟨T,a,c,_,r,hit⟩ := admits_window (h.supp y hy) (h.pos y hy) (-1) b
    (by push_cast; linarith [y.2.2.property.1]) yb
  obtain ⟨q,⟨t,s,_,row⟩,co,lt,pq⟩ := h.up p y hp hy T hit _ (h.row z hz)
  rw [ap,show p.1 - q.1 + (2 • z.1 - p.1) = 2 • z.1 - q.1 by abel] at pq
  exact lt_of_lt_of_le (neg_lt_neg_iff.mp lt) (row.no_higher s (h.supp z hz) t (h.pos z hz)
    (co.trans cp) T a (c.trans cy) (by rw [r]; exact bz) pq)

end RichSet
end Erdos197.Limits

end

/-! ## Ratings -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

def shade (c : Bool) : Set Label := {l | l.1 = c}

theorem measurable_shade (c : Bool) : MeasurableSet (shade c) :=
  measurable_fst (measurableSet_singleton c)

variable {X : Type} [MeasurableSpace X] (κ : Kernel X Label) (c : Bool)

def share (x : X) : ℝ := (κ x).real (shade c)

def rating (x : X) : ℝ := (∫ l in shade c, l.2.val ∂κ x) / share κ c x

theorem measurable_share : Measurable (share κ c) :=
  (κ.measurable_coe (measurable_shade c)).ennreal_toReal

theorem measurable_rating : Measurable (rating κ c) := by
  have m : Measurable (fun l : Label ↦ l.2.val) := measurable_subtype_coe.comp measurable_snd
  have a := ((m.stronglyMeasurable.indicator (measurable_shade c)).integral_kernel (κ := κ)).measurable
  simp_rw [integral_indicator (measurable_shade c)] at a
  exact a.div (measurable_share κ c)

variable [IsMarkovKernel κ]

theorem share_bounds (x : X) : 0 ≤ share κ c x ∧ share κ c x ≤ 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

theorem share_add (x : X) : share κ c x + share κ (!c) x = 1 := by
  have eq : shade (!c) = (shade c)ᶜ := by
    ext l
    simp [shade]
    cases c <;> cases l.1 <;> decide
  rw [share,share,eq,measureReal_compl (measurable_shade c),probReal_univ]
  ring

variable {κ c} {x : X}

theorem exists_of_share {D : Label → Prop} (hd : ∀ᵐ l ∂κ x, D l)
    (pos : 0 < share κ c x) : ∃ l, D l ∧ l.1 = c := by
  by_contra h
  have zero : κ x (shade c) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hd)
    exact fun l hl g ↦ h ⟨l,g,hl⟩
  exact pos.ne' ((measureReal_eq_zero_iff).mpr zero)

omit [IsMarkovKernel κ] in
theorem rating_eq {t : ℝ} (pos : 0 < share κ c x)
    (h : ∀ᵐ l ∂κ x, l.1 = c → l.2.val = t) : rating κ c x = t := by
  have e : (∫ l in shade c, l.2.val ∂κ x) = ∫ _ in shade c, t ∂κ x :=
    integral_congr_ae ((ae_restrict_iff' (measurable_shade c)).mpr h)
  rw [rating,e,setIntegral_const,smul_eq_mul]
  change share κ c x * t / share κ c x = t
  exact mul_div_cancel_left₀ _ pos.ne'

end Erdos197.Limits

end

/-! ## Strong Rank -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

def Extreme (a b c : ℝ) : Prop :=
  (a = b ∧ c = b) ∨ (b < a ∧ b < c) ∨ (a < b ∧ c < b)

theorem Extreme.unique {a b : ℝ} (h : Extreme a a b) : b = a := by
  rcases h with ⟨_,h⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · exact h
  · exact (lt_irrefl _ h).elim
  · exact (lt_irrefl _ h).elim

variable {K : Type} [MeasurableSpace K] [AddCommGroup K]
    {κ : Kernel (ℝ × K) Label} {J : Measure (Point K)}

namespace RichSet
variable {D : Point K → Prop} (h : RichSet κ J D)
include h

theorem extreme {p z y : Point K} (hp : D p) (hz : D z) (hy : D y)
    (ap : y.1 = 2 • z.1 - p.1) (cp : p.2.1 = z.2.1) (cy : y.2.1 = z.2.1) :
    Extreme (value p) (value z) (value y) := by
  rcases lt_trichotomy (value y) (value z) with l | e | g
  · exact .inr (.inr ⟨h.last_low hp hz hy ap cp cy l,l⟩)
  · have rev : p.1 = 2 • z.1 - y.1 := by rw [ap,sub_sub_cancel]
    refine .inl ⟨?_,e⟩
    rcases lt_trichotomy (value p) (value z) with l | f | g
    · exact ((h.last_low hy hz hp rev cy cp l).ne e).elim
    · exact f
    · exact ((h.last_high hy hz hp rev cy cp g).ne' e).elim
  · exact .inr (.inl ⟨h.last_high hp hz hy ap cp cy g,g⟩)

theorem unique {x : ℝ × K} {l m : Label} (hl : D (x,l)) (hm : D (x,m))
    (col : m.1 = l.1) : m.2.val = l.2.val :=
  (h.extreme hl hl hm (show x = 2 • x - x by abel) rfl col).unique

variable [IsMarkovKernel κ]

theorem point_rating {x : ℝ × K} (dx : ∀ᵐ l ∂κ x, D (x,l))
    {c : Bool} (pos : 0 < share κ c x) :
    ∃ l, D (x,l) ∧ l.1 = c ∧ l.2.val = rating κ c x := by
  obtain ⟨l,dl,cl⟩ := exists_of_share dx pos
  refine ⟨l,dl,cl,(rating_eq pos ?_).symm⟩
  filter_upwards [dx] with m dm
  exact fun cm ↦ h.unique dl dm (cm.trans cl.symm)

theorem strong {x z y : ℝ × K} (dx : ∀ᵐ l ∂κ x, D (x,l)) (dz : ∀ᵐ l ∂κ z, D (z,l))
    (dy : ∀ᵐ l ∂κ y, D (y,l)) (ap : y = 2 • z - x)
    {c : Bool} (px : 0 < share κ c x) (pz : 0 < share κ c z) (py : 0 < share κ c y) :
    Extreme (rating κ c x) (rating κ c z) (rating κ c y) := by
  obtain ⟨a,da,ca,va⟩ := h.point_rating dx px
  obtain ⟨b,db,cb,vb⟩ := h.point_rating dz pz
  obtain ⟨e,de,ce,ve⟩ := h.point_rating dy py
  rw [← va,← vb,← ve]
  exact h.extreme da db de ap (ca.trans cb.symm) (ce.trans cb.symm)

end RichSet
end Erdos197.Limits

end

/-! ## Lower Level -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter
open scoped ENNReal

theorem lower_level {G : Type} [MeasurableSpace G] {ρ ν : Measure G} [SigmaFinite ν]
    [IsFiniteMeasure ρ] (ac : ρ ≪ ν) (pos : 0 < ρ Set.univ) :
    ∃ (δ : ℝ≥0∞) (H : Set G), 0 < δ ∧ MeasurableSet H ∧ 0 < ν H ∧ ν H ≠ ∞ ∧
      δ • ν.restrict H ≤ ρ := by
  have eq := Measure.withDensity_rnDeriv_eq ρ ν ac
  let d (n : ℕ) := (2⁻¹ : ℝ≥0∞)^n
  let V (n : ℕ) := {x | d n < ρ.rnDeriv ν x}
  have mv (n : ℕ) : MeasurableSet (V n) :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv ρ ν)
  have ex : ∃ n, 0 < ν (V n) := by
    by_contra! h
    have zero : ρ.rnDeriv ν =ᵐ[ν] 0 := by
      have each : ∀ n, ∀ᵐ x ∂ν, x ∉ V n :=
        fun n ↦ ae_iff.mpr (by simpa using le_bot_iff.mp (h n))
      filter_upwards [ae_all_iff.mpr each] with x hx
      change ρ.rnDeriv ν x = 0
      by_contra ne
      obtain ⟨n,hn⟩ := ENNReal.exists_inv_two_pow_lt ne
      exact hx n hn
    rw [← eq,withDensity_congr_ae zero,withDensity_zero] at pos
    exact (lt_irrefl (0 : ℝ≥0∞)) pos
  obtain ⟨n,hn⟩ := ex
  obtain ⟨H,mh,sub,p,f⟩ := Measure.exists_subset_measure_lt_top (mv n) hn
  refine ⟨d n,H,(pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num))).bot_lt,mh,p,f.ne,?_⟩
  have hle : ν.withDensity (H.indicator (fun _ ↦ d n)) ≤ ν.withDensity (ρ.rnDeriv ν) := by
    apply withDensity_mono
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem hx]
      exact le_of_lt (sub hx)
    rw [Set.indicator_of_notMem hx]
    exact bot_le
  rwa [withDensity_indicator mh,withDensity_const,eq] at hle

end Erdos197.Limits

end

/-! ## Small Shift -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped Pointwise ENNReal

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular]

theorem small_shift {H : Set G} (mh : MeasurableSet H) (fin : ν H ≠ ∞)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : G), ν {x | x ∈ H ∧ h + x ∉ H} ≤ ENNReal.ofReal ε := by
  have p : ENNReal.ofReal (ε/2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos ep)).ne'
  obtain ⟨K,sub,hk,closed,err⟩ := mh.exists_isCompact_isClosed_sdiff_lt fin p
  filter_upwards [eventually_nhds_zero_measure_vadd_sdiff_lt (μ := ν) hk closed p] with h small
  let V := (h +ᵥ K) \ K
  have mV : MeasurableSet V := ((hk.image (continuous_const.add continuous_id)).measurableSet.diff
    closed.measurableSet)
  have inc : {x | x ∈ H ∧ h + x ∉ H} ⊆ (H \ K) ∪ ((h + ·) ⁻¹' V) := by
    rintro x ⟨hx,ne⟩
    by_cases k : x ∈ K
    · exact .inr ⟨⟨x,k,rfl⟩,fun t ↦ ne (sub t)⟩
    exact .inl ⟨hx,k⟩
  refine (measure_mono inc).trans ((measure_union_le _ _).trans ?_)
  rw [← Measure.map_apply (measurable_const_add h) mV,map_add_left_eq_self]
  apply (add_le_add err.le small.le).trans
  rw [← ENNReal.ofReal_add (half_pos ep).le (half_pos ep).le,add_halves]

end Erdos197.Limits

end

/-! ## Shrink -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

structure Shrinks {G : Type} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    (ν : Measure G) (B : ℕ → Set G) : Prop where
  meas : ∀ n, MeasurableSet (B n)
  pos : ∀ n, 0 < ν (B n)
  fin : ∀ n, ν (B n) ≠ ∞
  symm : ∀ n, ∀ x ∈ B n, -x ∈ B n
  small : ∀ V ∈ 𝓝 (0 : G), ∀ᶠ n in atTop, B n ⊆ V

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [FirstCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsAddHaarMeasure]

theorem shrink_inside (U : ℕ → Set G) (hu : ∀ n, U n ∈ 𝓝 (0 : G)) :
    ∃ B : ℕ → Set G, Shrinks ν B ∧ ∀ n, B n ⊆ U n := by
  obtain ⟨K,hk,k0⟩ := exists_compact_mem_nhds (0 : G)
  obtain ⟨V,hv⟩ := (𝓝 (0 : G)).exists_antitone_basis
  have each (n : ℕ) : ∃ O : Set G, O ⊆ U n ∩ V n ∩ K ∧ IsOpen O ∧ 0 ∈ O :=
    mem_nhds_iff.mp (inter_mem (inter_mem (hu n) (hv.1.mem_of_mem (i := n) trivial)) k0)
  choose O sub op mem using each
  let B := fun n ↦ O n ∩ (fun x ↦ -x) ⁻¹' O n
  have opened (n : ℕ) : IsOpen (B n) := (op n).inter ((op n).preimage continuous_neg)
  refine ⟨B,⟨fun n ↦ (opened n).measurableSet,?_,?_,?_,?_⟩,fun n x hx ↦ (sub n hx.1).1.1⟩
  · intro n
    exact (opened n).measure_pos ν ⟨0,mem n,by simpa using mem n⟩
  · intro n
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_mono (fun x (hx : x ∈ B n) ↦ (sub n hx.1).2)) hk.measure_lt_top
  · intro n x hx
    exact ⟨hx.2,show - -x ∈ O n by simpa using hx.1⟩
  · intro W hw
    filter_upwards [hv.eventually_subset hw] with n hn
    exact fun x hx ↦ hn (sub n hx.1).1.2

end Erdos197.Limits

end

/-! ## Pair Volume -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular] [SFinite ν]

omit [T2Space G] [LocallyCompactSpace G] [ν.Regular] in
theorem pair_formula {B H : Set G} (mh : MeasurableSet H) (mb : MeasurableSet B) :
    ((ν.restrict H).prod (ν.restrict H)) {p | p.1 - p.2 ∈ B} =
      ∫⁻ h in B, ν {y | y ∈ H ∧ h+y ∈ H} ∂ν := by
  have m : MeasurableSet {p : G × G | p.1 - p.2 ∈ B} :=
    (measurable_fst.sub measurable_snd) mb
  have a : MeasurableSet {p : G × G | p.1 + p.2 ∈ H} :=
    (measurable_fst.add measurable_snd) mh
  trans ((ν.restrict B).prod (ν.restrict H)) {p | p.1+p.2 ∈ H}
  · rw [Measure.prod_apply_symm m,Measure.prod_apply_symm a]
    apply lintegral_congr
    intro y
    rw [Measure.restrict_apply (measurable_prodMk_right m),
      Measure.restrict_apply (measurable_prodMk_right a)]
    rw [← MeasurePreserving.measure_preimage (measurePreserving_add_left ν y)
      (((measurable_prodMk_right m).inter mh).nullMeasurableSet)]
    congr 1
    ext h
    simp [add_comm y,and_comm]
  rw [Measure.prod_apply a]
  apply lintegral_congr
  intro h
  rw [Measure.restrict_apply (measurable_prodMk_left a),Set.inter_comm]
  rfl

theorem pair_volume {H : Set G} (mh : MeasurableSet H) (p : 0 < ν H) (f : ν H ≠ ∞)
    {B : ℕ → Set G} (hb : Shrinks ν B) :
    ∀ᶠ n in atTop, ν H / 2 * ν (B n) ≤
      ((ν.restrict H).prod (ν.restrict H)) {q | q.1 - q.2 ∈ B n} := by
  have pos := ENNReal.half_pos p.ne'
  have fin : ν H / 2 ≠ ∞ := (ENNReal.div_lt_top f (by norm_num)).ne
  have small := small_shift mh f (ENNReal.toReal_pos pos.ne' fin)
  rw [ENNReal.ofReal_toReal fin] at small
  filter_upwards [hb.small _ small] with n hn
  rw [pair_formula mh (hb.meas n),← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (hb.meas n)] with h hh
  have bad : ν {y | y ∈ H ∧ h+y ∉ H} ≤ ν H / 2 := hn hh
  have sub : H ⊆ {y | y ∈ H ∧ h+y ∈ H} ∪ {y | y ∈ H ∧ h+y ∉ H} :=
    fun y hy ↦ (em (h+y ∈ H)).imp (And.intro hy) (And.intro hy)
  apply ENNReal.le_of_add_le_add_right fin
  rw [ENNReal.add_halves]
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add (le_refl _) bad))

end Erdos197.Limits

end

/-! ## Near Pairs -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular] [SigmaFinite ν]

theorem near_pairs {ρ : Measure G} [IsFiniteMeasure ρ] (ac : ρ ≪ ν)
    (p : 0 < ρ Set.univ) {B : ℕ → Set G} (hb : Shrinks ν B) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n in atTop,
      c * ν (B n) ≤ (ρ.prod ρ) {q | q.1 - q.2 ∈ B n} := by
  obtain ⟨δ,H,pδ,mh,ph,fh,dom⟩ := lower_level ac p
  refine ⟨δ * (δ * (ν H / 2)),?_,?_⟩
  · exact ENNReal.mul_pos pδ.ne' (ENNReal.mul_pos pδ.ne' (ENNReal.half_pos ph.ne').ne').ne'
  filter_upwards [pair_volume mh ph fh hb] with n hn
  refine le_trans ?_ (Measure.prod_mono dom dom _)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn pδ.le) pδ.le

end Erdos197.Limits

end

/-! ## Lower Mass -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {P G : Type} [MeasurableSpace P] [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {J : Measure P} [SFinite J]
    {x : P → G} {r : P → ℝ} {ν : Measure G}

def earlier (J : Measure P) (x : P → G) (r : P → ℝ) (B : Set G) (p : P) : ℝ≥0∞ :=
  J {q | x p - x q ∈ B ∧ r q < r p}

theorem earlier_measurable (mx : Measurable x) (mr : Measurable r)
    {B : Set G} (mb : MeasurableSet B) : Measurable (earlier J x r B) := by
  have m : MeasurableSet {z : P × P | x z.1 - x z.2 ∈ B ∧ r z.2 < r z.1} :=
    (((mx.comp measurable_fst).sub (mx.comp measurable_snd)) mb).inter
      (measurableSet_lt (mr.comp measurable_snd) (mr.comp measurable_fst))
  exact measurable_measure_prodMk_left m

omit [SFinite J] in
theorem reflected_le [ν.IsAddLeftInvariant] [ν.IsNegInvariant] (mx : Measurable x)
    (dom : J.map x ≤ ν) {B : Set G} (mb : MeasurableSet B) (u : G) :
    J {q | u - x q ∈ B} ≤ ν B := by
  have mp := Measure.measurePreserving_sub_left ν u
  rw [← mp.measure_preimage mb.nullMeasurableSet]
  exact (Measure.map_apply mx (mp.measurable mb)).symm.le.trans (dom _)

variable [TopologicalSpace G] [ν.IsAddLeftInvariant] [ν.IsNegInvariant]
    {B : ℕ → Set G}

def fades (ν : Measure G) (J : Measure P) (x : P → G) (r : P → ℝ) (B : ℕ → Set G)
    (p : P) : Prop :=
  Tendsto (fun n ↦ earlier J x r (B n) p / ν (B n)) atTop (𝓝 0)

omit [ν.IsAddLeftInvariant] [ν.IsNegInvariant] in
theorem fades_measurable (mx : Measurable x) (mr : Measurable r) (hb : Shrinks ν B) :
    MeasurableSet {p | fades ν J x r B p} :=
  measurableSet_tendsto (𝓝 0) (fun n ↦
    (earlier_measurable (J := J) mx mr (hb.meas n)).div_const (ν (B n)))

theorem fades_integral (mx : Measurable x) (mr : Measurable r) (dom : J.map x ≤ ν)
    (hb : Shrinks ν B) {E : Set P} (me : MeasurableSet E) (fe : J E ≠ ∞)
    (bad : E ⊆ {p | fades ν J x r B p}) :
    Tendsto (fun n ↦ ∫⁻ p in E, earlier J x r (B n) p / ν (B n) ∂J) atTop (𝓝 0) := by
  let F (n : ℕ) (p : P) := earlier J x r (B n) p / ν (B n)
  have bound (n : ℕ) : F n ≤ᵐ[J.restrict E] fun _ ↦ 1 := by
    apply Eventually.of_forall
    intro p
    apply le_trans (ENNReal.div_le_div_right
      (le_trans (measure_mono (fun _ h ↦ h.1)) (reflected_le mx dom (hb.meas n) (x p))) _)
    exact (ENNReal.div_self (hb.pos n).ne' (hb.fin n)).le
  have lim : ∀ᵐ p ∂J.restrict E, Tendsto (fun n ↦ F n p) atTop (𝓝 0) :=
    (ae_restrict_mem me).mono fun _ hp ↦ bad hp
  have h := tendsto_lintegral_of_dominated_convergence (f := fun _ ↦ 0) _ (fun n ↦
    (earlier_measurable mx mr (hb.meas n)).div_const _) bound (by simpa using fe) lim
  simpa only [lintegral_zero] using h

end Erdos197.Limits

end

/-! ## Pair Order -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter
open scoped ENNReal

variable {P G : Type} [MeasurableSpace P] [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {J : Measure P} [SFinite J]
    {x : P → G} {r : P → ℝ}

theorem pair_order (mx : Measurable x) (mr : Measurable r)
    (atom : ∀ t, J {p | r p = t} = 0) (E : Set P)
    {B : Set G} (mb : MeasurableSet B) (sym : ∀ h ∈ B, -h ∈ B) :
    let η := (J.restrict E).map x
    (η.prod η) {z | z.1 - z.2 ∈ B} ≤
      (∫⁻ p in E, earlier J x r B p ∂J) + (∫⁻ p in E, earlier J x r B p ∂J) := by
  dsimp only
  let ρ := J.restrict E
  change ((ρ.map x).prod (ρ.map x)) _ ≤ _
  let A := {z : P × P | x z.1 - x z.2 ∈ B ∧ r z.2 < r z.1}
  let T := {z : P × P | r z.2 = r z.1}
  have ma : MeasurableSet A :=
    (((mx.comp measurable_fst).sub (mx.comp measurable_snd)) mb).inter
      (measurableSet_lt (mr.comp measurable_snd) (mr.comp measurable_fst))
  have mt : MeasurableSet T := measurableSet_eq_fun
    (mr.comp measurable_snd) (mr.comp measurable_fst)
  have zero : (ρ.prod ρ) T = 0 := by
    apply Measure.measure_prod_null_of_ae_null mt
    apply Eventually.of_forall
    intro p
    exact le_bot_iff.mp (((show ρ ≤ J from Measure.restrict_le_self) _).trans (atom (r p)).le)
  have eq : (ρ.prod ρ) (Prod.swap ⁻¹' A) = (ρ.prod ρ) A := by
    rw [← Measure.map_apply measurable_swap ma,Measure.prod_swap]
  have inc : Prod.map x x ⁻¹' {z : G × G | z.1 - z.2 ∈ B} ⊆ (A ∪ Prod.swap ⁻¹' A) ∪ T := by
    intro z hz
    rcases lt_trichotomy (r z.2) (r z.1) with h | h | h
    · exact .inl (.inl ⟨hz,h⟩)
    · exact .inr h
    · have neg := sym (x z.1 - x z.2) hz
      rw [neg_sub] at neg
      exact .inl (.inr ⟨neg,h⟩)
  have bound : (ρ.prod ρ) A ≤ ∫⁻ p in E, earlier J x r B p ∂J := by
    rw [Measure.prod_apply ma]
    exact lintegral_mono fun _ ↦ (show ρ ≤ J from Measure.restrict_le_self) _
  rw [Measure.map_prod_map _ _ mx mx,
    Measure.map_apply (mx.prodMap mx) (show MeasurableSet {z : G × G | z.1 - z.2 ∈ B} from
      (measurable_fst.sub measurable_snd) mb)]
  refine (measure_mono inc).trans ((measure_union_le _ _).trans ?_)
  rw [zero,add_zero]
  refine (measure_union_le _ _).trans ?_
  rw [eq]
  exact add_le_add bound bound

end Erdos197.Limits

end

/-! ## No Fade -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G P : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace P]
    {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular] [SigmaFinite ν] [ν.IsNegInvariant]
    {J : Measure P} [SigmaFinite J] {x : P → G} {r : P → ℝ}

theorem no_fade (mx : Measurable x) (mr : Measurable r) (dom : J.map x ≤ ν)
    (atom : ∀ t, J {p | r p = t} = 0) {B : ℕ → Set G} (hb : Shrinks ν B) :
    ∀ᵐ p ∂J, ¬fades ν J x r B p := by
  apply ae_iff.mpr
  simp only [not_not]
  by_contra ne
  obtain ⟨E,me,inc,pe,fe⟩ :=
    Measure.exists_subset_measure_lt_top (fades_measurable mx mr hb) (pos_iff_ne_zero.mpr ne)
  have : IsFiniteMeasure (J.restrict E) := ⟨by simpa using fe⟩
  let ρ := (J.restrict E).map x
  have pρ : 0 < ρ Set.univ := by
    unfold ρ
    rwa [Measure.map_apply mx MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ]
  have ac : ρ ≪ ν := Measure.absolutelyContinuous_of_le
    ((Measure.map_mono Measure.restrict_le_self mx).trans dom)
  obtain ⟨c,pc,lower⟩ := near_pairs ac pρ hb
  have small := fades_integral mx mr dom hb me fe.ne inc
  have sum := small.add small
  rw [zero_add] at sum
  apply pc.not_ge
  apply ge_of_tendsto sum
  filter_upwards [lower] with n hn
  have raw := hn.trans (pair_order mx mr atom E (hb.meas n) (hb.symm n))
  have div := ENNReal.div_le_div_right raw (ν (B n))
  simp only [div_eq_mul_inv] at div ⊢
  rw [mul_assoc,ENNReal.mul_inv_cancel (hb.pos n).ne' (hb.fin n),mul_one,add_mul] at div
  rw [lintegral_mul_const _ (earlier_measurable mx mr (hb.meas n))]
  exact div

end Erdos197.Limits

end

/-! ## Loss -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ν : Measure G) [SFinite ν]

def loss (B H : Set G) (y : G) : ℝ≥0∞ := ν {h | h ∈ B ∧ h+y ∉ H}

theorem loss_measurable {B H : Set G} (mb : MeasurableSet B) (mh : MeasurableSet H) :
    Measurable (loss ν B H) := by
  have m : MeasurableSet {p : G × G | p.2 ∈ B ∧ p.2+p.1 ∉ H} :=
    (measurable_snd mb).inter ((measurable_snd.add measurable_fst) mh.compl)
  exact measurable_measure_prodMk_left m

theorem total_loss {B H : Set G} (mh : MeasurableSet H)
    {ε : ℝ≥0∞} (small : ∀ h ∈ B, ν {x | x ∈ H ∧ h+x ∉ H} ≤ ε)
    (mb : MeasurableSet B) :
    (∫⁻ y in H, loss ν B H y ∂ν) ≤ ε * ν B := by
  let E := {p : G × G | p.2+p.1 ∉ H}
  have m : MeasurableSet E := (measurable_snd.add measurable_fst) mh.compl
  have e : (∫⁻ y in H, loss ν B H y ∂ν) = ((ν.restrict H).prod (ν.restrict B)) E := by
    rw [Measure.prod_apply m]
    apply lintegral_congr
    intro y
    rw [Measure.restrict_apply (measurable_prodMk_left m),Set.inter_comm]
    rfl
  rw [e,Measure.prod_apply_symm m,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem mb] with h hb
  rw [Measure.restrict_apply (measurable_prodMk_right m),Set.inter_comm]
  exact small h hb

end Erdos197.Limits

end

/-! ## Density Sequence -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [FirstCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular] [SFinite ν]

theorem density_sequence {H : Set G} (mh : MeasurableSet H) (fin : ν H ≠ ∞) :
    ∃ B : ℕ → Set G, Shrinks ν B ∧
      ∀ᵐ y ∂ν.restrict H, Tendsto (fun n ↦ loss ν (B n) H y / ν (B n)) atTop (𝓝 0) := by
  let ε (n : ℕ) := (1/2 : ℝ)^n
  let U (n : ℕ) := {h : G | ν {x | x ∈ H ∧ h+x ∉ H} ≤ ENNReal.ofReal (ε n)}
  have hu (n : ℕ) : U n ∈ 𝓝 (0 : G) := small_shift mh fin (by unfold ε; positivity)
  obtain ⟨B,hb,inc⟩ := shrink_inside ν U hu
  let g := fun (n : ℕ) (y : G) ↦ loss ν (B n) H y / ν (B n)
  have m (n : ℕ) : Measurable (g n) :=
    (loss_measurable ν (hb.meas n) mh).div_const _
  have small (n : ℕ) : (∫⁻ y in H, g n y ∂ν) ≤ ENNReal.ofReal (ε n) := by
    have a := total_loss ν (ε := ENNReal.ofReal (ε n)) mh (fun h (hh : h ∈ B n) ↦ inc n hh) (hb.meas n)
    simp only [g,div_eq_mul_inv]
    rw [lintegral_mul_const _ (loss_measurable ν (hb.meas n) mh)]
    apply (mul_le_mul_of_nonneg_right a (bot_le : (0 : ℝ≥0∞) ≤ (ν (B n))⁻¹)).trans
    rw [mul_assoc,ENNReal.mul_inv_cancel (hb.pos n).ne' (hb.fin n),mul_one]
  have sm : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have e : (∫⁻ y in H, ∑' n, g n y ∂ν) ≠ ∞ := by
    rw [lintegral_tsum (fun n ↦ (m n).aemeasurable)]
    exact ((ENNReal.tsum_le_tsum small).trans_lt sm.tsum_ofReal_lt_top).ne
  refine ⟨B,hb,?_⟩
  filter_upwards [ae_lt_top (Measurable.tsum m) e] with y hy
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne

end Erdos197.Limits

end

/-! ## Hit Shift -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G P : Type} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace P]
    {ν : Measure G} [ν.IsAddLeftInvariant] [ν.IsNegInvariant]
    {J : Measure P} {x : P → G} {r : P → ℝ}

theorem hit_shift (mx : Measurable x) (dom : J.map x ≤ ν)
    {H : Set G} (mh : MeasurableSet H)
    {B : ℕ → Set G} (mb : ∀ n, MeasurableSet (B n))
    {p : P} (many : ¬fades ν J x r B p)
    {y : G} (dense : Tendsto (fun n ↦ loss ν (B n) H y / ν (B n)) atTop (𝓝 0))
    {ok : P → Prop} (good : ∀ᵐ q ∂J, ok q) :
    ∃ q, ok q ∧ r q < r p ∧ x p - x q + y ∈ H := by
  by_contra h
  apply many
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds dense (fun _ ↦ bot_le)
  intro n
  apply ENNReal.div_le_div_right
  let V := {a | a ∈ B n ∧ a+y ∉ H}
  have mv : MeasurableSet V := (mb n).inter ((measurable_add_const y) mh.compl)
  refine le_trans ?_ (reflected_le mx dom mv (x p))
  apply measure_mono_ae
  filter_upwards [good] with q hq
  exact fun hp ↦ ⟨hp.1,fun hy ↦ h ⟨q,hq,hp.2,hy⟩⟩

end Erdos197.Limits

end

/-! ## Rich Points -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G P : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [FirstCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    [MeasurableSpace P] {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular] [SigmaFinite ν]
    [ν.IsNegInvariant] {J : Measure P} [SigmaFinite J] {x : P → G} {r : P → ℝ}
    {C : P → Bool}

theorem rich_points (mx : Measurable x) (mr : Measurable r) (mc : Measurable C)
    (dom : J.map x ≤ ν) (atom : ∀ t, J {p | r p = t} = 0)
    {H : Set G} (mh : MeasurableSet H) (fh : ν H ≠ ∞) :
    ∃ D : P → Prop, (∀ᵐ p ∂J, D p) ∧
      ∀ p y, D p → D y → x y ∈ H → ∀ ok : P → Prop, (∀ᵐ q ∂J, ok q) →
        ∃ q, ok q ∧ C q = C p ∧ r q < r p ∧ x p - x q + x y ∈ H := by
  obtain ⟨B,hb,den⟩ := density_sequence mh fh
  let M := fun c ↦ J.restrict {p | C p = c}
  have sub (c) : M c ≤ J := Measure.restrict_le_self
  have dm (c) : (M c).map x ≤ ν := (Measure.map_mono (sub c) mx).trans dom
  have col (c) : MeasurableSet {p | C p = c} := mc (measurableSet_singleton c)
  have many : ∀ᵐ p ∂J, ¬fades ν (M (C p)) x r B p := by
    have h : ∀ c, ∀ᵐ p ∂J, C p = c → ¬fades ν (M c) x r B p := by
      intro c
      apply (ae_restrict_iff' (col c)).mp
      apply no_fade mx mr (dm c) _ hb
      exact fun t ↦ le_bot_iff.mp ((sub c _).trans (atom t).le)
    filter_upwards [ae_all_iff.mpr h] with p hp
    exact hp (C p) rfl
  have full := ae_of_ae_map (μ := J) mx.aemeasurable
    (((ae_restrict_iff' mh).mp den).filter_mono (ae_mono dom))
  refine ⟨_,many.and full,?_⟩
  intro p y hp hy mem ok good
  have ae : ∀ᵐ q ∂M (C p), ok q ∧ C q = C p :=
    (ae_restrict_of_ae good).and (ae_restrict_mem (col _))
  obtain ⟨q,⟨g,c⟩,l,m⟩ := hit_shift mx (dm (C p)) mh hb.meas hp.1 (hy.2 mem) ae
  exact ⟨q,g,c,l,m⟩

end Erdos197.Limits

end

/-! ## Rich Family -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [T2Space K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    {κ : Kernel (ℝ × K) Label} [IsMarkovKernel κ]
    {μ : Measure K} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {J : Measure (Point K)} [SigmaFinite J]

theorem rich_family (κ : Kernel (ℝ × K) Label) [IsMarkovKernel κ]
    (dom : J.map Prod.fst ≤ volume.prod μ)
    {r : Point K → ℝ} (mr : Measurable r) (atom : ∀ t, J {p | r p = t} = 0) :
    ∃ D : Point K → Prop, (∀ᵐ p ∂J, D p) ∧ ∀ p y, D p → D y → Reaches κ J r p y := by
  let ν := (volume : Measure ℝ).prod μ
  let _ : TopologicalSpace.PseudoMetrizableSpace (ℝ × K) :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  let _ : ν.IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  let H (T : Test) := {x | 0 < T.prob κ x}
  have mh (T : Test) : MeasurableSet (H T) :=
    measurableSet_lt measurable_const (T.prob_measurable κ)
  have fh (T : Test) : ν (H T) ≠ ∞ := by
    have inc : H T ⊆ Set.Ioo (T.start : ℝ) (T.stop : ℝ) ×ˢ (Set.univ : Set K) := by
      intro x hx
      exact ⟨Classical.byContradiction fun h ↦ (show 0 < T.prob κ x from hx).ne' (T.prob_off κ h),Set.mem_univ _⟩
    refine ne_of_lt ((measure_mono inc).trans_lt ?_)
    unfold ν
    rw [Measure.prod_prod,Real.volume_Ioo,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  have mc : Measurable (fun p : Point K ↦ p.2.1) := measurable_fst.comp measurable_snd
  choose D full move using fun T ↦ rich_points (ν := ν) measurable_fst mr mc dom atom (mh T) (fh T)
  refine ⟨fun p ↦ ∀ T, D T p,ae_all_iff.mpr full,?_⟩
  intro p y hp hy T hit
  exact move T p y (hp T) (hy T) hit

theorem rich_set (dom : J.map Prod.fst ≤ volume.prod μ)
    (atom : ∀ t, J {p | value p = t} = 0)
    (supp : ∀ᵐ p ∂J, 0 < p.1.1 ∧ admits κ p.1 p.2)
    (row : ∀ᵐ z ∂(volume.prod μ), ∀ᵐ x ∂(volume.prod μ),
      Test.row κ x z ∧ Test.row κ (2 • z-x) z) :
    ∃ D : Point K → Prop, RichSet κ J D := by
  have mv : Measurable (value : Point K → ℝ) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  obtain ⟨A,fa,down⟩ := rich_family κ dom mv atom
  have atom' (t : ℝ) : J {p | -value p = t} = 0 := by
    simp only [neg_eq_iff_eq_neg]
    exact atom (-t)
  obtain ⟨B,fb,up⟩ := rich_family κ dom mv.neg atom'
  have rows : ∀ᵐ p ∂J, ∀ᵐ q ∂J, ValidRow κ p q := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (row.filter_mono (ae_mono dom))] with p hp
    filter_upwards [supp,ae_of_ae_map measurable_fst.aemeasurable
      (hp.filter_mono (ae_mono dom))] with q hq h
    exact ⟨hq.1,hq.2,h⟩
  exact ⟨fun p ↦ (0 < p.1.1 ∧ admits κ p.1 p.2) ∧ (∀ᵐ q ∂J, ValidRow κ p q) ∧ A p ∧ B p,
    ⟨supp.and (rows.and (fa.and fb)),fun _ h ↦ h.1.1,fun _ h ↦ h.1.2,
    fun _ h ↦ h.2.1,fun p y hp hy ↦ down p y hp.2.2.1 hy.2.2.1,
    fun p y hp hy ↦ up p y hp.2.2.2 hy.2.2.2⟩⟩

end Erdos197.Limits

end

/-! ## Marked -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

theorem ae_positive_time {K : Type} [MeasurableSpace K] (μ : Measure K) [SFinite μ] :
    ∀ᵐ x ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod μ), 0 < x.1 := by
  apply ae_iff.mpr
  have inc : {x : ℝ × K | ¬0 < x.1} ⊆ (Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ :=
    fun _ hx ↦ ⟨hx,Set.mem_univ _⟩
  apply measure_mono_null inc
  rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioi.compl,
    Set.compl_inter_self,measure_empty,zero_mul]

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
  [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
  (hu : Diverges U) (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ]
  [μ.IsAddHaarMeasure]

include μ in
theorem marked : ∃ D, RichSet (S.labels w hu) (S.joint w hu) D := by
  let _ : Countable S.phase := S.small
  have pos : ∀ᵐ p ∂S.joint w hu, 0 < p.1.1 := by
    apply ae_of_ae_map (p := fun x : S.Axis ↦ 0 < x.1) measurable_fst.aemeasurable
    rw [S.joint_base w hu μ]
    exact ae_positive_time μ
  have dom : (S.joint w hu).map Prod.fst ≤ volume.prod μ := by
    rw [S.joint_base w hu μ]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have supp : ∀ᵐ p ∂S.joint w hu, admits (S.labels w hu) p.1 p.2 := by
    rw [← S.recover w hu μ]
    exact joint_admits _ _
  have : SigmaFinite (S.joint w hu) := by
    apply SigmaFinite.of_map _ measurable_fst.aemeasurable
    rw [S.joint_base w hu μ]
    infer_instance
  exact rich_set dom (S.rank_null w hu) (pos.and supp) (S.rows hu μ)

end Spectrum
end Erdos197.Limits

end

/-! ## Sections -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] [AddCommGroup K]

/-- One exceptional null set works simultaneously for all supported triples. -/
structure Sections (κ : Kernel (ℝ × K) Label) (ν : Measure (ℝ × K))
    (W : Set (ℝ × K)) : Prop where
  meas : MeasurableSet W
  full : ∀ᵐ x ∂ν, x ∈ W
  pos : ∀ x ∈ W, 0 < x.1
  labels : ∀ x ∈ W, ∀ᵐ l ∂κ x, 0 < share κ l.1 x ∧ l.2.val = rating κ l.1 x
  strong : ∀ x ∈ W, ∀ z ∈ W, ∀ y ∈ W, y = 2 • z - x → ∀ c,
    0 < share κ c x → 0 < share κ c z → 0 < share κ c y →
      Extreme (rating κ c x) (rating κ c z) (rating κ c y)

theorem RichSet.realized {κ : Kernel (ℝ × K) Label} [IsMarkovKernel κ]
    {J : Measure (Point K)} {D : Point K → Prop} (h : RichSet κ J D)
    {x : ℝ × K} (dx : ∀ᵐ l ∂κ x, D (x,l)) :
    ∀ᵐ l ∂κ x, 0 < share κ l.1 x ∧ l.2.val = rating κ l.1 x := by
  have e (c : Bool) : ∀ᵐ l ∂κ x, l.1 = c → 0 < share κ c x := by
    by_cases p : 0 < share κ c x
    · exact Eventually.of_forall fun _ _ ↦ p
    have zero : κ x (shade c) = 0 :=
      (measureReal_eq_zero_iff).mp (le_antisymm (not_lt.mp p) (share_bounds κ c x).1)
    apply ae_iff.mpr
    exact measure_mono_null (fun _ b ↦ Classical.byContradiction fun hc ↦ b
      (fun hl ↦ (hc hl).elim)) zero
  filter_upwards [dx,ae_all_iff.mpr e] with l dl hl
  have p := hl l.1 rfl
  obtain ⟨m,dm,c,v⟩ := h.point_rating dx p
  exact ⟨p,(h.unique dm dl c.symm).trans v⟩

theorem RichSet.sections {κ : Kernel (ℝ × K) Label} [IsMarkovKernel κ]
    {J : Measure (Point K)} {D : Point K → Prop} (h : RichSet κ J D)
    {ν : Measure (ℝ × K)} [SFinite ν] (eq : ν ⊗ₘ κ = J) :
    ∃ W, Sections κ ν W := by
  have full := h.full
  rw [← eq] at full
  have a := Measure.ae_ae_of_ae_compProd full
  obtain ⟨N,inc,mn,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp a)
  have good (x) (hx : x ∈ Nᶜ) : ∀ᵐ l ∂κ x, D (x,l) :=
    Classical.byContradiction (fun bad ↦ hx (inc bad))
  refine ⟨Nᶜ,mn.compl,ae_iff.mpr ?_,?_,fun x hx ↦ h.realized (good x hx),?_⟩
  · simpa using zero
  · intro x hx
    obtain ⟨l,hl⟩ := (good x hx).exists
    exact h.pos _ hl
  · exact fun x hx z hz y hy ap _ ↦ h.strong (good x hx) (good z hz) (good y hy) ap

namespace Spectrum

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
  [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
  (hu : Diverges U) (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ]
  [μ.IsAddHaarMeasure]

theorem sections : ∃ W, Sections (S.labels w hu)
    ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) W := by
  obtain ⟨D,h⟩ := S.marked hu μ
  exact h.sections (S.recover w hu μ)

end Spectrum
end Erdos197.Limits

end

/-! ## Closed Offsets -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular]

theorem closed_offsets {A C : Set G} (mc : MeasurableSet C) (fc : ν C ≠ ∞)
    (dom : ∀ a : G, ν.map (fun x ↦ x+x-a) ≤ ν)
    {R : Set G} (avoid : ∀ b ∈ R, ν {x | x ∈ A ∧ x+x-b ∈ C} = 0)
    {a : G} (lim : a ∈ closure R) :
    ν {x | x ∈ A ∧ x+x-a ∈ C} = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply ENNReal.le_of_forall_pos_le_add
  intro ε ep _
  rw [zero_add]
  have small := small_shift mc fc (show (0 : ℝ) < ε by exact_mod_cast ep)
  rw [ENNReal.ofReal_coe_nnreal] at small
  have cv : Tendsto (fun b ↦ a-b) (𝓝 a) (𝓝 0) := by
    have t : Tendsto (fun b ↦ a-b) (𝓝 a) (𝓝 (a-a)) :=
      (continuous_const.sub continuous_id).tendsto a
    rwa [sub_self] at t
  obtain ⟨b,hb,near⟩ := ((mem_closure_iff_frequently.mp lim).and_eventually
    (cv.eventually small)).exists
  let V := {y | y ∈ C ∧ (a-b)+y ∉ C}
  let T := fun x : G ↦ x+x-a
  have mv : MeasurableSet V := mc.inter ((continuous_const.add continuous_id).measurable mc.compl)
  have mt : Measurable T := ((continuous_id.add continuous_id).sub continuous_const).measurable
  have inc : {x | x ∈ A ∧ x+x-a ∈ C} ⊆ {x | x ∈ A ∧ x+x-b ∈ C} ∪ (T ⁻¹' V) := by
    rintro x ⟨hx,hy⟩
    by_cases h : x+x-b ∈ C
    · exact .inl ⟨hx,h⟩
    exact .inr ⟨hy,show (a-b)+(x+x-a) ∉ C by rwa [show a-b+(x+x-a) = x+x-b by abel]⟩
  refine (measure_mono inc).trans ((measure_union_le _ _).trans ?_)
  rw [avoid b hb,zero_add,← Measure.map_apply mt mv]
  exact (dom a V).trans near

end Erdos197.Limits

end

/-! ## Miss -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ν : Measure G) [SFinite ν] {f : G → G}

def miss (f : G → G) (B H : Set G) (y : G) : ℝ≥0∞ := ν {h | h ∈ B ∧ f h+y ∉ H}

theorem miss_measurable (mf : Measurable f) {B H : Set G}
    (mb : MeasurableSet B) (mh : MeasurableSet H) :
    Measurable (miss ν f B H) := by
  have m : MeasurableSet {p : G × G | p.2 ∈ B ∧ f p.2+p.1 ∉ H} :=
    (measurable_snd mb).inter (((mf.comp measurable_snd).add measurable_fst) mh.compl)
  exact measurable_measure_prodMk_left m

theorem total_miss (mf : Measurable f) {B H : Set G} (mh : MeasurableSet H)
    {ε : ℝ≥0∞} (small : ∀ h ∈ B, ν {x | x ∈ H ∧ f h+x ∉ H} ≤ ε)
    (mb : MeasurableSet B) :
    (∫⁻ y in H, miss ν f B H y ∂ν) ≤ ε * ν B := by
  let E := {p : G × G | f p.2+p.1 ∉ H}
  have m : MeasurableSet E := ((mf.comp measurable_snd).add measurable_fst) mh.compl
  have e : (∫⁻ y in H, miss ν f B H y ∂ν) = ((ν.restrict H).prod (ν.restrict B)) E := by
    rw [Measure.prod_apply m]
    apply lintegral_congr
    intro y
    rw [Measure.restrict_apply (measurable_prodMk_left m),Set.inter_comm]
    rfl
  rw [e,Measure.prod_apply_symm m,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem mb] with h hb
  rw [Measure.restrict_apply (measurable_prodMk_right m),Set.inter_comm]
  exact small h hb

variable {ν} [TopologicalSpace G]

theorem miss_limit (mf : Measurable f) {H : Set G} (mh : MeasurableSet H)
    {B : ℕ → Set G} (hb : Shrinks ν B)
    (inc : ∀ n, ∀ h ∈ B n, ν {x | x ∈ H ∧ f h+x ∉ H} ≤ ENNReal.ofReal ((1/2 : ℝ)^n)) :
    ∀ᵐ y ∂ν.restrict H, Tendsto (fun n ↦ miss ν f (B n) H y / ν (B n)) atTop (𝓝 0) := by
  let ε (n : ℕ) := (1/2 : ℝ)^n
  let g := fun (n : ℕ) (y : G) ↦ miss ν f (B n) H y / ν (B n)
  have m (n : ℕ) : Measurable (g n) :=
    (miss_measurable ν mf (hb.meas n) mh).div_const _
  have small (n : ℕ) : (∫⁻ y in H, g n y ∂ν) ≤ ENNReal.ofReal (ε n) := by
    have a := total_miss ν mf (ε := ENNReal.ofReal (ε n)) mh (inc n) (hb.meas n)
    simp only [g,div_eq_mul_inv]
    rw [lintegral_mul_const _ (miss_measurable ν mf (hb.meas n) mh)]
    apply (mul_le_mul_of_nonneg_right a (bot_le : (0 : ℝ≥0∞) ≤ (ν (B n))⁻¹)).trans
    rw [mul_assoc,ENNReal.mul_inv_cancel (hb.pos n).ne' (hb.fin n),mul_one]
  have sm : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have e : (∫⁻ y in H, ∑' n, g n y ∂ν) ≠ ∞ := by
    rw [lintegral_tsum (fun n ↦ (m n).aemeasurable)]
    exact ((ENNReal.tsum_le_tsum small).trans_lt sm.tsum_ofReal_lt_top).ne
  filter_upwards [ae_lt_top (Measurable.tsum m) e] with y hy
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne

end Erdos197.Limits

end

/-! ## Joint Density -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [FirstCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular] [SFinite ν]

theorem joint_density {A C : Set G} (ma : MeasurableSet A) (fa : ν A ≠ ∞)
    (mc : MeasurableSet C) (fc : ν C ≠ ∞) :
    ∃ D : G → Prop, (∀ᵐ x ∂ν, D x) ∧ ∀ x y, D x → D y → x ∈ A → y ∈ C →
      0 < ν {h | h+x ∈ A ∧ (h+h)+y ∈ C} := by
  let ε (n : ℕ) := (1/2 : ℝ)^n
  let U (n : ℕ) := {h : G | ν {x | x ∈ A ∧ h+x ∉ A} ≤ ENNReal.ofReal (ε n) ∧
    ν {y | y ∈ C ∧ (h+h)+y ∉ C} ≤ ENNReal.ofReal (ε n)}
  have hu (n : ℕ) : U n ∈ 𝓝 (0 : G) := by
    have d : Tendsto (fun x : G ↦ x+x) (𝓝 0) (𝓝 0) := by
      have t : Tendsto (fun x : G ↦ x+x) (𝓝 (0 : G)) (𝓝 (0+0)) :=
        (continuous_id.add continuous_id).tendsto 0
      rwa [zero_add] at t
    have p : 0 < ε n := by unfold ε; positivity
    exact (small_shift ma fa p).and (d.eventually (small_shift mc fc p))
  obtain ⟨B,hb,inc⟩ := shrink_inside ν U hu
  have la := miss_limit measurable_id ma hb (fun n h hh ↦ (inc n hh).1)
  have lc := miss_limit (measurable_id.add measurable_id) mc hb (fun n h hh ↦ (inc n hh).2)
  refine ⟨_,((ae_restrict_iff' ma).mp la).and ((ae_restrict_iff' mc).mp lc),?_⟩
  intro x y dx dy ax cy
  have sum := (dx.1 ax).add (dy.2 cy)
  rw [zero_add] at sum
  obtain ⟨n,hn⟩ := (sum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
  by_contra! zero
  let E := {h | h ∈ B n ∧ h+x ∉ A}
  let F := {h | h ∈ B n ∧ (h+h)+y ∉ C}
  let R := {h | h+x ∈ A ∧ (h+h)+y ∈ C}
  have sub : B n ⊆ E ∪ F ∪ R := by
    intro h hh
    by_cases a : h+x ∈ A
    · by_cases b : h+h+y ∈ C
      · exact .inr ⟨a,b⟩
      exact .inl (.inr ⟨hh,b⟩)
    exact .inl (.inl ⟨hh,a⟩)
  have le : ν (B n) ≤ ν E + ν F := by
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    have z : ν R = 0 := le_bot_iff.mp zero
    rw [z,add_zero]
    exact measure_union_le _ _
  change ν E / ν (B n) + ν F / ν (B n) < 1 at hn
  rw [← ENNReal.add_div] at hn
  apply hn.not_ge
  exact (ENNReal.div_self (hb.pos n).ne' (hb.fin n)).symm.le.trans (ENNReal.div_le_div_right le _)

end Erdos197.Limits

end

/-! ## Strong Offsets -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [FirstCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular] [SFinite ν]

theorem strong_offsets {A C : Set G} (ma : MeasurableSet A) (fa : ν A ≠ ∞)
    (mc : MeasurableSet C) (fc : ν C ≠ ∞)
    (dom : ∀ a : G, ν.map (fun x ↦ x+x-a) ≤ ν)
    {R : Set G} (avoid : ∀ b ∈ R, ν {x | x ∈ A ∧ x+x-b ∈ C} = 0) :
    ∃ D : G → Prop, (∀ᵐ x ∂ν, D x) ∧ ∀ x y, D x → D y →
      ∀ a ∈ closure R, x+x-a = y → x ∈ A → y ∉ C := by
  obtain ⟨D,full,good⟩ := joint_density ma fa mc fc
  refine ⟨D,full,?_⟩
  intro x y dx dy a ha e ax cy
  have pos := good x y dx dy ax cy
  have z := closed_offsets mc fc dom avoid ha
  have pre := (measurePreserving_add_left ν x).quasiMeasurePreserving.preimage_null z
  apply pos.ne'
  apply measure_mono_null _ pre
  rintro h ⟨l,r⟩
  change x+h ∈ A ∧ x+h+(x+h)-a ∈ C
  rw [show x+h+(x+h)-a = h+h+y by rw [← e]; abel,add_comm x h]
  exact ⟨l,r⟩

end Erdos197.Limits

end

/-! ## Tight Cut -/

noncomputable section
namespace Erdos197.Limits
open Filter MeasureTheory Topology CompactlySupported
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [ν.Regular]

theorem tight_cut {K : Set X} (hk : IsCompact K) {ε : ℝ} (ep : 0 < ε) :
    ∃ F : C_c(X, ℝ), (∀ x ∈ K, F x = 1) ∧ (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      (∫ x, F x ∂ν) ≤ ν.real K + ε := by
  obtain ⟨V,inc,vo,small⟩ := K.exists_isOpen_le_add ν (ENNReal.ofReal_pos.mpr ep).ne'
  obtain ⟨F,one,sub,bd⟩ := Sampled.bump hk vo inc
  refine ⟨F,one,bd,?_⟩
  have kfin : ν K ≠ ∞ := hk.measure_lt_top.ne
  have fin : ν K + ENNReal.ofReal ε ≠ ∞ := ENNReal.add_ne_top.mpr ⟨kfin,ENNReal.ofReal_ne_top⟩
  have fv := (lt_of_le_of_lt small (lt_top_iff_ne_top.mpr fin)).ne
  have iv : Integrable F ν :=
    F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have eq : (∫ x in V, F x ∂ν) = ∫ x, F x ∂ν := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (mt (@sub _) hx)
  rw [← eq]
  apply (integral_mono iv.integrableOn (integrableOn_const (C := (1 : ℝ)) fv)
    (fun x ↦ (bd x).2)).trans
  rw [setIntegral_const,smul_eq_mul,mul_one]
  have le := ENNReal.toReal_mono fin small
  rwa [ENNReal.toReal_add kfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ep.le] at le

omit [LocallyCompactSpace X] in
theorem compact_bound [SigmaFinite ν] {g : X → ℝ} (mg : Measurable g)
    (ig : Integrable g ν)
    (bound : ∀ K : Set X, IsCompact K → (∫ x in K, g x ∂ν) ≤ ν.real K) :
    ∀ᵐ x ∂ν, g x ≤ 1 := by
  apply ae_iff.mpr
  by_contra ne
  have m : MeasurableSet {x | ¬ g x ≤ 1} := (measurableSet_le mg measurable_const).compl
  obtain ⟨A,ma,sub,pos,fin⟩ := Measure.exists_subset_measure_lt_top m (pos_iff_ne_zero.mpr ne)
  obtain ⟨K,inc,hk,pk⟩ := ma.exists_lt_isCompact_of_ne_top fin.ne pos
  let _ : IsFiniteMeasure (ν.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have h : ∀ᵐ x ∂ν.restrict K, 0 < g x - 1 := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact sub_pos.mpr (not_le.mp (sub (inc hx)))
  have z : (∫ x in K, g x - 1 ∂ν) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae (h.mono fun _ hx ↦ hx.le))
    rw [integral_sub ig.integrableOn (integrable_const (1 : ℝ)),setIntegral_const,
      smul_eq_mul,mul_one,sub_nonpos]
    exact bound K hk
  have e := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun _ hx ↦ hx.le)
    (ig.integrableOn.sub (integrable_const (1 : ℝ)))).mp z
  have : NeZero (ν.restrict K) := ⟨by
    intro eq
    exact pk.ne' (Measure.restrict_eq_zero.mp eq)⟩
  obtain ⟨x,hx,ex⟩ := (h.and e).exists
  exact hx.ne' ex

end Erdos197.Limits

end

/-! ## Weak Disjoint -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter CompactlySupported

variable {X : Type} [MeasurableSpace X] {ν : Measure X}

theorem weighted_integrable {A V : X → ℝ} (ha : Integrable A ν)
    (hv : Measurable V) (bound : ∀ x, 0 ≤ V x ∧ V x ≤ 1) :
    Integrable (fun x ↦ A x * V x) ν := by
  refine ha.norm.mono' (ha.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖A x * V x‖ ≤ ‖A x‖
  rw [norm_mul,Real.norm_eq_abs (V x),abs_of_nonneg (bound x).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (bound x).2

theorem weighted_lower {A V : X → ℝ} (ha : Integrable A ν)
    (nn : ∀ x, 0 ≤ A x) (hv : Measurable V) (bound : ∀ x, 0 ≤ V x ∧ V x ≤ 1)
    {K : Set X} (mk : MeasurableSet K) (one : ∀ x ∈ K, V x = 1) :
    (∫ x in K, A x ∂ν) ≤ ∫ x, A x * V x ∂ν := by
  refine le_trans ?_ (setIntegral_le_integral (s := K) (weighted_integrable ha hv bound)
    (Eventually.of_forall fun x ↦ mul_nonneg (nn x) (bound x).1))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem mk] with x hx
  exact (show A x * V x = A x by rw [one x hx,mul_one]).symm

variable [TopologicalSpace X] [T2Space X] [BorelSpace X] [LocallyCompactSpace X] [ν.Regular] [SigmaFinite ν]

theorem weak_disjoint {T : X → X} (ct : Continuous T) (inj : Function.Injective T)
    {C : Set X} (mc : MeasurableSet C) (inc : ∀ x, T x ∈ C)
    (eq : ν.map T = ν.restrict C) {A B : X → ℝ}
    (ma : Measurable A) (mb : Measurable B) (ia : Integrable A ν) (ib : Integrable B ν)
    (na : ∀ x, 0 ≤ A x) (nb : ∀ x, 0 ≤ B x)
    (bound : ∀ F : C_c(X, ℝ), (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      (∫ x, A x * F (T x) ∂ν) + (∫ y, B y * F y ∂ν) ≤ ∫ y, F y ∂ν) :
    ∀ᵐ x ∂ν, A x + B (T x) ≤ 1 := by
  have dom : ν.map T ≤ ν := eq.le.trans Measure.restrict_le_self
  have it := (ib.mono_measure dom).comp_measurable ct.measurable
  apply compact_bound (ma.add (mb.comp ct.measurable)) (ia.add it)
  intro K hk
  have im := hk.image ct
  have same : ν.real (T '' K) = ν.real K := by
    have e := Measure.map_apply (μ := ν) ct.measurable im.measurableSet
    have sub : T '' K ⊆ C := Set.image_subset_iff.mpr fun x _ ↦ inc x
    rw [eq,Measure.restrict_apply' mc,Set.inter_eq_self_of_subset_left sub,
      Set.preimage_image_eq _ inj] at e
    exact congrArg ENNReal.toReal e
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨F,one,bd,cut⟩ := tight_cut (ν := ν) im ep
  rw [same] at cut
  have h (x) (hx : x ∈ K) : F (T x) = 1 := one _ (Set.mem_image_of_mem T hx)
  have m := F.continuous.measurable
  have mf := m.comp ct.measurable
  have l := weighted_lower ia na mf (fun x ↦ bd (T x)) hk.measurableSet h
  have r := weighted_lower it (fun x ↦ nb (T x)) mf (fun x ↦ bd (T x)) hk.measurableSet h
  have ub := integral_mono_measure dom
    (Eventually.of_forall fun x ↦ mul_nonneg (nb x) (bd x).1) (weighted_integrable ib m bd)
  have mB : Measurable (fun x ↦ B x * F x) := mb.mul m
  rw [integral_map ct.measurable.aemeasurable mB.aestronglyMeasurable] at ub
  simp only [Pi.add_apply]
  rw [integral_add ia.integrableOn it.integrableOn]
  exact (add_le_add l (r.trans ub)).trans ((bound F bd).trans cut)

end Erdos197.Limits

end

/-! ## Time Test -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical

def timeTest (a b : ℚ) (c : Bool) : Test := ⟨a,b,c,-1,2⟩

theorem timeTest_holds (a b : ℚ) (c : Bool) (w : Avoiding) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (timeTest a b c).holds w n j ↔
      ((a : ℝ) * n < j ∧ (j : ℝ) < b * (n : ℝ)) ∧ w.color j = c := by
  have h := score_bounds w hn j
  simp only [Test.holds,timeTest,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat]
  have l : -1 < score w n j := by linarith
  have r : score w n j < 2 := by linarith
  simp [l,r,and_assoc]

theorem timeTest_prob {K : Type} [MeasurableSpace K] (κ : Kernel (ℝ × K) Label)
    (a b : ℚ) (c : Bool) (x : ℝ × K) :
    (timeTest a b c).prob κ x = (Set.Ioo (a : ℝ) b).indicator
      (fun t ↦ share κ c (t,x.2)) x.1 := by
  by_cases hx : x.1 ∈ Set.Ioo (a : ℝ) b
  · rw [Set.indicator_of_mem hx]
    have eq : Prod.mk x ⁻¹' (timeTest a b c).window K = shade c := by
      ext l
      simp only [Set.mem_preimage,Test.window,timeTest,shade,Set.mem_ofPred_eq,
        Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,hx.1,hx.2,true_and]
      exact and_iff_left ⟨by linarith [l.2.property.1],by linarith [l.2.property.2]⟩
    rw [Test.prob,eq]
    rfl
  rw [Set.indicator_of_notMem hx]
  exact Test.prob_off _ _ hx

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (w : Avoiding) (T : Test) (hu : Diverges U)
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem test_real (start : 0 ≤ (T.start : ℝ)) {D : ℕ} (bound : (T.stop : ℝ) ≤ D)
    (F : S.Axis → ℝ) (hf : Continuous F) (bd : ∀ x, ‖F x‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ range (D*n),
      if T.holds w n j then F (S.location n j) else 0) / (n : ℝ))
      (U : Filter ℕ) (𝓝 (∫ x, T.prob (S.labels w hu) x * F x ∂(volume.prod μ))) := by
  have cv := S.test_limit w T hu μ start bound (fun x ↦ (F x : ℂ))
    (Complex.continuous_ofReal.comp hf) (fun x ↦ by simpa using bd x)
  have e (n j : ℕ) : T.sample w n j * (F (S.location n j) : ℂ) =
      Complex.ofReal (if T.holds w n j then F (S.location n j) else (0 : ℝ)) := by
    unfold Test.sample
    split <;> simp
  simp only [e,← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_mul,integral_complex_ofReal] at cv
  have re := (Complex.continuous_re.tendsto _).comp cv
  simpa only [Function.comp_def,Complex.ofReal_re] using re

end Spectrum
end Erdos197.Limits

end

/-! ## Early Count -/

noncomputable section
namespace Erdos197.Limits
open Filter Finset
open scoped Classical

structure Early (w : Avoiding) (m : ℕ) (A B : Test) : Prop where
  start : 0 < (A.start : ℝ)
  target : 0 < (B.start : ℝ)
  first : A.color = w.color m
  last : B.color = w.color m
  gap : A.hi ≤ B.lo

namespace Early

variable {w : Avoiding} {m : ℕ} {A B : Test} (e : Early w m A B)
    {U : Ultrafilter ℕ}
include e

theorem separated (hu : Diverges U) :
    ∀ᶠ (n : ℕ) in U, ∀ j : ℕ, A.holds w n j → m ≤ j ∧ ¬B.holds w n (2*j-m) := by
  obtain ⟨M,hM⟩ := w.bounded (w.color m) (w.pos m+1)
  filter_upwards [hu 0,hu ((max m M : ℕ) / (A.start : ℝ))] with n pos big
  intro j hj
  have t : (max m M : ℕ) < j := by
    exact_mod_cast (((div_lt_iff₀ e.start).mp big).trans
      ((mul_comm (n : ℝ) A.start).trans_lt hj.1))
  obtain ⟨mj,bound⟩ := max_lt_iff.mp t
  have cj := hj.2.2.1.trans e.first
  have before : w.pos m < w.pos j := by
    by_contra! h
    exact bound.asymm (hM j cj (by omega))
  refine ⟨mj.le,fun hy ↦ ?_⟩
  have cy := (hy.2.2.1.trans e.last).trans cj.symm
  have gap : (A.hi : ℝ) ≤ B.lo := by exact_mod_cast e.gap
  have lt := hj.2.2.2.2.trans (gap.trans_lt hy.2.2.2.1)
  exact w.avoid cj.symm cy (by omega) before ((score_lt w (by exact_mod_cast pos) cy.symm).mp lt)

theorem count (hu : Diverges U) {D L : ℕ} (le : 2*D ≤ L) :
    ∀ᶠ (n : ℕ) in U, ∀ F : ℕ → ℝ, (∀ i, 0 ≤ F i) →
      (∑ j ∈ range (D*n), if A.holds w n j then F (2*j-m) else 0) +
      (∑ i ∈ range (L*n), if B.holds w n i then F i else 0) ≤
      ∑ i ∈ range (L*n), F i := by
  filter_upwards [e.separated hu] with n hn
  intro F nonneg
  let I := (range (D*n)).filter (A.holds w n)
  let J := (range (L*n)).filter (B.holds w n)
  let f := fun j : ℕ ↦ 2*j-m
  have inj : Set.InjOn f I := by
    intro i hi j hj eq
    have a := (hn i (mem_filter.mp hi).2).1
    have b := (hn j (mem_filter.mp hj).2).1
    unfold f at eq
    omega
  have dis : Disjoint (I.image f) J := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hi
    exact (hn j (mem_filter.mp hj').2).2 (mem_filter.mp hj).2
  rw [← sum_filter,← sum_filter]
  change (∑ j ∈ I, F (f j)) + (∑ i ∈ J, F i) ≤ _
  rw [← sum_image inj,← sum_union dis]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ nonneg i)
  intro i hi
  rcases mem_union.mp hi with a | b
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    have t := mem_range.mp (mem_filter.mp hj).1
    have b := Nat.mul_le_mul_right n le
    rw [Nat.mul_assoc] at b
    apply mem_range.mpr
    unfold f
    omega
  exact (mem_filter.mp b).1

end Early
end Erdos197.Limits

end

/-! ## Offset -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open Filter Topology

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)

def offset (m : ℕ) : Fiber S.phase := m • (generator,toPhase S.standard)

theorem offset_limit (hu : Diverges U) (m : ℕ) :
    Tendsto (fun n ↦ S.location n m) (U : Filter ℕ) (𝓝 (0,S.offset m)) := by
  have inf : Tendsto (fun n : ℕ ↦ (n : ℝ)) (U : Filter ℕ) atTop :=
    tendsto_atTop.mpr fun x ↦ (hu x).mono fun _ h ↦ h.le
  have t : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) (U : Filter ℕ) (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp inf
  have step : Tendsto S.unitStep (U : Filter ℕ) (𝓝 (0,generator,toPhase S.standard)) :=
    t.prodMk_nhds (tendsto_const_nhds.prodMk_nhds S.phase_limit)
  have cv := step.const_smul m
  have eq : m • ((0,generator,toPhase S.standard) : S.Axis) = (0,S.offset m) :=
    Prod.ext (smul_zero m) rfl
  rw [eq] at cv
  simp only [location,natCast_zsmul]
  exact cv

theorem offset_uniform (hu : Diverges U) (m D : ℕ)
    {F : S.Axis → ℝ} (hf : Continuous F) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n in U, ∀ j : ℕ, j < D*n →
      dist (F (2 • S.location n j - S.location n m))
        (F (2 • S.location n j - (0,S.offset m))) < ε := by
  let A := Set.Icc (0 : ℝ) D ×ˢ (Set.univ : Set (Fiber S.phase))
  have ha : IsCompact A := isCompact_Icc.prod isCompact_univ
  let v : S.Axis := (0,S.offset m)
  let P := fun (u x : S.Axis) ↦ dist (F (2 • x - u)) (F (2 • x - v)) < ε
  have o : IsOpen {z : S.Axis × S.Axis | P z.1 z.2} := by
    unfold P
    simp only [two_smul]
    exact isOpen_lt ((hf.comp ((continuous_snd.add continuous_snd).sub continuous_fst)).dist
      (hf.comp ((continuous_snd.add continuous_snd).sub continuous_const))) continuous_const
  have near : ∀ᶠ u in 𝓝 v, ∀ x ∈ A, P u x :=
    ha.eventually_forall_of_forall_eventually (fun x _ ↦ o.mem_nhds
      (show P v x by simpa [P] using ep))
  filter_upwards [(S.offset_limit hu m).eventually near,hu 0] with n hn pos
  intro j hj
  apply hn
  refine ⟨?_,Set.mem_univ _⟩
  rw [S.location_time,Int.cast_natCast]
  exact ⟨by positivity,(div_le_iff₀ pos).mpr (by exact_mod_cast hj.le)⟩

end Erdos197.Limits.Spectrum

end

/-! ## Double Band -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    [MeasurableNeg G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem double_band (a : G) {C : Set G} (mc : MeasurableSet C)
    (eq : ∀ y, y ∈ C ↔ ∃ z, 2 • z - a = y) :
    μ C • μ.map (fun x ↦ 2 • x - a) = μ.restrict C := by
  have stay (x y : G) : 2 • x + y ∈ C ↔ y ∈ C := by
    rw [eq,eq]
    constructor
    · rintro ⟨z,e⟩
      exact ⟨z-x,by rw [smul_sub,show 2 • z - 2 • x - a = (2 • z-a)-2 • x by abel,e,add_sub_cancel_left]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨x+z,by rw [smul_add]; abel⟩
  ext B mb
  let V := {p : G × G | 2 • p.1 + p.2 ∈ B}
  have mv : MeasurableSet V := by
    simp only [V,two_smul]
    exact ((measurable_fst.add measurable_fst).add measurable_snd) mb
  have mt : Measurable (fun x : G ↦ 2 • x - a) := by
    simp only [two_smul]
    exact (measurable_id.add measurable_id).sub measurable_const
  trans (μ.prod (μ.restrict C)) V
  · rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply mt mb,mul_comm,
      Measure.prod_apply_symm mv,← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem mc] with y hy
    obtain ⟨z,rfl⟩ := (eq y).mp hy
    rw [← (measurePreserving_add_left μ z).measure_preimage (mt mb).nullMeasurableSet]
    congr 1
    ext x
    change 2 • (z+x) - a ∈ B ↔ 2 • x + (2 • z-a) ∈ B
    rw [smul_add,add_comm (2 • z),add_sub_assoc]
  rw [Measure.prod_apply mv,Measure.restrict_apply mb]
  trans ∫⁻ _ : G, μ (B ∩ C) ∂μ
  · apply lintegral_congr
    intro x
    rw [Measure.restrict_apply (measurable_prodMk_left mv),
      ← (measurePreserving_add_left μ (2 • x)).measure_preimage (mb.inter mc).nullMeasurableSet]
    congr 1
    ext y
    change (2 • x + y ∈ B ∧ y ∈ C) ↔ (2 • x + y ∈ B ∧ 2 • x + y ∈ C)
    rw [stay]
  simp

end Erdos197.Limits

end

/-! ## Residue Map -/

noncomputable section
namespace Erdos197.Limits

variable (d : ℕ) [NeZero d]

theorem residue_exists (p : Residues) :
    ∃ r : ZMod d, ZMod.toAddCircle r = evaluate (1/(d : ℚ)) p := by
  have hd := NeZero.pos d
  have e : d • evaluate (1/(d : ℚ)) p = 0 := by
    change d • readChar p (1/(d : ℚ)) = 0
    rw [← map_nsmul,nsmul_eq_mul,mul_one_div,div_self (by positivity)]
    exact p.property.1
  obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff hd).mp e
  refine ⟨m,?_⟩
  rw [ZMod.toAddCircle_natCast]
  simpa only [mul_one] using hm

def residueMap : Residues →+ ZMod d where
  toFun p := (residue_exists d p).choose
  map_zero' := by
    apply ZMod.toAddCircle_injective d
    rw [(residue_exists d 0).choose_spec,map_zero,map_zero]
  map_add' p q := by
    apply ZMod.toAddCircle_injective d
    rw [(residue_exists d (p+q)).choose_spec,map_add,map_add,
      (residue_exists d p).choose_spec,(residue_exists d q).choose_spec]

theorem residue_eval (p : Residues) :
    ZMod.toAddCircle (residueMap d p) = evaluate (1/(d : ℚ)) p :=
  (residue_exists d p).choose_spec

theorem residue_continuous : Continuous (residueMap d) := by
  apply continuous_iff_isClosed.mpr
  intro V _
  have eq : residueMap d ⁻¹' V =
      (evaluate (k := (1 : ℚ)) (1/(d : ℚ))) ⁻¹' (ZMod.toAddCircle '' V) := by
    ext p
    simp only [Set.mem_preimage,← residue_eval,Set.mem_image,
      ZMod.toAddCircle_inj,exists_eq_right]
  rw [eq]
  exact ((Set.toFinite V).image _).isClosed.preimage (evaluate_continuous _)

theorem residue_generator : residueMap d generator = 1 := by
  apply ZMod.toAddCircle_injective d
  rw [residue_eval,show (1 : ZMod d) = (↑(1 : ℕ) : ZMod d) by simp,ZMod.toAddCircle_natCast]
  change (((1/(d : ℚ) : ℚ) : ℝ) : UnitAddCircle) = _
  push_cast
  rfl

theorem residue_surjective : Function.Surjective (residueMap d) := by
  intro r
  refine ⟨r.val • generator,?_⟩
  rw [map_nsmul,residue_generator,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)

theorem residue_location (n : ℕ) (j : ℤ) : residueMap d (S.location n j).2.1 = j := by
  change residueMap d (j • generator) = _
  rw [map_zsmul,residue_generator,zsmul_eq_mul,mul_one]

end Spectrum
end Erdos197.Limits

end

/-! ## Halving -/

noncomputable section
namespace Erdos197.Limits

variable {H : Type} [AddCommGroup H] [Module ℚ H] {a : H}

theorem twice_read (p : ↥(characters a)) (x : H) :
    evaluate ((1/2 : ℚ) • x) (2 • p) = evaluate x p := by
  rw [map_nsmul]
  change 2 • readChar p ((1/2 : ℚ) • x) = readChar p x
  rw [← map_nsmul,two_smul,← add_smul,show (1/2 : ℚ) + 1/2 = 1 by norm_num,one_smul]

theorem twice_injective : Function.Injective (fun p : ↥(characters a) ↦ 2 • p) := by
  intro p q h
  change 2 • p = 2 • q at h
  apply characters_ext
  intro x
  rw [← twice_read p x,← twice_read q x,h]

theorem twice_range (p : ↥(characters a)) (zero : readChar p ((1/2 : ℚ) • a) = 0) :
    ∃ q, 2 • q = p := by
  let q : ↥(characters a) := ⟨fun x ↦ readChar p ((1/2 : ℚ) • x),zero,
    fun x y ↦ by simp only [smul_add,map_add]⟩
  refine ⟨q,characters_ext fun x ↦ ?_⟩
  rw [map_nsmul]
  change 2 • readChar p ((1/2 : ℚ) • x) = readChar p x
  rw [← map_nsmul,two_smul,← add_smul,show (1/2 : ℚ) + 1/2 = 1 by norm_num,one_smul]

theorem phase_twice : Function.Surjective (fun k : Phases H ↦ 2 • k) := by
  intro k
  exact twice_range k (by simp)

theorem even_twice (p : Residues) (even : residueMap 2 p = 0) : ∃ q, 2 • q = p := by
  apply twice_range
  rw [smul_eq_mul,mul_one]
  change evaluate (1/2 : ℚ) p = 0
  have e := residue_eval 2 p
  rw [even,map_zero] at e
  simpa using e.symm

theorem fiber_injective : Function.Injective (fun x : Fiber H ↦ 2 • x) := by
  intro x y h
  exact Prod.ext (twice_injective (congrArg Prod.fst h)) (twice_injective (congrArg Prod.snd h))

theorem fiber_twice (x : Fiber H) (even : residueMap 2 x.1 = 0) : ∃ y, 2 • y = x := by
  obtain ⟨p,hp⟩ := even_twice x.1 even
  obtain ⟨k,hk⟩ := phase_twice x.2
  exact ⟨(p,k),Prod.ext hp hk⟩

end Erdos197.Limits

end

/-! ## Cylinder -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Finset

variable {d : ℕ} [NeZero d]

def cell (r : ZMod d) (p : Residues) : ℝ := if residueMap d p = r then 1 else 0

theorem cell_continuous (r : ZMod d) : Continuous (cell r) :=
  (continuous_of_discreteTopology (f := fun a : ZMod d ↦ if a = r then (1 : ℝ) else 0)).comp
    (residue_continuous d)

theorem cell_bounds (r : ZMod d) (p) : 0 ≤ cell r p ∧ cell r p ≤ 1 := by
  unfold cell
  split <;> simp

theorem cell_sum (d : ℕ) [NeZero d] (p) : ∑ r : ZMod d, cell r p = 1 := by
  simp [cell]

variable [MeasurableSpace Residues] [BorelSpace Residues] (μ : Measure Residues)
    [IsProbabilityMeasure μ]

theorem cell_int (r : ZMod d) : Integrable (cell r) μ :=
  (cell_continuous r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cell_mean [μ.IsAddLeftInvariant] (r : ZMod d) :
    (∫ p, cell r p ∂μ) = 1/(d : ℝ) := by
  have eq (a : ZMod d) : (∫ p, cell a p ∂μ) = ∫ p, cell r p ∂μ := by
    obtain ⟨x,hx⟩ := residue_surjective d (a-r)
    rw [← integral_add_left_eq_self (cell a) x]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    have e : residueMap d (x+p) = a ↔ residueMap d p = r := by
      rw [map_add,hx,sub_add_eq_add_sub,sub_eq_iff_eq_add,add_right_inj]
    simp only [cell,e]
  have one := congrArg (fun f : Residues → ℝ ↦ ∫ p, f p ∂μ) (funext (cell_sum d))
  change (∫ p, ∑ r : ZMod d, cell r p ∂μ) = ∫ _ : Residues, (1 : ℝ) ∂μ at one
  rw [integral_finsetSum _ (fun i _ ↦ cell_int μ i)] at one
  simp only [eq,sum_const,card_univ,ZMod.card,nsmul_eq_mul,integral_const,probReal_univ,
    one_smul] at one
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne d))).mpr (by rwa [mul_comm])

end Erdos197.Limits

end

/-! ## Parity Band -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter
open scoped ENNReal

variable {H : Type} [AddCommGroup H] [Module ℚ H]

def parityBand (a : Fiber H) : Set (Fiber H) := {y | residueMap 2 (y.1+a.1) = 0}

theorem parity_range (a y : Fiber H) : y ∈ parityBand a ↔ ∃ z, 2 • z - a = y := by
  constructor
  · intro hy
    obtain ⟨z,hz⟩ := fiber_twice (y+a) hy
    exact ⟨z,by rw [hz,add_sub_cancel_right]⟩
  · rintro ⟨z,rfl⟩
    change residueMap 2 ((2 • z.1 - a.1) + a.1) = 0
    rw [sub_add_cancel,map_nsmul,nsmul_eq_mul]
    rw [show (↑(2 : ℕ) : ZMod 2) = 0 by decide,zero_mul]

omit [Module ℚ H] in
theorem parity_clopen (a : Fiber H) : IsClopen (parityBand a) :=
  (isClopen_discrete ({0} : Set (ZMod 2))).preimage
    ((residue_continuous 2).comp (continuous_fst.add continuous_const))

variable [MeasurableSpace (Fiber H)] [BorelSpace (Fiber H)]
    (μ : Measure (Fiber H)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

omit [Module ℚ H] in
theorem parity_mass [Countable H] (a : Fiber H) : μ (parityBand a) = 2⁻¹ := by
  let x : Fiber H := (generator,0)
  have flip : (x + ·) ⁻¹' parityBand a = (parityBand a)ᶜ := by
    ext y
    change residueMap 2 (generator + y.1 + a.1) = 0 ↔ ¬residueMap 2 (y.1+a.1) = 0
    rw [add_assoc,map_add,residue_generator]
    exact (show ∀ b : ZMod 2, 1+b = 0 ↔ ¬b = 0 by decide) _
  have m := (parity_clopen a).isClosed.measurableSet
  have eq := (measurePreserving_add_left μ x).measure_preimage m.nullMeasurableSet
  rw [flip] at eq
  have h := measure_add_measure_compl (μ := μ) m
  rw [eq,measure_univ,← two_mul] at h
  have p : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have f : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [← one_div]
  exact (ENNReal.eq_div_iff p f).mpr h

theorem fiber_double [Countable H] (a : Fiber H) :
    (2⁻¹ : ℝ≥0∞) • μ.map (fun z ↦ 2 • z - a) = μ.restrict (parityBand a) := by
  rw [← parity_mass μ a]
  exact double_band μ a (parity_clopen a).isClosed.measurableSet (parity_range a)

end Erdos197.Limits

end

/-! ## Stretch -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter
open scoped ENNReal

def advance {K : Type} [AddCommGroup K] (a : K) (x : ℝ × K) : ℝ × K :=
  (2 * x.1,2 • x.2-a)

theorem advance_continuous {K : Type} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (a : K) : Continuous (advance a) := by
  unfold advance
  simp only [two_smul]
  exact (continuous_const.mul continuous_fst).prodMk
    ((continuous_snd.add continuous_snd).sub continuous_const)

theorem twice_time :
    (volume.restrict (Set.Ioi (0 : ℝ))).map (fun t ↦ 2*t) =
      (2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Ioi (0 : ℝ)) := by
  have h := Real.map_volume_mul_left (a := 2) (by norm_num)
  have e := congrArg (fun μ : Measure ℝ ↦ μ.restrict (Set.Ioi (0 : ℝ))) h
  rw [Measure.restrict_map (measurable_const_mul _) measurableSet_Ioi,
    Measure.restrict_smul,abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat] at e
  have eq : (fun t : ℝ ↦ 2*t) ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by
    ext t
    simp
  rwa [eq] at e

variable {H : Type} [AddCommGroup H] [Module ℚ H]

theorem advance_injective (a : Fiber H) : Function.Injective (advance a) := by
  intro x y h
  have h1 : 2 * x.1 = 2 * y.1 := congrArg Prod.fst h
  have h2 : 2 • x.2 - a = 2 • y.2 - a := congrArg Prod.snd h
  exact Prod.ext (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h1)
    (fiber_injective (sub_left_inj.mp h2))

variable [Countable H] [MeasurableSpace (Fiber H)] [BorelSpace (Fiber H)]
    (μ : Measure (Fiber H)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem advance_map (a : Fiber H) :
    ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ).map (advance a) =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (μ.restrict (parityBand a)) := by
  have m : Measurable (fun z : Fiber H ↦ 2 • z-a) := by
    simp only [two_smul]
    exact (measurable_id.add measurable_id).sub measurable_const
  change ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ).map
    (Prod.map (fun t ↦ 2*t) (fun z ↦ 2 • z-a)) = _
  rw [← Measure.map_prod_map _ _ (measurable_const_mul _) m,twice_time,
    Measure.prod_smul_left,← Measure.prod_smul_right,fiber_double]

end Erdos197.Limits

end

/-! ## Advance Sum -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology Finset
open scoped Classical

theorem mean_dist_real (D n : ℕ) (pos : 0 < (n : ℝ)) (f g : ℕ → ℝ)
    {δ : ℝ} (b : ∀ j < D*n, dist (f j) (g j) ≤ δ) :
    dist ((∑ i ∈ range (D*n), f i) / (n : ℝ))
      ((∑ i ∈ range (D*n), g i) / (n : ℝ)) ≤ D * δ := by
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have h : ∀ i ∈ range (D*n), |f i-g i| ≤ δ := by
    intro i hi
    rw [← Real.dist_eq]
    exact b i (mem_range.mp hi)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    {w : Avoiding} {m : ℕ} {A B : Test} (hu : Diverges U)
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem advance_sum (e : Early w m A B) {D : ℕ} (cap : (A.stop : ℝ) ≤ D)
    {F : S.Axis → ℝ} (hf : Continuous F) (bd : ∀ x, ‖F x‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ range (D*n),
      if A.holds w n j then F (S.location n (↑(2*j-m : ℕ))) else 0) / (n : ℝ))
      (U : Filter ℕ) (𝓝 (∫ x, A.prob (S.labels w hu) x * F (advance (S.offset m) x)
        ∂(volume.prod μ))) := by
  have main := S.test_real w A hu μ e.start.le cap (fun x ↦ F (advance (S.offset m) x))
    (hf.comp (advance_continuous _)) (fun _ ↦ bd _)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε/(2*((D : ℝ)+1))
  have dp : 0 < δ := by unfold δ; positivity
  have eq : 2*((D : ℝ)+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [S.offset_uniform hu m D hf dp,e.separated hu,hu 0,
    Metric.tendsto_nhds.mp main (ε/2) (half_pos ep)] with n h sep pos b
  apply lt_of_le_of_lt (dist_triangle _ _ _)
  apply lt_of_lt_of_le (add_lt_add_of_le_of_lt _ b) (by linarith : (D : ℝ)*δ + ε/2 ≤ ε)
  apply mean_dist_real D n pos
  intro j hj
  split
  · rename_i hold
    have mj := (sep j hold).1
    have l : (↑(2*j-m : ℕ) : ℤ) = 2*(j : ℤ)-m := by omega
    have v : advance (S.offset m) (S.location n j) = 2 • S.location n j - (0,S.offset m) := by
      apply Prod.ext
      · change 2 * (S.location n j).1 = 2 • (S.location n j).1 - 0
        rw [two_smul,two_mul,sub_zero]
      · rfl
    rw [l,S.location_reflect,v]
    exact (h j hj).le
  · simpa using dp.le

end Spectrum
end Erdos197.Limits

end

/-! ## Early Limit -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology CompactlySupported Finset
open scoped Classical

abbrev positiveLaw {K : Type} [MeasurableSpace K] (μ : Measure K) : Measure (ℝ × K) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).prod μ

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    {w : Avoiding} {m : ℕ} {A B : Test} (hu : Diverges U)
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

omit [μ.IsAddLeftInvariant] in
theorem positive_integral (w : Avoiding) {T : Test} (pos : 0 < (T.start : ℝ)) (G : S.Axis → ℝ) :
    (∫ x, T.prob (S.labels w hu) x * G x ∂positiveLaw μ) =
      ∫ x, T.prob (S.labels w hu) x * G x ∂(volume.prod μ) := by
  rw [positiveLaw,Measure.restrict_prod_eq_prod_univ]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have ht : x.1 ∉ Set.Ioo (T.start : ℝ) T.stop :=
    fun h ↦ hx ⟨pos.trans h.1,Set.mem_univ _⟩
  rw [T.prob_off _ ht,zero_mul]

theorem early_limit (e : Early w m A B) (F : C_c(S.Axis, ℝ)) (bd : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    (∫ x, A.prob (S.labels w hu) x * F (advance (S.offset m) x) ∂positiveLaw μ) +
      (∫ y, B.prob (S.labels w hu) y * F y ∂positiveLaw μ) ≤ ∫ y, F y ∂positiveLaw μ := by
  obtain ⟨D,hD⟩ := exists_nat_gt (A.stop : ℝ)
  obtain ⟨M,hM⟩ := exists_nat_gt (B.stop : ℝ)
  let L := max (2*D) M
  have hL : (B.stop : ℝ) ≤ L := hM.le.trans (by exact_mod_cast le_max_right (2*D) M)
  have b (x) : ‖F x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (bd x).1]
    exact (bd x).2
  have a := S.advance_sum hu μ e hD.le F.continuous b
  have t := S.test_real w B hu μ e.target.le hL F F.continuous b
  rw [S.positive_integral hu μ w e.start,S.positive_integral hu μ w e.target]
  apply le_of_tendsto_of_tendsto (a.add t) (S.base_limit μ hu F)
  filter_upwards [e.count hu (show 2*D ≤ L from le_max_left _ _),hu L] with n hn big
  have le : L ≤ n := by exact_mod_cast big.le
  have fin := hn (fun i ↦ F (S.location n i)) (fun i ↦ (bd _).1)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply fin.trans
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mul_le_mul_right n le))
    (fun i _ _ ↦ (bd _).1)

end Spectrum
end Erdos197.Limits

end

/-! ## Solid -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] [AddCommGroup K]
    {κ : Kernel (ℝ × K) Label} [IsMarkovKernel κ] {ν : Measure (ℝ × K)}
    {W : Set (ℝ × K)}

namespace Sections
variable (h : Sections κ ν W)
include h

theorem rating_bounds {x : ℝ × K} (hx : x ∈ W) {c : Bool} (p : 0 < share κ c x) :
    rating κ c x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨l,⟨_,e⟩,cl⟩ := exists_of_share (h.labels x hx) p
  rw [← cl,← e]
  exact l.2.property

theorem rating_avoids [SFinite ν] {t : ℝ}
    (zero : (ν ⊗ₘ κ) {p | value p = t} = 0) (c : Bool) :
    ∀ᵐ x ∂ν, 0 < share κ c x → rating κ c x ≠ t := by
  have a : ∀ᵐ p ∂(ν ⊗ₘ κ), value p ≠ t := ae_iff.mpr (by simpa using zero)
  filter_upwards [h.full,Measure.ae_ae_of_ae_compProd a] with x hx ax
  intro pos
  obtain ⟨l,⟨⟨_,e⟩,ne⟩,cl⟩ := exists_of_share ((h.labels x hx).and ax) pos
  rw [← cl,← e]
  exact ne

omit [IsMarkovKernel κ] in
theorem test_prob {x : ℝ × K} (hx : x ∈ W) (T : Test)
    (time : x.1 ∈ Set.Ioo (T.start : ℝ) T.stop)
    (r : rating κ T.color x ∈ Set.Ioo (T.lo : ℝ) T.hi) :
    T.prob κ x = share κ T.color x := by
  apply measureReal_congr
  filter_upwards [h.labels x hx] with l hl
  apply propext
  constructor
  · intro a
    exact a.2.2.1
  · intro cl
    have e : l.1 = T.color := cl
    have v : l.2.val ∈ Set.Ioo (T.lo : ℝ) T.hi := by rw [hl.2,e]; exact r
    exact ⟨time.1,time.2,e,v.1,v.2⟩

end Sections
end Erdos197.Limits

end

/-! ## Shift Law -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Fiber H)] [BorelSpace (Fiber H)]
    (μ : Measure (Fiber H)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem advance_law (a : Fiber H) : (positiveLaw μ).map (advance a) =
    (positiveLaw μ).restrict (Set.univ ×ˢ parityBand a) := by
  rw [advance_map,positiveLaw,← Measure.prod_restrict,Measure.restrict_univ]

theorem advance_ae (a : Fiber H) {P : ℝ × Fiber H → Prop} (h : ∀ᵐ y ∂positiveLaw μ, P y) :
    ∀ᵐ x ∂positiveLaw μ, P (advance a x) := by
  apply ae_of_ae_map (advance_continuous a).measurable.aemeasurable
  rw [advance_law]
  exact ae_restrict_of_ae h

variable {K : Type} [AddCommGroup K] [MeasurableSpace K] {κ : Kernel (ℝ × K) Label}
    {ν : Measure (ℝ × K)} {W : Set (ℝ × K)} [IsMarkovKernel κ]
    {w : Avoiding} {m : ℕ}

theorem Sections.early (h : Sections κ ν W) {x y : ℝ × K}
    (hx : x ∈ W) (hy : y ∈ W)
    (bound : ∀ A B, Early w m A B → A.prob κ x + B.prob κ y ≤ 1)
    (lt : rating κ (w.color m) x < rating κ (w.color m) y) :
    share κ (w.color m) x + share κ (w.color m) y ≤ 1 := by
  let c := w.color m
  obtain ⟨px,bx⟩ := share_bounds κ c x
  obtain ⟨py,by'⟩ := share_bounds κ c y
  change share κ c x + share κ c y ≤ 1
  rcases px.eq_or_lt with ex | xp
  · rwa [← ex,zero_add]
  rcases py.eq_or_lt with ey | yp
  · rwa [← ey,add_zero]
  have u := h.rating_bounds hx xp
  have v := h.rating_bounds hy yp
  obtain ⟨q,l,r⟩ := exists_rat_btwn lt
  obtain ⟨a,pa,ax⟩ := exists_rat_btwn (h.pos x hx)
  obtain ⟨b,xb⟩ := exists_rat_gt x.1
  obtain ⟨s,ps,sy⟩ := exists_rat_btwn (h.pos y hy)
  obtain ⟨t,yt⟩ := exists_rat_gt y.1
  let A : Test := ⟨a,b,c,-1,q⟩
  let B : Test := ⟨s,t,c,q,2⟩
  have e := bound A B ⟨pa,ps,rfl,rfl,le_rfl⟩
  have ra : rating κ A.color x ∈ Set.Ioo (A.lo : ℝ) A.hi := by
    refine ⟨?_,l⟩
    change ((-1 : ℚ) : ℝ) < rating κ c x
    push_cast
    linarith [u.1]
  have rb : rating κ B.color y ∈ Set.Ioo (B.lo : ℝ) B.hi := by
    refine ⟨r,?_⟩
    change rating κ c y < ((2 : ℚ) : ℝ)
    push_cast
    linarith [v.2]
  rw [h.test_prob hx A ⟨ax,xb⟩ ra,h.test_prob hy B ⟨sy,yt⟩ rb] at e
  exact e

end Erdos197.Limits

end

/-! ## Vertical -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

def Vertical {K : Type} [AddCommGroup K] [MeasurableSpace K] (κ : Kernel (ℝ × K) Label)
    (c : Bool) (a : K) (x : ℝ × K) : Prop :=
  rating κ c x < rating κ c (advance a x) → share κ c x + share κ c (advance a x) ≤ 1

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (hu : Diverges U) (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

theorem early_prob {A B : Test} {m : ℕ} (e : Early w m A B) :
    ∀ᵐ x ∂positiveLaw μ, A.prob (S.labels w hu) x +
      B.prob (S.labels w hu) (advance (S.offset m) x) ≤ 1 := by
  let _ : Countable S.phase := S.small
  let _ : TopologicalSpace.PseudoMetrizableSpace S.Axis :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let ν := positiveLaw μ
  let _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let κ := S.labels w hu
  have mc : MeasurableSet (Set.univ ×ˢ parityBand (S.offset m) : Set S.Axis) :=
    MeasurableSet.univ.prod (parity_clopen _).isClosed.measurableSet
  have inc (x : S.Axis) : advance (S.offset m) x ∈ Set.univ ×ˢ parityBand (S.offset m) :=
    ⟨Set.mem_univ _,(parity_range _ _).mpr ⟨x.2,rfl⟩⟩
  exact weak_disjoint (ν := ν) (advance_continuous _) (advance_injective _) mc inc
    (advance_law μ _) (A.prob_measurable κ) (B.prob_measurable κ)
    (A.prob_integrable κ ν) (B.prob_integrable κ ν)
    (fun x ↦ (A.prob_bounds κ x).1) (fun y ↦ (B.prob_bounds κ y).1)
    (S.early_limit hu μ e)

theorem vertical (m : ℕ) :
    ∀ᵐ x ∂positiveLaw μ, Vertical (S.labels w hu) (w.color m) (S.offset m) x := by
  let _ : Countable S.phase := S.small
  obtain ⟨W,h⟩ := S.sections hu μ
  let κ := S.labels w hu
  have all : ∀ᵐ x ∂positiveLaw μ, ∀ A B, Early w m A B →
      A.prob κ x + B.prob κ (advance (S.offset m) x) ≤ 1 := by
    simp only [ae_all_iff]
    intro A B e
    exact S.early_prob hu μ e
  filter_upwards [h.full,advance_ae μ (S.offset m) h.full,all] with x hx hy he
  exact h.early hx hy he

end Spectrum
end Erdos197.Limits

end

/-! ## Bad Windows -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {K : Type} [MeasurableSpace K]
    (κ : Kernel (ℝ × K) Label) (c : Bool) (s t : ℚ) (n : ℕ)

def badSource := {x : ℝ × K | x.1 ∈ Set.Ioo (0 : ℝ) n ∧
    rating κ c x < s ∧ (t : ℝ) < share κ c x}

def badTarget := {y : ℝ × K | y.1 ∈ Set.Ioo (0 : ℝ) n ∧
    (s : ℝ) < rating κ c y ∧ 1 - (t : ℝ) < share κ c y}

theorem source_meas : MeasurableSet (badSource κ c s t n) :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurableSet_lt (measurable_rating κ c) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_share κ c)))

theorem target_meas : MeasurableSet (badTarget κ c s t n) :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurableSet_lt measurable_const (measurable_rating κ c)).inter
      (measurableSet_lt measurable_const (measurable_share κ c)))

variable (μ : Measure K) [IsProbabilityMeasure μ]

theorem time_finite {A : Set (ℝ × K)} (h : ∀ x ∈ A, x.1 ∈ Set.Ioo (0 : ℝ) n) :
    (volume.prod μ) A ≠ ∞ := by
  have inc : A ⊆ Set.Ioo (0 : ℝ) n ×ˢ (Set.univ : Set K) :=
    fun x hx ↦ ⟨h x hx,Set.mem_univ _⟩
  refine ((measure_mono inc).trans_lt ?_).ne
  rw [Measure.prod_prod,Real.volume_Ioo,measure_univ,mul_one]
  exact ENNReal.ofReal_lt_top

variable [AddCommGroup K]

theorem bad_zero {a : K} (v : ∀ᵐ x ∂positiveLaw μ, Vertical κ c a x) :
    (volume.prod μ) {x | x ∈ badSource κ c s t n ∧ x+x-(0,a) ∈ badTarget κ c s t n} = 0 := by
  rw [positiveLaw,Measure.restrict_prod_eq_prod_univ] at v
  have all := (ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).mp v
  apply measure_mono_null _ (ae_iff.mp all)
  rintro x ⟨⟨hx,l,r⟩,hy⟩ f
  have eq : x+x-(0,a) = advance a x := by
    apply Prod.ext
    · change x.1+x.1-0 = 2*x.1
      ring
    · change x.2+x.2-a = 2 • x.2-a
      rw [two_smul]
  rw [eq] at hy
  have b := f ⟨hx.1,Set.mem_univ _⟩ (l.trans hy.2.1)
  linarith [hy.2.2]

theorem vertical_of_windows {a : K} {x : ℝ × K} (pos : 0 < x.1)
    (h : ∀ (s t : ℚ) (n : ℕ), x ∈ badSource κ c s t n →
      advance a x ∉ badTarget κ c s t n) : Vertical κ c a x := by
  intro lt
  by_contra! high
  obtain ⟨s,l,r⟩ := exists_rat_btwn lt
  obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn (show 1-share κ c (advance a x) < share κ c x by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*x.1)
  exact h s t n ⟨⟨pos,by linarith⟩,l,h₂⟩ ⟨⟨by change 0 < 2*x.1; positivity,hn⟩,r,by linarith⟩

end Erdos197.Limits

end

/-! ## Double Map -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory
open scoped ENNReal

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Fiber H)] [BorelSpace (Fiber H)]
    (μ : Measure (Fiber H)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem advance_all (a : Fiber H) :
    ((volume : Measure ℝ).prod μ).map (advance a) =
      (volume : Measure ℝ).prod (μ.restrict (parityBand a)) := by
  have m : Measurable (fun z : Fiber H ↦ 2 • z-a) := by
    simp only [two_smul]
    exact (measurable_id.add measurable_id).sub measurable_const
  change ((volume : Measure ℝ).prod μ).map
    (Prod.map (fun t ↦ 2*t) (fun z ↦ 2 • z-a)) = _
  rw [← Measure.map_prod_map _ _ (measurable_const_mul _) m,
    Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0),
    abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat,Measure.prod_smul_left,← Measure.prod_smul_right,fiber_double]

theorem double_map (a : ℝ × Fiber H) :
    ((volume : Measure ℝ).prod μ).map (fun x ↦ x+x-a) ≤ volume.prod μ := by
  let b : ℝ × Fiber H := (-a.1,0)
  have e : (fun x ↦ x+x-a) = (b + ·) ∘ advance a.2 := by
    funext x
    apply Prod.ext
    · change x.1 + x.1 - a.1 = -a.1 + 2 * x.1
      ring
    · change x.2 + x.2 - a.2 = 0 + (2 • x.2 - a.2)
      rw [two_smul,zero_add]
  rw [e,← Measure.map_map (measurable_const_add b) (advance_continuous _).measurable,
    advance_all]
  have h : (volume : Measure ℝ).prod (μ.restrict (parityBand a.2)) ≤ volume.prod μ :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  exact (Measure.map_mono h (measurable_const_add b)).trans_eq (map_add_left_eq_self _ _)

end Erdos197.Limits

end

/-! ## Every Shift -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))

def allowed (c : Bool) : Set (Fiber S.phase) :=
  closure (S.offset '' {m | w.color m = c})

variable [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (hu : Diverges U) (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

theorem offset_windows (c : Bool) (s t : ℚ) (n : ℕ) :
    ∃ D : S.Axis → Prop, (∀ᵐ x ∂positiveLaw μ, D x) ∧
      ∀ x, D x → ∀ a ∈ S.allowed c, D (advance a x) →
      x ∈ badSource (S.labels w hu) c s t n → advance a x ∉ badTarget (S.labels w hu) c s t n := by
  let _ : Countable S.phase := S.small
  let _ : TopologicalSpace.PseudoMetrizableSpace S.Axis :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let ν := (volume : Measure ℝ).prod μ
  let _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  let κ := S.labels w hu
  let A := badSource κ c s t n
  let C := badTarget κ c s t n
  let R := S.offset '' {m | w.color m = c}
  let embed : Fiber S.phase → S.Axis := Prod.mk 0
  have avoid : ∀ b ∈ embed '' R, ν {x | x ∈ A ∧ x+x-b ∈ C} = 0 := by
    rintro _ ⟨_,⟨m,cm,rfl⟩,rfl⟩
    have v := S.vertical hu μ m
    rw [show w.color m = c from cm] at v
    exact bad_zero κ c s t n μ v
  obtain ⟨D,full,good⟩ := strong_offsets (ν := ν) (source_meas κ c s t n)
    (time_finite n μ (fun _ h ↦ h.1)) (target_meas κ c s t n)
    (time_finite n μ (fun _ h ↦ h.1)) (double_map μ) avoid
  refine ⟨D,full.filter_mono (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)),?_⟩
  intro x hx a ha hy
  have cont : Continuous embed := continuous_const.prodMk continuous_id
  have near := image_closure_subset_closure_image cont
    (Set.mem_image_of_mem embed (show a ∈ closure R from ha))
  apply good x (advance a x) hx hy _ near
  apply Prod.ext
  · change x.1 + x.1 - 0 = 2*x.1
    ring
  · change x.2 + x.2 - a = 2 • x.2 - a
    rw [two_smul]

theorem simultaneous :
    ∃ W, Sections (S.labels w hu) (positiveLaw μ) W ∧
      ∀ x ∈ W, ∀ c, ∀ a ∈ S.allowed c, advance a x ∈ W → Vertical (S.labels w hu) c a x := by
  obtain ⟨W,h⟩ := S.sections hu μ
  choose D full good using S.offset_windows hu μ
  have all : ∀ᵐ x ∂positiveLaw μ, ∀ c s t n, D c s t n x := by
    simp only [ae_all_iff]
    exact full
  obtain ⟨N,sub,mn,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp all)
  have dx (x) (hx : x ∈ Nᶜ) : ∀ c s t n, D c s t n x :=
    Classical.byContradiction fun bad ↦ hx (sub bad)
  refine ⟨W ∩ Nᶜ,⟨h.meas.inter mn.compl,?_,fun x hx ↦ h.pos x hx.1,
    fun x hx ↦ h.labels x hx.1,fun x hx z hz y hy ↦ h.strong x hx.1 z hz.1 y hy.1⟩,?_⟩
  · exact h.full.and (ae_iff.mpr (by simpa using zero))
  intro x hx c a ha hy
  apply vertical_of_windows _ _ (h.pos x hx.1)
  intro s t n
  exact good c s t n x (dx x hx.2 c s t n) a ha (dx _ hy.2 c s t n)

end Erdos197.Limits.Spectrum

end

/-! ## Residue Refine -/

noncomputable section
namespace Erdos197.Limits

variable {d e : ℕ} [NeZero d] [NeZero e] {p q : Residues}

theorem eval_of_mod {a : ℚ} {m : ℤ} (ha : a = m • (1/(d : ℚ)))
    (h : residueMap d p = residueMap d q) : evaluate a p = evaluate a q := by
  rw [ha]
  have t : readChar p (1/(d : ℚ)) = readChar q (1/(d : ℚ)) :=
    (residue_eval d p).symm.trans ((congrArg ZMod.toAddCircle h).trans (residue_eval d q))
  change readChar p _ = readChar q _
  rw [map_zsmul,map_zsmul,t]

theorem residue_refine (he : e ∣ d) (h : residueMap d p = residueMap d q) :
    residueMap e p = residueMap e q := by
  apply ZMod.toAddCircle_injective e
  rw [residue_eval,residue_eval]
  obtain ⟨m,hm⟩ := he
  refine eval_of_mod (m := m) ?_ h
  have pos := NeZero.pos d
  have pm : 0 < m := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at hm; omega)
  rw [hm,zsmul_eq_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp

scoped instance factorial_neZero (n : ℕ) : NeZero (Nat.factorial n) :=
  ⟨(Nat.factorial_pos n).ne'⟩

theorem residue_separates (h : ∀ n : ℕ,
    residueMap (Nat.factorial n) p = residueMap (Nat.factorial n) q) : p = q := by
  apply characters_ext
  intro a
  let _ : NeZero a.den := ⟨a.den_ne_zero⟩
  have eq := residue_refine (Nat.dvd_factorial a.pos (le_refl _)) (h a.den)
  refine eval_of_mod (m := a.num) ?_ eq
  rw [zsmul_eq_mul,mul_one_div,Rat.num_div_den]

end Erdos197.Limits

end

/-! ## Saturation -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology

def saturation (A : Set Residues) (n : ℕ) : Set Residues :=
  residueMap n.factorial ⁻¹' (residueMap n.factorial '' A)

theorem saturation_closed (A : Set Residues) (n : ℕ) : IsClosed (saturation A n) :=
  (isClosed_discrete _).preimage (residue_continuous _)

theorem saturation_anti (A : Set Residues) : Antitone (saturation A) := by
  rintro i j le p ⟨q,hq,e⟩
  exact ⟨q,hq,residue_refine (Nat.factorial_dvd_factorial le) e⟩

theorem saturation_eq {A : Set Residues} (ha : IsCompact A) :
    ⋂ n, saturation A n = A := by
  ext p
  rw [Set.mem_iInter]
  refine ⟨fun hp ↦ ?_,fun h n ↦ ⟨p,h,rfl⟩⟩
  let V (n : ℕ) := A ∩ {q | residueMap n.factorial q = residueMap n.factorial p}
  have cl (n) : IsClosed (V n) :=
    ha.isClosed.inter (isClosed_eq (residue_continuous _) continuous_const)
  have ant : Antitone V := by
    rintro i j le q ⟨hq,t⟩
    exact ⟨hq,residue_refine (Nat.factorial_dvd_factorial le) t⟩
  have ex (n) : (V n).Nonempty := by
    obtain ⟨q,hq,e⟩ := hp n
    exact ⟨q,hq,e⟩
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    V ant.directed_ge ex (fun n ↦ (cl n).isCompact) cl
  have all := Set.mem_iInter.mp hq
  have eq : q = p := residue_separates fun n ↦ (all n).2
  exact eq ▸ (all 0).1

variable [MeasurableSpace Residues] [BorelSpace Residues] {μ : Measure Residues}

theorem saturation_limit {A : Set Residues} (ha : IsCompact A)
    {F : Residues → ℝ} (hf : Integrable F μ) :
    Tendsto (fun n ↦ ∫ p in saturation A n, F p ∂μ) atTop (𝓝 (∫ p in A, F p ∂μ)) := by
  have t := tendsto_setIntegral_of_antitone (fun n ↦ (saturation_closed A n).measurableSet)
    (saturation_anti A) ⟨0,hf.integrableOn⟩
  rwa [saturation_eq ha] at t

end Erdos197.Limits

end

/-! ## Allowed -/

noncomputable section
namespace Erdos197.Limits.Spectrum

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))

theorem allowed_residue (c : Bool) (p : Residues) :
    ∃ d : Phases S.phase, (p,d) ∈ S.allowed c := by
  let A := Prod.fst '' S.allowed c
  have ca : IsCompact A := isClosed_closure.isCompact.image continuous_fst
  have hp : p ∈ A := by
    rw [← saturation_eq ca]
    apply Set.mem_iInter.mpr
    intro n
    let r := residueMap n.factorial p
    obtain ⟨j,_,hit⟩ := w.recurrent c r.val n.factorial (Nat.factorial_pos _) 0
    let m := r.val + n.factorial*j
    have hm : S.offset m ∈ S.allowed c := subset_closure ⟨m,hit,rfl⟩
    refine ⟨(S.offset m).1,⟨S.offset m,hm,rfl⟩,?_⟩
    change residueMap n.factorial (m • generator) = r
    rw [map_nsmul,residue_generator,nsmul_eq_mul,mul_one]
    simp [m]
  obtain ⟨⟨q,k⟩,hk,rfl⟩ := hp
  exact ⟨k,hk⟩

theorem choose_offset (c : Bool) (p q : Residues) :
    ∃ d : Phases S.phase, (2 • p - q,d) ∈ S.allowed c :=
  S.allowed_residue c _

end Erdos197.Limits.Spectrum

end

/-! ## Phase Change -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    (π : Measure (Phases H)) [IsProbabilityMeasure π] [π.IsAddLeftInvariant]

theorem twice_phase_map (d : Phases H) :
    π.map (fun k ↦ 2 • k-d) = π := by
  have e := double_band π d MeasurableSet.univ (by
    intro y
    refine iff_of_true (Set.mem_univ _) ?_
    obtain ⟨k,hk⟩ := phase_twice (y+d)
    change 2 • k = y+d at hk
    exact ⟨k,by rw [hk,add_sub_cancel_right]⟩)
  rwa [measure_univ,one_smul,Measure.restrict_univ] at e

theorem phase_product_map (d : Phases H) :
    (positiveLaw π).map (advance d) = (2⁻¹ : ENNReal) • positiveLaw π := by
  have m : Measurable (fun z : Phases H ↦ 2 • z-d) := by
    simp only [two_smul]
    exact (measurable_id.add measurable_id).sub measurable_const
  change ((volume.restrict (Set.Ioi (0 : ℝ))).prod π).map
    (Prod.map (fun t ↦ 2*t) (fun z ↦ 2 • z-d)) = _
  rw [← Measure.map_prod_map _ _ (measurable_const_mul _) m,twice_time,twice_phase_map,
    Measure.prod_smul_left]

theorem phase_ae (d : Phases H) {P : ℝ × Phases H → Prop} (h : ∀ᵐ z ∂positiveLaw π, P z) :
    ∀ᵐ z ∂positiveLaw π, P (advance d z) := by
  apply ae_of_ae_map (advance_continuous d).measurable.aemeasurable
  rw [phase_product_map]
  apply ae_iff.mpr
  rw [Measure.smul_apply,ae_iff.mp h,smul_zero]

end Erdos197.Limits

end

/-! ## Slice -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {P K : Type} [MeasurableSpace P] [MeasurableSpace K]
    {τ : Measure ℝ} [SFinite τ] {μ : Measure P} [SFinite μ]
    {π : Measure K} [SFinite π]

theorem across {V : ℝ × P × K → Prop} (m : MeasurableSet {x | V x})
    (h : ∀ᵐ x ∂τ.prod (μ.prod π), V x) :
    ∀ᵐ p ∂μ, ∀ᵐ z ∂τ.prod π, V (z.1,p,z.2) := by
  have a : ∀ᵐ x ∂(τ.prod μ).prod π, V (x.1.1,x.1.2,x.2) :=
    (measurePreserving_prodAssoc τ μ π).quasiMeasurePreserving.ae h
  have b : ∀ᵐ q ∂μ.prod τ, ∀ᵐ k ∂π, V (q.2,q.1,k) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod a)
  filter_upwards [Measure.ae_ae_of_ae_prod b] with p hp
  exact (Measure.ae_prod_iff_ae_ae
    (show MeasurableSet {z : ℝ × K | V (z.1,p,z.2)} from
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) m)).mpr hp

def atResidue (π : Measure K) (W : Set (ℝ × P × K)) (p : P) : Prop :=
  ∀ᵐ z ∂positiveLaw π, (z.1,p,z.2) ∈ W

theorem atResidue_full {W : Set (ℝ × P × K)} (m : MeasurableSet W)
    (h : ∀ᵐ x ∂positiveLaw (μ.prod π), x ∈ W) :
    ∀ᵐ p ∂μ, atResidue π W p := across (V := fun x ↦ x ∈ W) m h

end Erdos197.Limits

end

/-! ## Lane Limit -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology Finset
open scoped Classical

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (w : Avoiding) (hu : Diverges U)
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {a b : ℚ} (c : Bool)

theorem lane_limit (ha : 0 < (a : ℝ)) (b : ℚ) {d : ℕ} [NeZero d] (r : ZMod d) :
    Tendsto (fun n : ℕ ↦
        ((Density.lane ⟨w,n⟩ c a b r.val d).card : ℝ) / n)
      (U : Filter ℕ) (𝓝 (∫ x, (timeTest a b c).prob (S.labels w hu) x *
        cell r x.2.1 ∂(volume.prod μ))) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (b : ℝ)
  have cv := S.test_real w (timeTest a b c) hu μ ha.le hD.le
    (fun x ↦ cell r x.2.1) ((cell_continuous r).comp (continuous_fst.comp continuous_snd))
    (fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (cell_bounds r _).1]
      exact (cell_bounds r _).2)
  apply cv.congr'
  filter_upwards [hu 0] with n pos
  have hn : 0 < n := by exact_mod_cast pos
  let A := Density.lane ⟨w,n⟩ c a b r.val d
  have sub : A ⊆ range (D*n) := by
    intro j hj
    have h := (Density.mem_points.mp (mem_filter.mp hj).1).1.2
    have bound : (j : ℝ) < D*(n : ℝ) := h.trans (mul_lt_mul_of_pos_right hD pos)
    exact mem_range.mpr (by exact_mod_cast bound)
  have eq (j : ℕ) :
      (if (timeTest a b c).holds w n j then cell r (S.location n j).2.1 else 0) =
        if j ∈ A then (1 : ℝ) else 0 := by
    have e : (j : ZMod d) = r ↔ j ≡ r.val [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    simp only [timeTest_holds a b c w hn,cell,S.residue_location d,Int.cast_natCast,e,A,
      Density.lane,mem_filter,Density.mem_points,ite_and]
  simp only [eq,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,
    nsmul_eq_mul,mul_one]
  rfl

theorem lane_integral_bound (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) [NeZero d] (r : ZMod d),
      δ / d ≤ ∫ x, (timeTest a b c).prob (S.labels w hu) x * cell r x.2.1 ∂(volume.prod μ) := by
  obtain ⟨K,hk,h⟩ := Density.progressions c ha hab
  refine ⟨1/(K : ℝ),by positivity,?_⟩
  intro d inst r
  obtain ⟨M,hm⟩ := h d r.val (NeZero.pos d) w
  apply ge_of_tendsto (S.lane_limit w hu μ c ha b r)
  filter_upwards [hu M,hu 0] with n big pos
  have bound := hm n (by exact_mod_cast big.le)
  have dp : 0 < d := NeZero.pos d
  have e : (1 : ℝ) / K / d = 1 / ((d : ℝ)*K) := by field_simp
  rw [e,div_le_div_iff₀ (by positivity) pos,one_mul,mul_comm _ ((d : ℝ)*K)]
  exact_mod_cast bound

end Erdos197.Limits.Spectrum

end

/-! ## Cell Lower -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Finset
open scoped Classical

variable [MeasurableSpace Residues] [BorelSpace Residues] {μ : Measure Residues}

theorem cell_product {F : Residues → ℝ} (hf : Integrable F μ) {d : ℕ} [NeZero d]
    (r : ZMod d) : Integrable (fun p ↦ F p * cell r p) μ := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul (cell_continuous r).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [norm_mul,Real.norm_eq_abs (cell r p),abs_of_nonneg (cell_bounds r p).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (cell_bounds r p).2

theorem cell_compact {F : Residues → ℝ} (hf : Integrable F μ)
    (low : ∀ (d : ℕ) [NeZero d] (r : ZMod d), 0 ≤ ∫ p, F p * cell r p ∂μ)
    {A : Set Residues} (ha : IsCompact A) : 0 ≤ ∫ p in A, F p ∂μ := by
  apply ge_of_tendsto (saturation_limit ha hf)
  apply Eventually.of_forall
  intro n
  let B := residueMap n.factorial '' A
  let R := (Set.toFinite B).toFinset
  have e : (saturation A n).indicator F =
      fun p ↦ ∑ r ∈ R, F p * cell r p := by
    funext p
    rw [← mul_sum]
    by_cases hp : residueMap n.factorial p ∈ B
    · rw [Set.indicator_of_mem (show p ∈ saturation A n from hp)]
      simp [cell,R,hp]
    · rw [Set.indicator_of_notMem (show p ∉ saturation A n from hp)]
      simp [cell,R,hp]
  rw [← integral_indicator (saturation_closed A n).measurableSet,e,
    integral_finsetSum _ (fun r _ ↦ cell_product hf r)]
  exact sum_nonneg fun r _ ↦ low _ r

variable [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.Regular]

theorem cell_positive {F : Residues → ℝ} (mf : Measurable F) (hf : Integrable F μ)
    {a : ℝ} (pa : 0 < a)
    (low : ∀ (d : ℕ) [NeZero d] (r : ZMod d), a / d ≤ ∫ p, F p * cell r p ∂μ) :
    ∀ᵐ p ∂μ, 0 < F p := by
  have g := hf.sub (integrable_const a)
  have lower (d : ℕ) [NeZero d] (r : ZMod d) : 0 ≤ ∫ p, (F p-a) * cell r p ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub (cell_product hf r) ((cell_int μ r).const_mul a),
      integral_const_mul,cell_mean μ r,mul_one_div,sub_nonneg]
    exact low d r
  apply ae_iff.mpr
  by_contra ne
  have ms : MeasurableSet {p | ¬0 < F p} := (measurableSet_lt measurable_const mf).compl
  obtain ⟨A,sub,ha,pos⟩ := ms.exists_lt_isCompact_of_ne_top
    (measure_ne_top μ _) (pos_iff_ne_zero.mpr ne)
  have nonneg := cell_compact g lower ha
  have top : (∫ p in A, F p - a ∂μ) ≤ ∫ _ in A, -a ∂μ := by
    refine integral_mono_ae g.integrableOn (integrable_const _) ?_
    filter_upwards [ae_restrict_mem ha.measurableSet] with p hp
    simpa only [zero_sub] using sub_le_sub (not_lt.mp (sub hp)) (le_refl a)
  rw [setIntegral_const,smul_eq_mul] at top
  exact (mul_neg_of_pos_of_neg (ENNReal.toReal_pos pos.ne' (measure_ne_top μ A))
    (neg_neg_of_pos pa)).not_ge (nonneg.trans top)

end Erdos197.Limits

end

/-! ## Local Time -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K)
    (a b : ℚ) (c : Bool)

def localTime (p : Residues) : ℝ :=
  ∫ k, ∫ t in Set.Ioo (a : ℝ) b, share κ c (t,p,k) ∂volume ∂π

variable [IsProbabilityMeasure π]

theorem localTime_measurable : Measurable (localTime κ π a b c) := by
  have m := (measurable_share κ c).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Set.Ioo (a : ℝ) (b : ℝ)))
  exact (m.integral_prod_right' (ν := π)).measurable

omit [IsProbabilityMeasure π] in
theorem localTime_eq (p : Residues) : localTime κ π a b c p =
    ∫ k, ∫ t, (timeTest a b c).prob κ (t,p,k) ∂volume ∂π := by
  unfold localTime
  simp only [timeTest_prob,integral_indicator measurableSet_Ioo]

variable [TopologicalSpace K] [T2Space K] [SecondCountableTopology K] [CompactSpace K]
    [BorelSpace K] [BorelSpace Residues] [IsMarkovKernel κ]
    (μ : Measure Residues) [IsProbabilityMeasure μ]

theorem localTime_integrable : Integrable (localTime κ π a b c) μ := by
  have h := (timeTest a b c).prob_integrable κ ((volume : Measure ℝ).prod (μ.prod π))
  rw [funext (localTime_eq κ π a b c)]
  exact h.integral_prod_right.integral_prod_left

theorem localTime_cell {d : ℕ} [NeZero d] (r : ZMod d) :
    (∫ x, (timeTest a b c).prob κ x * cell r x.2.1 ∂(volume.prod (μ.prod π))) =
      ∫ p, localTime κ π a b c p * cell r p ∂μ := by
  let ν := (volume : Measure ℝ).prod (μ.prod π)
  let T := timeTest a b c
  have h := T.prob_integrable κ ν
  have i : Integrable (fun x ↦ T.prob κ x * cell r x.2.1) ν := by
    apply h.norm.mono' (h.aestronglyMeasurable.mul
      ((cell_continuous r).comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable)
    filter_upwards with x
    change ‖T.prob κ x * cell r x.2.1‖ ≤ ‖T.prob κ x‖
    rw [norm_mul,Real.norm_eq_abs (cell r _),abs_of_nonneg (cell_bounds r _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (cell_bounds r _).2
  rw [integral_prod_symm _ i,integral_prod _ i.integral_prod_right]
  simp only [integral_mul_const,localTime_eq,T]

end Erdos197.Limits

end

/-! ## Mix -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K) (c : Bool)

def mix (p : Residues) (t : ℝ) : ℝ := ∫ k, share κ c (t,p,k) ∂π

variable [IsProbabilityMeasure π] [IsMarkovKernel κ]

omit [IsMarkovKernel κ] in
theorem mix_measurable : Measurable (Function.uncurry (mix κ π c)) := by
  have m : Measurable (fun z : (Residues × ℝ) × K ↦ share κ c (z.1.2,z.1.1,z.2)) :=
    (measurable_share κ c).comp
      (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  exact (m.stronglyMeasurable.integral_prod_right' (ν := π)).measurable

theorem mix_bounds (p : Residues) (t : ℝ) : 0 ≤ mix κ π c p t ∧ mix κ π c p t ≤ 1 := by
  have i : Integrable (fun k ↦ share κ c (t,p,k)) π := by
    apply (integrable_const (1 : ℝ)).mono'
      ((measurable_share κ c).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    filter_upwards with k
    change ‖share κ c (t,p,k)‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (share_bounds κ c _).1]
    exact (share_bounds κ c _).2
  refine ⟨integral_nonneg fun k ↦ (share_bounds κ c _).1,?_⟩
  apply (integral_mono i (integrable_const (1 : ℝ)) (fun k ↦ (share_bounds κ c _).2)).trans
  simp

theorem mix_int (p : Residues) (a b : ℝ) :
    IntegrableOn (mix κ π c p) (Set.Ioo a b) := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  apply (integrable_const (1 : ℝ)).mono'
    ((mix_measurable κ π c).comp measurable_prodMk_left).aestronglyMeasurable
  filter_upwards with t
  change ‖mix κ π c p t‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (mix_bounds κ π c p t).1]
  exact (mix_bounds κ π c p t).2

theorem localTime_mix (a b : ℚ) (p : Residues) :
    localTime κ π a b c p = ∫ t in Set.Ioo (a : ℝ) b, mix κ π c p t := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (a : ℝ) b)) := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have m : Measurable (fun z : K × ℝ ↦ share κ c (z.2,p,z.1)) :=
    (measurable_share κ c).comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  apply integral_integral_swap (f := fun k t ↦ share κ c (t,p,k))
  apply (integrable_const (1 : ℝ)).mono' m.aestronglyMeasurable
  filter_upwards with z
  change ‖share κ c (z.2,p,z.1)‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (share_bounds κ c _).1]
  exact (share_bounds κ c _).2

end Erdos197.Limits

end

/-! ## Full Time -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter ProbabilityTheory

theorem widen_mix {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    (κ : Kernel (ℝ × Residues × K) Label) [IsMarkovKernel κ]
    (π : Measure K) [IsProbabilityMeasure π] (c : Bool) (p : Residues)
    (h : ∀ a b : ℚ, 0 < (a : ℝ) → (a : ℝ) < b → 0 < localTime κ π a b c p)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) :
    0 < ∫ t in Set.Ioo u v, mix κ π c p t := by
  obtain ⟨a,ua,av⟩ := exists_rat_btwn huv
  obtain ⟨b,ab,bv⟩ := exists_rat_btwn av
  have pos := h a b (hu.trans_lt ua) ab
  rw [localTime_mix] at pos
  refine pos.trans_le (setIntegral_mono_set (mix_int κ π c p u v) ?_ ?_)
  · exact Eventually.of_forall fun t ↦ (mix_bounds κ π c p t).1
  · exact Eventually.of_forall fun t ht ↦ ⟨ua.trans ht.1,ht.2.trans bv⟩

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (w : Avoiding) (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem full_time :
    ∀ᵐ p ∂μ, ∀ c : Bool, ∀ u v : ℝ, 0 ≤ u → u < v →
      0 < ∫ t in Set.Ioo u v, mix (S.labels w hu) π c p t := by
  let _ : Countable S.phase := S.small
  let _ : TopologicalSpace.PseudoMetrizableSpace Residues :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let κ := S.labels w hu
  have h : ∀ᵐ p ∂μ, ∀ (c : Bool) (a b : ℚ), 0 < (a : ℝ) → (a : ℝ) < b →
      0 < localTime κ π a b c p := by
    simp only [ae_all_iff]
    intro c a b ha hab
    obtain ⟨δ,pδ,bound⟩ := S.lane_integral_bound w hu (μ.prod π) c ha hab
    apply cell_positive (localTime_measurable κ π a b c)
      (localTime_integrable κ π a b c μ) pδ
    intro d inst r
    rw [← localTime_cell]
    exact bound d r
  filter_upwards [h] with p hp
  exact fun c ↦ widen_mix κ π c p (hp c)

end Spectrum
end Erdos197.Limits

end

/-! ## Crossing -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter ProbabilityTheory

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    [AddCommGroup K] (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K)

def Cross (c : Bool) (p q : Residues) (d : K) : Prop :=
  ∀ᵐ z ∂positiveLaw π,
    rating κ c (z.1,p,z.2) < rating κ c (2*z.1,q,2 • z.2-d) →
      share κ c (z.1,p,z.2) + share κ c (2*z.1,q,2 • z.2-d) ≤ 1

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [BorelSpace Residues] [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem crossing :
    ∃ P : Residues → Prop, (∀ᵐ p ∂μ, P p) ∧
      ∀ p q, P p → P q → ∀ c d, (2 • p - q,d) ∈ S.allowed c →
        Cross (S.labels w hu) π c p q d := by
  let _ : Countable S.phase := S.small
  obtain ⟨W,h,ok⟩ := S.simultaneous hu (μ.prod π)
  refine ⟨atResidue π W,atResidue_full h.meas h.full,?_⟩
  intro p q hp hq c d mem
  unfold atResidue at hp hq
  unfold Cross
  filter_upwards [hp,phase_ae π d hq] with z hx hy
  let x : S.Axis := (z.1,p,z.2)
  have eq : advance (2 • p-q,d) x = (2*z.1,q,2 • z.2-d) := by
    change (2*z.1,2 • p - (2 • p - q),2 • z.2-d) = _
    rw [sub_sub_cancel]
  have h' := ok x hx c _ mem (by rw [eq]; exact hy)
  unfold Vertical at h'
  rw [eq] at h'
  exact h'

end Spectrum
end Erdos197.Limits

end
