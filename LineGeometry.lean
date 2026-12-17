import CompactModel
import FixedEnds
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Connected.Clopen
import RankOrder

/-! ## Open Glue -/

section
namespace Erdos197.Limits
open Filter Topology

/-- Labels on fibres over an interval glue whenever every open piece meets
the domain and each point has a neighbourhood with a single label. -/
theorem glue_labels {X : Type} {I : Set ℝ} (ci : IsPreconnected I)
    {t r : X → ℝ} {E : Set X}
    (touch : ∀ x ∈ I, ∀ U : Set ℝ, IsOpen U → x ∈ U → ∃ y ∈ E, t y ∈ U)
    (flat : ∀ x ∈ I, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ E, t y ∈ U → ∀ z ∈ E, t z ∈ U → r y = r z) :
    ∀ y ∈ E, t y ∈ I → ∀ z ∈ E, t z ∈ I → r y = r z := by
  let Has (x a : ℝ) := ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ E, t y ∈ U → r y = a
  let P (x y : ℝ) := ∃ a, Has x a ∧ Has y a
  have near : ∀ x ∈ I, ∀ᶠ y in 𝓝[I] x, P x y := by
    intro x hx
    obtain ⟨U,op,mem,h⟩ := flat x hx
    obtain ⟨z,hz,uz⟩ := touch x hx U op mem
    have g := fun y hy uy ↦ h y hy uy z hz uz
    filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds mem)] with y hy
    exact ⟨r z,⟨U,op,mem,g⟩,U,op,hy,g⟩
  have tr : ∀ x y z, x ∈ I → y ∈ I → z ∈ I → P x y → P y z → P x z := by
    rintro x y z _ hy _ ⟨a,ha,U,ou,uy,f⟩ ⟨b,⟨V,ov,vy,g⟩,hb⟩
    obtain ⟨w,hw,uw,vw⟩ := touch y hy _ (ou.inter ov) ⟨uy,vy⟩
    have e := (f w hw uw).symm.trans (g w hw vw)
    exact ⟨a,ha,e.symm ▸ hb⟩
  have sy : ∀ x y, x ∈ I → y ∈ I → P x y → P y x := by
    rintro x y _ _ ⟨a,h,g⟩
    exact ⟨a,g,h⟩
  intro y hy iy z hz iz
  obtain ⟨a,⟨_,_,uy,f⟩,_,_,uz,g⟩ := ci.induction₂ P near tr sy iy iz
  exact (f y hy uy).trans (g z hz uz).symm

end Erdos197.Limits

end

/-! ## Line Area -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory

abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

def sample (q j : ℕ) (p : ℝ × ℝ) : ℝ := p.2 + (j:ℝ) / q * p.1

theorem shear (q j : ℕ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, sample q j p)) plane plane := by
  apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun d x : ℝ ↦ x + (j:ℝ) / q * d)
  · unfold Function.uncurry
    fun_prop
  exact Filter.Eventually.of_forall fun d ↦ map_add_right_eq_self volume ((j:ℝ) / q * d)

theorem step {q : ℕ} (hq : 0 < q) (i : ℕ) (p : ℝ × ℝ) :
    sample q (i+q) p = sample q i p + p.1 := by
  have h : (q:ℝ) ≠ 0 := by positivity
  unfold sample
  rw [Nat.cast_add,add_div,div_self h]
  ring

def crosses (q i : ℕ) (L H : Set ℝ) : Set (ℝ × ℝ) :=
  {p | sample q i p ∈ L ∧ sample q (i+q) p ∈ H}

def failure (q i : ℕ) (D B : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ D ∧ sample q i p ∈ B}

theorem cross_area {q : ℕ} (hq : 0 < q) (i : ℕ) {L H : Set ℝ}
    (ml : MeasurableSet L) (mh : MeasurableSet H) :
    MeasurableSet (crosses q i L H) ∧ plane (crosses q i L H) = volume L * volume H := by
  have m := (measurePreserving_prod_add_swap (volume : Measure ℝ) volume).comp (shear q i)
  have e : crosses q i L H = (fun p ↦ (sample q i p,sample q i p+p.1)) ⁻¹' (L ×ˢ H) := by
    ext p
    simp only [crosses,step hq,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_prod]
  rw [e]
  exact ⟨m.measurable (ml.prod mh),
    (m.measure_preimage (ml.prod mh).nullMeasurableSet).trans (Measure.prod_prod _ _)⟩

theorem fail_area (q i : ℕ) {D B : Set ℝ} (md : MeasurableSet D) (mb : MeasurableSet B) :
    MeasurableSet (failure q i D B) ∧ plane (failure q i D B) = volume D * volume B :=
  ⟨(shear q i).measurable (md.prod mb),
    ((shear q i).measure_preimage (md.prod mb).nullMeasurableSet).trans (Measure.prod_prod _ _)⟩

end Erdos197.Limits.Line

end

/-! ## Line Bounds -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory

def band (c r : ℝ) := Set.Ioo (c-r) (c+r)
def slab (c r : ℝ) := band 0 (2*r) ×ˢ band c (3*r)

theorem mem_band {x c r : ℝ} : x ∈ band c r ↔ |x-c| < r := by
  rw [abs_lt]
  unfold band
  rw [Set.mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem band_volume (c : ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (band c r) = 2*r := by
  rw [Measure.real,band,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith)]
  ring

variable {q i : ℕ} {p : ℝ × ℝ} {c r : ℝ}

theorem travel (hr : 0 < r) (d : p.1 ∈ band 0 (2*r))
    {m : ℕ} (hi : i < m*q) : |sample q i p-p.2| < (m:ℝ)*(2*r) := by
  have hq : (0:ℝ) < q := by
    have : 0 < q := Nat.pos_of_ne_zero (fun e ↦ by simp [e] at hi)
    exact_mod_cast this
  have hi' : (i:ℝ)/q < m := (div_lt_iff₀ hq).mpr (by exact_mod_cast hi)
  have hd := mem_band.mp d
  rw [sub_zero] at hd
  rw [sample,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ i/q)]
  exact (mul_le_mul_of_nonneg_left hd.le (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right hi' (by positivity))

theorem in_slab {L H : Set ℝ} (sl : L ⊆ band c r) (sh : H ⊆ band c r)
    (hr : 0 < r) (hi : i < q) : crosses q i L H ⊆ slab c r := by
  intro p hp
  have a := mem_band.mp (sl hp.1)
  have b := mem_band.mp (sh hp.2)
  rw [step (Nat.zero_le i |>.trans_lt hi)] at b
  have d : p.1 ∈ band 0 (2*r) := by
    rw [mem_band,sub_zero,abs_lt]
    rw [abs_lt] at a b
    constructor <;> linarith [a.1,a.2,b.1,b.2]
  refine ⟨d,mem_band.mpr ?_⟩
  have e := travel hr (p := p) d (m := 1) (i := i) (by simpa using hi)
  rw [abs_lt] at e a ⊢
  push_cast at e
  constructor <;> linarith [e.1,e.2,a.1,a.2]

theorem inside (hr : 0 < r) (hp : p ∈ slab c r) (hi : i < 4*q) :
    sample q i p ∈ band c (16*r) := by
  have e := travel hr (p := p) hp.1 hi
  have a := mem_band.mp hp.2
  rw [mem_band,abs_lt]
  rw [abs_lt] at e a
  push_cast at e
  constructor <;> linarith [e.1,e.2,a.1,a.2]

theorem sample_ap {x z y : ℕ} (h : x+y = 2*z) (p : ℝ × ℝ) (q : ℕ) :
    sample q x p + sample q y p = 2 * sample q z p := by
  have e : (x:ℝ)+y = 2*z := by exact_mod_cast h
  unfold sample
  rw [show (x:ℝ) = 2*z-y by linarith]
  ring

end Erdos197.Limits.Line

end

/-! ## Line Dense -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Metric Filter Topology
open scoped ENNReal

theorem band_ball (c r : ℝ) : band c r = ball c r := by
  ext x
  rw [mem_band,mem_ball,Real.dist_eq]

theorem line_density {E : Set ℝ} (m : MeasurableSet E) :
    ∀ᵐ x ∂volume.restrict E, ∃ r : ℝ, 0 < r ∧
      volume.real (band x (16*r) \ E) ≤ r / 100000000 := by
  have h := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume m.compl
  filter_upwards [ae_restrict_mem m,ae_restrict_of_ae h] with x hx d
  rw [Set.indicator_of_notMem (show x ∉ Eᶜ from fun a ↦ a hx)] at d
  have e := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp d
  rw [ENNReal.toReal_zero] at e
  have p : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,sp,b⟩ := (p.and (e.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/3200000000 by norm_num)))).exists
  change (volume (Eᶜ ∩ closedBall x s) / volume (closedBall x s)).toReal < _ at b
  rw [ENNReal.toReal_div,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity)] at b
  have u := (div_lt_iff₀ (show 0 < 2*s by positivity)).mp b
  refine ⟨s/16,by positivity,?_⟩
  have sub : band x (16*(s/16)) \ E ⊆ Eᶜ ∩ closedBall x s := by
    rw [show 16*(s/16) = s by ring,band_ball]
    exact fun _ v ↦ ⟨v.2,ball_subset_closedBall v.1⟩
  have f : volume (Eᶜ ∩ closedBall x s) ≠ ∞ := by
    apply measure_ne_top_of_subset Set.inter_subset_right
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_ne_top
  apply (measureReal_mono sub f).trans
  unfold Measure.real
  linarith

end Erdos197.Limits.Line

end

/-! ## One Cross -/

section
namespace Erdos197
namespace Segment

/-- In the first half of a 4q sample, a directed threshold crossing
at distance q can start at most once, for q a power of two. -/
theorem one_cross (h : ℕ) {p : ℕ → ℕ} (seg : Segment p (4*2^h)) (T : ℕ)
    {i j : ℕ} (hi : i < 2^h) (hj : j < 2^h)
    (a : p i < T) (b : T ≤ p (i+2^h)) (c : p j < T) (d : T ≤ p (j+2^h)) :
    i = j := by
  induction h generalizing p i j with
  | zero => simp only [pow_zero] at hi hj; omega
  | succ h ih =>
    rw [pow_succ'] at seg hi hj b d
    have q : 0 < (2 : ℕ)^h := by positivity
    have seg' : Segment p (2*(4*2^h)) := by
      rw [Nat.mul_left_comm 2 4]
      exact seg
    obtain ⟨r,hr,ord⟩ := seg'.half_orientation (by omega)
    have par : i%2 = j%2 := by
      by_contra ne
      by_cases e : i%2 = r
      · have := ord (i+2*2^h) j (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      · have := ord (j+2*2^h) i (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
    let x := i%2
    let f (n : ℕ) := p (x+2*n)
    have lt : x < 2 := Nat.mod_lt _ (by decide)
    have s : Segment f (4*2^h) := by
      constructor
      · intro l m hl hm e
        have v := seg'.inj (x := x+2*l) (y := x+2*m) (by omega) (by omega) e
        omega
      · intro l m n hl hm hn e
        exact seg'.flip (x := x+2*l) (z := x+2*m) (y := x+2*n)
          (by omega) (by omega) (by omega) (by omega)
    have ei : x+2*(i/2) = i := by unfold x; omega
    have ej : x+2*(j/2) = j := by unfold x; omega
    have k := ih s (i := i/2) (j := j/2) (by omega) (by omega)
      (by unfold f; rwa [ei]) (by unfold f; rw [Nat.mul_add,← Nat.add_assoc,ei]; exact b)
      (by unfold f; rwa [ej]) (by unfold f; rw [Nat.mul_add,← Nat.add_assoc,ej]; exact d)
    omega

end Segment

namespace Limits

theorem one_cross (h : ℕ) {r : ℕ → ℝ}
    (ord : ∀ x < 4*2^h, ∀ z < 4*2^h, ∀ y < 4*2^h,
      x+y = 2*z → Extreme (r x) (r z) (r y)) (t : ℝ)
    {i j : ℕ} (hi : i < 2^h) (hj : j < 2^h)
    (a : r i < t) (b : t ≤ r (i+2^h)) (c : r j < t) (d : t ≤ r (j+2^h)) :
    i = j := by
  obtain ⟨p,T,s,e⟩ := tie_break _ _ t ord
  exact s.one_cross h T hi hj ((e i (by omega)).mpr a)
    (not_lt.mp fun u ↦ b.not_gt ((e _ (by omega)).mp u))
    ((e j (by omega)).mpr c) (not_lt.mp fun u ↦ d.not_gt ((e _ (by omega)).mp u))

end Limits
end Erdos197

end

/-! ## Area Budget -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Finset
open scoped ENNReal

theorem budget {X : Type} [MeasurableSpace X] {μ : Measure X} {q n : ℕ}
    {A B : ℕ → Set X} {W : Set X} {a b : ℝ≥0∞}
    (ha : ∀ i, MeasurableSet (A i) ∧ μ (A i) = a)
    (hb : ∀ j, MeasurableSet (B j) ∧ μ (B j) = b)
    (sub : ∀ i < q, A i ⊆ W)
    (uniq : ∀ x ∈ W, (∀ j < n, x ∉ B j) →
      ∀ i < q, ∀ k < q, x ∈ A i → x ∈ A k → i = k) :
    (q : ℝ≥0∞) * a ≤ μ W + q * (n * b) := by
  let bad := ⋃ j ∈ range n, B j
  have mb : MeasurableSet bad := MeasurableSet.biUnion (countable_toSet _)
    (fun j _ ↦ (hb j).1)
  have bb : μ bad ≤ n * b := by
    refine (measure_biUnion_finset_le _ _).trans_eq ?_
    simp only [fun j ↦ (hb j).2, sum_const, card_range, nsmul_eq_mul]
  let good := fun i ↦ A i \ bad
  have dis : Set.PairwiseDisjoint (↑(range q) : Set ℕ) good := by
    intro i hi k hk ne
    rw [Finset.mem_coe,mem_range] at hi hk
    refine Set.disjoint_left.mpr fun x h g ↦ ne (uniq x (sub _ hi h.1) ?_ i hi k hk h.1 g.1)
    exact fun j hj v ↦ h.2 (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,v⟩)
  have ss : (⋃ i ∈ range q, good i) ⊆ W := by
    intro x hx
    obtain ⟨i,hi,gi⟩ := Set.mem_iUnion₂.mp hx
    exact sub _ (mem_range.mp hi) gi.1
  have ub := measure_mono (μ := μ) ss
  rw [measure_biUnion_finset dis (fun i _ ↦ (ha i).1.diff mb)] at ub
  calc
    (q : ℝ≥0∞) * a = ∑ _ ∈ range q, a := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range q, (μ (good i) + n * b) := by
      refine sum_le_sum (fun i _ ↦ ?_)
      have h : A i ⊆ good i ∪ bad := fun x hx ↦ (em (x ∈ bad)).symm.imp (And.intro hx) id
      rw [← (ha i).2]
      exact (measure_mono h).trans ((measure_union_le _ _).trans (add_le_add le_rfl bb))
    _ ≤ μ W + q * (n * b) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      exact add_le_add ub le_rfl

end Erdos197.Limits.Line

end

/-! ## Line Cross -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory
open scoped ENNReal

structure Ordered (E : Set ℝ) (R : ℝ → ℝ) : Prop where
  meas : MeasurableSet E
  rank : Measurable R
  extreme : ∀ x ∈ E, ∀ z ∈ E, ∀ y ∈ E, x+y = 2*z → Extreme (R x) (R z) (R y)

variable {E : Set ℝ} {R : ℝ → ℝ} (ord : Ordered E R) {c r : ℝ}

include ord in
theorem Ordered.area (h : ℕ) (hr : 0 < r) {t : ℝ} {L H : Set ℝ}
    (ml : MeasurableSet L) (mh : MeasurableSet H)
    (sl : L ⊆ band c r) (sh : H ⊆ band c r)
    (lo : ∀ x ∈ L, R x < t) (hi : ∀ x ∈ H, t ≤ R x) :
    (2^h:ℕ) * (volume L * volume H) ≤ plane (slab c r) +
      (2^h:ℕ) * ((4*2^h:ℕ) * (volume (band 0 (2*r)) * volume (band c (16*r) \ E))) := by
  let q : ℕ := 2^h
  have qp : 0 < q := by unfold q; positivity
  apply budget (A := fun i ↦ crosses q i L H)
    (B := fun j ↦ failure q j (band 0 (2*r)) (band c (16*r) \ E))
    (fun i ↦ cross_area qp i ml mh)
    (fun j ↦ fail_area _ _ measurableSet_Ioo (measurableSet_Ioo.diff ord.meas))
    (fun i a ↦ in_slab sl sh hr a)
  intro p hp ok i a j b v w
  have good : ∀ k < 4*q, sample q k p ∈ E := by
    intro k hk
    exact Classical.byContradiction fun bad ↦ ok k hk ⟨hp.1,inside hr hp hk,bad⟩
  exact one_cross h (r := fun k ↦ R (sample q k p))
    (fun x hx z hz y hy e ↦ ord.extreme _ (good _ hx) _ (good _ hz) _ (good _ hy)
      (sample_ap e _ _)) t a b (lo _ v.1) (hi _ v.2) (lo _ w.1) (hi _ w.2)

theorem rectangle (c : ℝ) {r : ℝ} (hr : 0 < r) :
    plane.real (slab c r) = 24*r^2 := by
  rw [Measure.real,slab,plane,Measure.prod_prod,ENNReal.toReal_mul]
  change volume.real _ * volume.real _ = _
  rw [band_volume _ (by positivity),band_volume _ (by positivity)]
  ring

end Erdos197.Limits.Line

end

/-! ## Line Split -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory
open scoped ENNReal

variable {E : Set ℝ} {R : ℝ → ℝ} (ord : Ordered E R) {c r : ℝ}

def DenseAt (E : Set ℝ) (c r : ℝ) : Prop :=
  volume.real (band c (16*r) \ E) ≤ r / 100000000

include ord in
theorem Ordered.split (hr : 0 < r) (hd : DenseAt E c r) {t : ℝ} {L H : Set ℝ}
    (ml : MeasurableSet L) (mh : MeasurableSet H)
    (sl : L ⊆ band c r) (sh : H ⊆ band c r)
    (lo : ∀ x ∈ L, R x < t) (hi : ∀ x ∈ H, t ≤ R x) :
    volume.real L ≤ r/8 ∨ volume.real H ≤ r/8 := by
  have fin : ∀ x y : ℝ, volume (band x y) ≠ ∞ := by
    intro x y
    rw [band,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have fs : plane (slab c r) ≠ ∞ := by
    rw [slab,plane,Measure.prod_prod]
    exact ENNReal.mul_ne_top (fin _ _) (fin _ _)
  have fd : volume (band c (16*r) \ E) ≠ ∞ :=
    measure_ne_top_of_subset Set.sdiff_subset (fin _ _)
  have fb := fin 0 (2*r)
  have bound := ord.area 12 hr ml mh sl sh lo hi
  have z := ENNReal.toReal_mono (by finiteness) bound
  rw [ENNReal.toReal_add fs (by finiteness)] at z
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast] at z
  simp only [← measureReal_def] at z
  rw [rectangle c hr,band_volume 0 (by positivity)] at z
  norm_num at z
  by_contra! h
  have lg := mul_lt_mul_of_pos_right h.1 (by positivity : 0 < r/8)
  have hg := mul_lt_mul_of_pos_left h.2 ((by positivity : 0 < r/8).trans h.1)
  unfold DenseAt at hd
  linarith only [lg,hg,z,mul_le_mul_of_nonneg_left hd hr.le,sq_nonneg r]

end Erdos197.Limits.Line

end

/-! ## Line Pair -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory
open scoped ENNReal

theorem band_fin (c r : ℝ) : volume (band c r) ≠ ∞ := by
  rw [band,Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

theorem half_map (x : ℝ) :
    (volume : Measure ℝ).map (fun y ↦ (x+y)/2) = (2 : ℝ≥0∞) • volume := by
  have e : (fun y : ℝ ↦ (x+y)/2) = ((2:ℝ)⁻¹ * ·) ∘ (x + ·) := by
    ext y
    simp only [Function.comp_apply]
    ring
  rw [e,← Measure.map_map (measurable_const_mul _) (measurable_const_add _),
    map_add_left_eq_self,Real.map_volume_mul_left (by norm_num : (2:ℝ)⁻¹ ≠ 0)]
  norm_num

theorem mid_pair {T : Set ℝ} (mt : MeasurableSet T) (ft : volume T ≠ ∞)
    {c r : ℝ} (hr : 0 < r) (small : volume.real T ≤ r/2)
    {x : ℝ} (hx : x ∈ band c r) :
    ∃ y ∈ band c r, y ∉ T ∧ (x+y)/2 ∈ band c r ∧ (x+y)/2 ∉ T := by
  let B := (fun y ↦ (x+y)/2) ⁻¹' T
  have e : volume B = 2 * volume T := by
    unfold B
    rw [← Measure.map_apply (by fun_prop) mt,half_map,Measure.smul_apply,smul_eq_mul]
  have f : volume B ≠ ∞ := by rw [e]; finiteness
  have b : volume.real B = 2 * volume.real T := by
    rw [Measure.real,e,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
    rfl
  by_contra bad
  have sub : band c r ⊆ T ∪ B := by
    intro y hy
    by_cases h : y ∈ T
    · exact .inl h
    right
    change (x+y)/2 ∈ T
    by_contra v
    refine bad ⟨y,hy,h,?_,v⟩
    exact ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  have le := (measureReal_mono sub (measure_union_ne_top ft f)).trans (measureReal_union_le _ _)
  rw [band_volume c hr,b] at le
  linarith

end Erdos197.Limits.Line

end

/-! ## Thin Tails -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory
open scoped ENNReal

theorem thin_cover (F : ℚ → Set ℝ)
    (lin : ∀ i j, F i ⊆ F j ∨ F j ⊆ F i)
    (fin : ∀ i, volume (F i) ≠ ∞) (m : ∀ i, MeasurableSet (F i))
    {δ : ℝ} (dp : 0 ≤ δ) :
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≠ ∞ ∧ volume.real V ≤ δ ∧
      ∀ i, volume.real (F i) ≤ δ → F i ⊆ V := by
  let D := {i : ℚ // volume.real (F i) ≤ δ}
  let A (i : D) := F i.1
  have d : Directed (· ⊆ ·) A := by
    intro i j
    rcases lin i.1 j.1 with h|h
    · exact ⟨j,h,Set.Subset.rfl⟩
    exact ⟨i,Set.Subset.rfl,h⟩
  have b : volume (⋃ i, A i) ≤ ENNReal.ofReal δ := by
    rw [d.measure_iUnion]
    refine iSup_le fun i ↦ ?_
    exact (ofReal_measureReal (fin i.1)).symm.trans_le (ENNReal.ofReal_le_ofReal i.2)
  refine ⟨⋃ i, A i,MeasurableSet.iUnion (fun i ↦ m i.1),
    (lt_of_le_of_lt b ENNReal.ofReal_lt_top).ne,?_,fun i h ↦ Set.subset_iUnion A ⟨i,h⟩⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans_eq (ENNReal.toReal_ofReal dp)

def lower (V : Set ℝ) (R : ℝ → ℝ) (i : ℚ) := V ∩ {x | R x < i}
def upper (V : Set ℝ) (R : ℝ → ℝ) (i : ℚ) := V ∩ {x | (i:ℝ) ≤ R x}

theorem mlow {V : Set ℝ} {R : ℝ → ℝ} (mv : MeasurableSet V) (mr : Measurable R) (i : ℚ) :
    MeasurableSet (lower V R i) :=
  mv.inter (measurableSet_lt mr measurable_const)

theorem mhigh {V : Set ℝ} {R : ℝ → ℝ} (mv : MeasurableSet V) (mr : Measurable R) (i : ℚ) :
    MeasurableSet (upper V R i) :=
  mv.inter (measurableSet_le measurable_const mr)

theorem concentrate {V : Set ℝ} {R : ℝ → ℝ}
    (mv : MeasurableSet V) (fv : volume V ≠ ∞) (mr : Measurable R)
    {δ : ℝ} (dp : 0 ≤ δ)
    (small : ∀ i : ℚ, volume.real (lower V R i) ≤ δ ∨ volume.real (upper V R i) ≤ δ) :
    ∃ T : Set ℝ, MeasurableSet T ∧ volume T ≠ ∞ ∧ volume.real T ≤ 2*δ ∧
      ∀ x ∈ V, x ∉ T → ∀ y ∈ V, y ∉ T → R x = R y := by
  have l : ∀ i j, lower V R i ⊆ lower V R j ∨ lower V R j ⊆ lower V R i := by
    intro i j
    exact (le_total (i:ℝ) j).imp (fun h _ a ↦ ⟨a.1,lt_of_lt_of_le a.2 h⟩)
      (fun h _ a ↦ ⟨a.1,lt_of_lt_of_le a.2 h⟩)
  have u : ∀ i j, upper V R i ⊆ upper V R j ∨ upper V R j ⊆ upper V R i := by
    intro i j
    exact (le_total (j:ℝ) i).imp (fun h _ a ↦ ⟨a.1,h.trans a.2⟩)
      (fun h _ a ↦ ⟨a.1,h.trans a.2⟩)
  obtain ⟨A,ma,fa,ba,ca⟩ := thin_cover _ l
    (fun _ ↦ measure_ne_top_of_subset Set.inter_subset_left fv) (mlow mv mr) dp
  obtain ⟨B,mb,fb,bb,cb⟩ := thin_cover _ u
    (fun _ ↦ measure_ne_top_of_subset Set.inter_subset_left fv) (mhigh mv mr) dp
  refine ⟨A ∪ B,ma.union mb,measure_union_ne_top fa fb,(measureReal_union_le _ _).trans (by linarith),?_⟩
  have le : ∀ x ∈ V, x ∉ A ∪ B → ∀ y ∈ V, y ∉ A ∪ B → R y ≤ R x := by
    intro x hx ax y hy ay
    by_contra! lt
    obtain ⟨i,xi,iy⟩ := exists_rat_btwn lt
    rcases small i with g | g
    · exact ax (.inl (ca i g ⟨hx,xi⟩))
    exact ay (.inr (cb i g ⟨hy,iy.le⟩))
  exact fun x hx ax y hy ay ↦ le_antisymm (le y hy ay x hx ax) (le x hx ax y hy ay)

end Erdos197.Limits.Line

end

/-! ## Line Peak -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory
open scoped ENNReal

variable {E : Set ℝ} {R : ℝ → ℝ} (ord : Ordered E R) {c r : ℝ}

include ord in
theorem Ordered.uniform (hr : 0 < r) (hd : DenseAt E c r) :
    ∀ x ∈ band c r ∩ E, ∀ y ∈ band c r ∩ E, R x = R y := by
  let V := band c r ∩ E
  have mv : MeasurableSet V := measurableSet_Ioo.inter ord.meas
  have fv : volume V ≠ ∞ := measure_ne_top_of_subset Set.inter_subset_left (band_fin c r)
  have small : ∀ i, volume.real (lower V R i) ≤ r/8 ∨ volume.real (upper V R i) ≤ r/8 :=
    fun i ↦ ord.split hr hd (t := i) (mlow mv ord.rank i) (mhigh mv ord.rank i)
      (fun _ a ↦ a.1.1) (fun _ a ↦ a.1.1) (fun _ a ↦ a.2) (fun _ a ↦ a.2)
  obtain ⟨T,mt,ft,bt,eq⟩ := concentrate mv fv ord.rank (by positivity) small
  let B := band c (16*r) \ E
  have mb : MeasurableSet B := measurableSet_Ioo.diff ord.meas
  have fb : volume B ≠ ∞ := measure_ne_top_of_subset Set.sdiff_subset (band_fin _ _)
  have thin : volume.real (B ∪ T) ≤ r/2 := by
    have h : volume.real B ≤ r/100000000 := hd
    exact (measureReal_union_le _ _).trans (by linarith)
  have good : ∀ x ∈ band c r, x ∉ B ∪ T → x ∈ V ∧ x ∉ T := by
    intro x h u
    have b : x ∈ band c (16*r) := ⟨by linarith [h.1],by linarith [h.2]⟩
    exact ⟨⟨h,Classical.byContradiction fun ne ↦ u (.inl ⟨b,ne⟩)⟩,fun k ↦ u (.inr k)⟩
  have rep : ∀ x ∈ V, ∃ y ∈ V, y ∉ T ∧ R x = R y := by
    intro x hx
    obtain ⟨y,hy,ay,hz,az⟩ := mid_pair (mb.union mt) (measure_union_ne_top fb ft) hr thin hx.1
    obtain ⟨v,d⟩ := good y hy ay
    obtain ⟨w,e⟩ := good _ hz az
    have ext := ord.extreme y v.2 _ w.2 x hx.2 (by ring)
    rw [← eq y v d _ w e] at ext
    exact ⟨y,v,d,ext.unique⟩
  intro x hx y hy
  obtain ⟨z,hz,az,xz⟩ := rep x hx
  obtain ⟨w,hw,aw,yw⟩ := rep y hy
  exact xz.trans ((eq z hz az w hw aw).trans yw.symm)

end Erdos197.Limits.Line

end

/-! ## Line Local -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Metric

variable {E : Set ℝ} {R : ℝ → ℝ} (ord : Ordered E R)

include ord in
theorem Ordered.locally :
    ∀ᵐ x ∂volume.restrict E, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ E, y ∈ band x r → R y = R x := by
  filter_upwards [ae_restrict_mem ord.meas,line_density ord.meas] with x hx d
  obtain ⟨r,hr,h⟩ := d
  have mem : x ∈ band x r := mem_band.mpr (by simpa using hr)
  exact ⟨r,hr,fun y hy hy' ↦ ord.uniform hr (c := x) h y ⟨hy',hy⟩ x ⟨mem,hx⟩⟩

include ord in
theorem Ordered.full {I : Set ℝ} (op : IsOpen I) (ci : IsPreconnected I)
    (h : volume (I \ E) = 0) :
    ∀ x ∈ E, x ∈ I → ∀ y ∈ E, y ∈ I → R x = R y := by
  apply glue_labels (t := id) ci
  · intro x hx U ou ux
    by_contra none
    have sub : I ∩ U ⊆ I \ E := fun y hy ↦ ⟨hy.1,fun mem ↦ none ⟨y,mem,hy.2⟩⟩
    exact ((op.inter ou).measure_pos volume ⟨x,hx,ux⟩).ne' (measure_mono_null sub h)
  intro x hx
  obtain ⟨d,dp,sub⟩ := Metric.isOpen_iff.mp op x hx
  have dense : DenseAt E x (d/16) := by
    have a : band x (16*(d/16)) \ E ⊆ I \ E := by
      rw [show 16*(d/16) = d by ring,band_ball]
      exact fun _ v ↦ ⟨sub v.1,v.2⟩
    rw [DenseAt,Measure.real,measure_mono_null a h,ENNReal.toReal_zero]
    positivity
  have hr : 0 < d/16 := by positivity
  refine ⟨band x (d/16),isOpen_Ioo,mem_band.mpr (by simpa using hr),?_⟩
  exact fun y hy uy z hz uz ↦ ord.uniform hr dense y ⟨uy,hy⟩ z ⟨uz,hz⟩

end Erdos197.Limits.Line

end

/-! ## Line Core -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Metric Filter Topology
open scoped ENNReal

def core (E : Set ℝ) :=
  {x ∈ E | ∀ b : ℚ, 0 < (b:ℝ) → ∃ q : ℚ, 0 < (q:ℝ) ∧ q < b ∧ DenseAt E x q}

theorem core_ae {E : Set ℝ} (m : MeasurableSet E) : core E =ᵐ[volume] E := by
  have g : ∀ᵐ x ∂volume.restrict E, x ∈ core E := by
    have h := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume m.compl
    filter_upwards [ae_restrict_mem m,ae_restrict_of_ae h] with x hx d
    rw [Set.indicator_of_notMem (show x ∉ Eᶜ from fun a ↦ a hx)] at d
    have e := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp d
    rw [ENNReal.toReal_zero] at e
    refine ⟨hx,?_⟩
    intro w wp
    have p : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    have t : ∀ᶠ s : ℝ in 𝓝[>] 0, s < w := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds wp)
    obtain ⟨s,⟨sp,sw⟩,b⟩ := ((p.and t).and (e.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/6400000000 by norm_num)))).exists
    change (volume (Eᶜ ∩ closedBall x s) / volume (closedBall x s)).toReal < _ at b
    rw [ENNReal.toReal_div,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity)] at b
    have u := (div_lt_iff₀ (show 0 < 2*s by positivity)).mp b
    obtain ⟨q,l,a⟩ := exists_rat_btwn (show s/32 < s/16 by linarith)
    refine ⟨q,by linarith,?_,?_⟩
    · exact_mod_cast (show (q:ℝ) < w by linarith)
    have sub : band x (16*q) \ E ⊆ Eᶜ ∩ closedBall x s := by
      rw [band_ball]
      exact fun _ v ↦ ⟨v.2,ball_subset_closedBall (ball_subset_ball (by linarith) v.1)⟩
    have f : volume (Eᶜ ∩ closedBall x s) ≠ ∞ := by
      apply measure_ne_top_of_subset Set.inter_subset_right
      rw [Real.volume_closedBall]
      exact ENNReal.ofReal_ne_top
    apply (measureReal_mono sub f).trans
    unfold Measure.real
    linarith
  filter_upwards [(ae_restrict_iff' m).mp g] with x hx
  exact propext ⟨fun v ↦ v.1,hx⟩

theorem small_core {E : Set ℝ} {x : ℝ} (hx : x ∈ core E) {d : ℝ} (dp : 0 < d) :
    ∃ r, 0 < r ∧ r < d ∧ DenseAt E x r := by
  obtain ⟨b,p,l⟩ := exists_rat_btwn dp
  obtain ⟨q,a,c,e⟩ := hx.2 b p
  exact ⟨q,a,(show (q:ℝ) < b by exact_mod_cast c).trans l,e⟩

end Erdos197.Limits.Line

end

/-! ## Line Flow -/

noncomputable section
namespace Erdos197.Limits
open Cardinal

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]

theorem has_speed (H : Type) [AddCommGroup H] [Module ℚ H] [Countable H] :
    ∃ β : H →ₗ[ℚ] ℝ, Function.Injective β := by
  apply rank_le_iff_exists_linearMap.mp
  rw [Real.rank_rat_real]
  exact (rank_le_card ℚ H).trans (mk_le_aleph0.trans aleph0_lt_continuum.le)

def speed : H →ₗ[ℚ] ℝ := Classical.choose (has_speed H)

theorem speed_injective : Function.Injective (speed (H := H)) :=
  Classical.choose_spec (has_speed H)

theorem speed_ne {g : H} (ng : g ≠ 0) : speed g ≠ 0 :=
  fun eq ↦ ng (speed_injective (eq.trans (map_zero _).symm))

def flow : ℝ →+ Phases H where
  toFun v := ⟨fun g ↦ ((speed g * v : ℝ) : UnitAddCircle),by
    constructor
    · simp
    intro x y
    dsimp only
    rw [map_add,add_mul,AddCircle.coe_add]⟩
  map_zero' := by
    apply characters_ext
    intro g
    change ((speed g * 0 : ℝ) : UnitAddCircle) = 0
    simp
  map_add' u v := by
    apply characters_ext
    intro g
    change ((speed g * (u+v) : ℝ) : UnitAddCircle) =
      ((speed g * u : ℝ) : UnitAddCircle) + ((speed g * v : ℝ) : UnitAddCircle)
    rw [mul_add,AddCircle.coe_add]

theorem eval_flow (v : ℝ) (g : H) :
    evaluate g (flow v) = ((speed g * v : ℝ) : UnitAddCircle) := rfl

theorem flow_continuous : Continuous (flow (H := H)) := by
  have c : Continuous (fun v : ℝ ↦ fun g : H ↦ ((speed g * v : ℝ) : UnitAddCircle)) :=
    continuous_pi fun g ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul continuous_id)
  exact c.subtype_mk (fun v ↦ (flow (H := H) v).property)

end Erdos197.Limits

end

/-! ## Flow Hit -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]

def traceSet (A : Set (Phases H)) (k : Phases H) : Set ℝ :=
  {t | k + flow t ∈ A}

variable {A : Set (Phases H)} {I J : Set ℝ}

theorem trace_meas (ma : MeasurableSet A) (k : Phases H) : MeasurableSet (traceSet A k) :=
  (continuous_const.add flow_continuous).measurable ma

theorem trace_joint (ma : MeasurableSet A) :
    MeasurableSet {z : Phases H × ℝ | z.2 ∈ traceSet A z.1} :=
  (continuous_fst.add (flow_continuous.comp continuous_snd)).measurable ma

def hits (A : Set (Phases H)) (I : Set ℝ) :=
  {k | volume (I ∩ traceSet A k) ≠ 0}

theorem hits_meas (ma : MeasurableSet A) (mi : MeasurableSet I) : MeasurableSet (hits A I) :=
  (measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume)
    ((measurable_snd mi).inter (trace_joint ma))) measurable_const).compl

omit [MeasurableSpace (Phases H)] [BorelSpace (Phases H)] in
theorem hits_mono (A : Set (Phases H)) (s : I ⊆ J) : hits A I ⊆ hits A J :=
  fun _ h n ↦ h (measure_mono_null (Set.inter_subset_inter s (Set.Subset.refl _)) n)

theorem translate_hits (ma : MeasurableSet A) (mi : MeasurableSet I) (v : ℝ) :
    (fun k ↦ k + flow v) ⁻¹' hits A I = hits A ((· - v) ⁻¹' I) := by
  ext k
  have m := mi.inter (trace_meas ma (k + flow v))
  have p := measurePreserving_sub_right (volume : Measure ℝ) v
  change volume (I ∩ traceSet A (k + flow v)) ≠ 0 ↔ _
  rw [← p.measure_preimage m.nullMeasurableSet]
  have e : (· - v) ⁻¹' (I ∩ traceSet A (k + flow v)) =
      (· - v) ⁻¹' I ∩ traceSet A k := by
    ext t
    simp only [Set.mem_preimage,Set.mem_inter_iff,traceSet,Set.mem_ofPred_eq,
      add_assoc,← map_add,add_sub_cancel]
  rw [e]
  rfl

theorem hits_pos {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (ma : MeasurableSet A) (mi : MeasurableSet I) (pa : μ A ≠ 0) (pi : volume I ≠ 0) :
    μ (hits A I) ≠ 0 := by
  intro z
  have none : ∀ᵐ k ∂μ, ∀ᵐ t : ℝ, ¬ (t ∈ I ∧ t ∈ traceSet A k) := by
    have e : ∀ᵐ k ∂μ, volume (I ∩ traceSet A k) = 0 := ae_iff.mpr z
    filter_upwards [e] with k hk
    simp only [ae_iff,not_not]
    exact hk
  have rev := (Measure.ae_ae_comm ((measurable_snd mi).inter (trace_joint ma)).compl).mp none
  obtain ⟨t,ht,nt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pi (ae_restrict_of_ae rev)
  apply pa
  rw [← (measurePreserving_add_right μ (flow t)).measure_preimage ma.nullMeasurableSet]
  apply measure_mono_null _ (ae_iff.mp nt)
  exact fun _ hk h ↦ h ⟨ht,hk⟩

end Erdos197.Limits

end

/-! ## Phase Tone -/

noncomputable section
namespace Erdos197.Limits

theorem tone_half : tone (1/2) = -1 := by
  unfold tone
  push_cast
  rw [show Complex.I * (2 * (Real.pi : ℂ) * (1 / 2)) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

theorem speed_unique {a b : ℝ} (h : ∀ v : ℝ, tone (a * v) = tone (b * v)) : a = b := by
  by_contra ne
  let v := (1/2)/(a-b)
  have e : a*v = b*v+1/2 := by
    have l : (a-b)*v = 1/2 := mul_div_cancel₀ _ (sub_ne_zero.mpr ne)
    linarith
  have z := h v
  rw [e,tone_add,tone_half,mul_neg_one] at z
  have u : tone (b*v) = 0 := by linear_combination -z / 2
  have := tone_norm (b*v)
  rw [u,norm_zero] at this
  exact zero_ne_one this

variable {H : Type} [AddCommGroup H]

def note (g : H) (k : Phases H) : ℂ := melody (evaluate g k)

theorem note_continuous (g : H) : Continuous (note g) := by
  have C : Continuous (fun x : UnitAddCircle ↦ melody x) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact C.comp (evaluate_continuous g)

theorem note_mul (g : H) (k l : Phases H) : note g (k+l) = note g k * note g l := by
  rw [note,map_add,AddChar.map_add_eq_mul]
  rfl

theorem note_add (g h : H) (k : Phases H) : note (g+h) k = note g k * note h k := by
  change melody (readChar k (g+h)) = _
  rw [map_add,AddChar.map_add_eq_mul]
  rfl

@[simp] theorem note_zero (k : Phases H) : note 0 k = 1 := by
  change melody (readChar k 0) = _
  simp

@[simp] theorem note_norm (g : H) (k : Phases H) : ‖note g k‖ = 1 := by
  change ‖(AddCircle.toCircle (evaluate g k) : ℂ)‖ = 1
  exact Circle.norm_coe _

theorem note_cancel (g : H) (k : Phases H) : note g k * note (-g) k = 1 := by
  rw [← note_add,add_neg_cancel,note_zero]

end Erdos197.Limits

end

/-! ## Flow Eigen -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]

theorem note_flow (g : H) (v : ℝ) : note g (flow v) = tone (speed g * v) :=
  melody_coe _

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {f : Phases H → ℂ} {a : ℝ}

def Along (μ : Measure (Phases H)) (f : Phases H → ℂ) (a : ℝ) : Prop :=
  ∀ v : ℝ, ∀ᵐ k ∂μ, f (k + flow v) = tone (a*v) * f k

omit [IsProbabilityMeasure μ] in
theorem Along.spectral (eig : Along μ f a) {g : H}
    (ne : (∫ k, f k * note g k ∂μ) ≠ 0) : a + speed g = 0 := by
  apply speed_unique
  intro v
  have eq : (∫ k, f (flow v+k) * note g (flow v+k) ∂μ) =
      tone ((a+speed g)*v) * (∫ k, f k * note g k ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [eig v] with k hk
    rw [add_comm (flow v),hk,note_mul,note_flow,add_mul,tone_add]
    ring
  have e := integral_add_left_eq_self (μ := μ) (fun k ↦ f k * note g k) (flow v)
  have z := eq.symm.trans e
  rw [zero_mul,show tone 0 = 1 by simp [tone]]
  exact mul_right_cancel₀ ne (z.trans (one_mul _).symm)

omit [BorelSpace (Phases H)] [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] in
theorem Along.modulate (eig : Along μ f a) (g : H) :
    Along μ (fun k ↦ f k * note g k) (a+speed g) := by
  intro v
  filter_upwards [eig v] with k hk
  rw [hk,note_mul,note_flow,add_mul,tone_add]
  ring

end Erdos197.Limits

end

/-! ## Detect Test -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [T2Space X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} {M : ℝ}

omit [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [T2Space X] [IsProbabilityMeasure μ] in
theorem test_err (i : Integrable f μ) (bd : ∀ᵐ x ∂μ, ‖f x‖ ≤ M)
    {g h : X → ℂ} (ig : Integrable g μ) (ih : Integrable h μ)
    (z : (∫ x, f x * h x ∂μ) = 0) :
    ‖∫ x, f x * g x ∂μ‖ ≤ M * ∫ x, ‖g x - h x‖ ∂μ := by
  have e : (∫ x, f x * g x ∂μ) = ∫ x, f x * (g x-h x) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub (ig.bdd_mul i.aestronglyMeasurable bd)
      (ih.bdd_mul i.aestronglyMeasurable bd),z,sub_zero]
  rw [e,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((ig.sub ih).norm.const_mul M)
  filter_upwards [bd] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem detect_test [μ.WeaklyRegular] (i : Integrable f μ)
    (bd : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) (cp : 0 < M)
    (z : ∀ h : C(X, ℂ), (∫ x, f x * h x ∂μ) = 0) : f =ᵐ[μ] 0 := by
  apply i.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s ms _
  let g := s.indicator (fun _ ↦ (1:ℂ))
  have ig : Integrable g μ := (integrable_const _).indicator ms
  have eq : (∫ x in s, f x ∂μ) = ∫ x, f x * g x ∂μ := by
    rw [← integral_indicator ms]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ s <;> simp [g,hx]
  rw [eq,← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  by_contra! pos
  let ε := ‖∫ x, f x * g x ∂μ‖ / 2
  have ep : 0 < ε := half_pos pos
  obtain ⟨G,close,intG⟩ := ig.exists_boundedContinuous_integral_sub_le (div_pos ep cp)
  have le := (test_err i bd ig intG (z ⟨G,G.continuous⟩)).trans
    (mul_le_mul_of_nonneg_left close cp.le)
  rw [mul_div_cancel₀ _ cp.ne'] at le
  unfold ε at le
  linarith

end Erdos197.Limits

end

/-! ## Detect Note -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ]
    {f : Phases H → ℂ} {M : ℝ}

theorem detect_note [μ.WeaklyRegular] (i : Integrable f μ)
    (bd : ∀ᵐ k ∂μ, ‖f k‖ ≤ M) (mp : 0 < M)
    (z : ∀ g, (∫ k, f k * note g k ∂μ) = 0) : f =ᵐ[μ] 0 := by
  have int {V : Phases H → ℂ} (c : Continuous V) : Integrable V μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ip (P : C(Fiber H, ℂ)) : Integrable (fun k ↦ P (0,k)) μ :=
    int (P.continuous.comp (continuous_const.prodMk continuous_id))
  have poly (P : C(Fiber H, ℂ)) (h : Trig P) : (∫ k, f k * P (0,k) ∂μ) = 0 := by
    induction h with
    | atom a g =>
      have e (k : Phases H) : wave a g (0,k) = note g k := by
        change melody (evaluate a (0 : Residues) + evaluate g k) = _
        rw [map_zero,zero_add]
        rfl
      simp only [e,z]
    | @plus P Q _ _ u v =>
      simp only [ContinuousMap.add_apply,mul_add,
        integral_add ((ip P).bdd_mul i.aestronglyMeasurable bd)
          ((ip Q).bdd_mul i.aestronglyMeasurable bd),u,v,zero_add]
    | @scale a P _ u =>
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm (f _) a,
        integral_const_mul,u,mul_zero]
  apply detect_test i bd mp
  intro F
  let G : C(Fiber H, ℂ) := ⟨fun p ↦ F p.2,F.continuous.comp continuous_snd⟩
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  by_contra! pos
  let ε := ‖∫ k, f k * F k ∂μ‖ / 2
  have ep : 0 < ε := half_pos pos
  obtain ⟨P,hP,close⟩ := Metric.mem_closure_iff.mp (trig_dense G) (ε/M) (div_pos ep mp)
  have approx : (∫ k, ‖F k - P (0,k)‖ ∂μ) ≤ ε/M := by
    have dist (k : Phases H) : ‖F k - P (0,k)‖ ≤ ε/M :=
      (G-P).norm_coe_le_norm (0,k) |>.trans (by rw [dist_eq_norm] at close; exact close.le)
    exact (integral_mono ((int F.continuous).sub (ip P)).norm
      (integrable_const _) dist).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  have le := (test_err i bd (int F.continuous) (ip P) (poly P hP)).trans
    (mul_le_mul_of_nonneg_left approx mp.le)
  rw [mul_div_cancel₀ _ mp.ne'] at le
  unfold ε at le
  linarith

end Erdos197.Limits

end

/-! ## Flow Invariant -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.WeaklyRegular]
    {f : Phases H → ℂ} {M a : ℝ}

theorem flow_invariant (i : Integrable f μ) (bd : ∀ᵐ k ∂μ, ‖f k‖ ≤ M) (mp : 0 < M)
    (h : ∀ v : ℝ, ∀ᵐ k ∂μ, f (k + flow v) = f k) :
    ∀ᵐ k ∂μ, f k = ∫ t, f t ∂μ := by
  let c := ∫ t, f t ∂μ
  let F := fun k ↦ f k - c
  have iF : Integrable F μ := i.sub (integrable_const _)
  have bF : ∀ᵐ k ∂μ, ‖F k‖ ≤ M+‖c‖ := bd.mono fun k hk ↦
    (norm_sub_le _ _).trans (add_le_add hk le_rfl)
  have eig : Along μ F 0 := by
    intro v
    filter_upwards [h v] with k hk
    simp [F,hk,tone]
  have ze : ∀ g, (∫ k, F k * note g k ∂μ) = 0 := by
    intro g
    by_contra ne
    have eq := eig.spectral ne
    rw [zero_add] at eq
    have e : g = 0 := speed_injective (eq.trans (map_zero _).symm)
    apply ne
    simp only [e,note_zero,mul_one,F]
    rw [integral_sub i (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self c
  filter_upwards [detect_note iF bF (by positivity) ze] with k hk
  exact sub_eq_zero.mp (show f k - c = 0 from hk)

theorem Along.unique (h : Along μ f a) (i : Integrable f μ)
    (bd : ∀ᵐ k ∂μ, ‖f k‖ ≤ M) (mp : 0 < M) (ne : ¬ f =ᵐ[μ] 0) :
    ∃ g : H, ∃ c : ℂ, speed g = a ∧ c ≠ 0 ∧ ∀ᵐ k ∂μ, f k = c * note g k := by
  obtain ⟨g,hg⟩ : ∃ g, (∫ k, f k * note g k ∂μ) ≠ 0 := by
    by_contra! zero
    exact ne (detect_note i bd mp zero)
  have t := h.spectral hg
  have hz := h.modulate g
  rw [t] at hz
  let G := fun k ↦ f k * note g k
  have mg : AEStronglyMeasurable (note g) μ := (note_continuous g).aestronglyMeasurable
  have ig : Integrable G μ := i.mul_bdd mg (c := 1) (by simp)
  have bg : ∀ᵐ k ∂μ, ‖G k‖ ≤ M := by simpa [G,norm_mul] using bd
  have inv (v : ℝ) : ∀ᵐ k ∂μ, G (k + flow v) = G k := by
    simpa [G,tone] using hz v
  refine ⟨-g,∫ k, G k ∂μ,by rw [map_neg]; linarith,hg,?_⟩
  filter_upwards [flow_invariant ig bg mp inv] with k hk
  rw [← hk]
  unfold G
  rw [mul_assoc,note_cancel,mul_one]

end Erdos197.Limits

end

/-! ## Flow Event -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.WeaklyRegular]

theorem flow_event {A : Set (Phases H)} (ma : MeasurableSet A)
    (comp : ∀ v : ℝ, let B := (fun k ↦ k + flow v) ⁻¹' A; B ⊆ A ∨ A ⊆ B)
    (pos : μ A ≠ 0) : ∀ᵐ k ∂μ, k ∈ A := by
  let F := A.indicator (fun _ ↦ (1:ℂ))
  have i : Integrable F μ := (integrable_const _).indicator ma
  have bd : ∀ᵐ k ∂μ, ‖F k‖ ≤ 1 :=
    Eventually.of_forall fun k ↦ by by_cases h : k ∈ A <;> simp [F,h]
  have inv (v : ℝ) : ∀ᵐ k ∂μ, F (k + flow v) = F k := by
    let B := (fun k ↦ k + flow v) ⁻¹' A
    have pres := measurePreserving_add_right μ (flow (H := H) v)
    have mb : MeasurableSet B := pres.measurable ma
    have e : μ B = μ A := pres.measure_preimage ma.nullMeasurableSet
    have eq : B =ᵐ[μ] A := by
      rcases comp v with sub|sub
      · exact ae_eq_of_subset_of_measure_ge sub e.ge mb.nullMeasurableSet (measure_ne_top _ _)
      exact (ae_eq_of_subset_of_measure_ge sub e.le ma.nullMeasurableSet (measure_ne_top _ _)).symm
    filter_upwards [eq] with k hk
    have h : k+flow v ∈ A ↔ k ∈ A := Iff.of_eq hk
    by_cases a : k ∈ A <;> simp [F,h,a]
  have constant := flow_invariant i bd zero_lt_one inv
  obtain ⟨x,hx,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (ae_restrict_of_ae constant)
  filter_upwards [constant] with y hy
  by_contra ne
  have g := hy.trans e.symm
  simp [F,hx,ne] at g

end Erdos197.Limits

end

/-! ## Flow Rays -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.WeaklyRegular]
    {A : Set (Phases H)}

theorem flow_after (ma : MeasurableSet A) (pos : μ A ≠ 0) (b : ℝ) :
    ∀ᵐ k ∂μ, k ∈ hits A (Set.Ioi b) := by
  apply flow_event (hits_meas ma measurableSet_Ioi) _
    (hits_pos ma measurableSet_Ioi pos (isOpen_Ioi.measure_pos volume Set.nonempty_Ioi).ne')
  intro v
  dsimp only
  rw [translate_hits ma measurableSet_Ioi]
  rcases le_total 0 v with pv | nv
  · left
    apply hits_mono
    change ∀ ⦃x : ℝ⦄, b < x - v → b < x
    intro x h
    linarith
  right
  apply hits_mono
  change ∀ ⦃x : ℝ⦄, b < x → b < x - v
  intro x h
  linarith

theorem flow_before (ma : MeasurableSet A) (pos : μ A ≠ 0) (b : ℝ) :
    ∀ᵐ k ∂μ, k ∈ hits A (Set.Iio b) := by
  apply flow_event (hits_meas ma measurableSet_Iio) _
    (hits_pos ma measurableSet_Iio pos (isOpen_Iio.measure_pos volume Set.nonempty_Iio).ne')
  intro v
  dsimp only
  rw [translate_hits ma measurableSet_Iio]
  rcases le_total 0 v with pv | nv
  · right
    apply hits_mono
    change ∀ ⦃x : ℝ⦄, x < b → x - v < b
    intro x h
    linarith
  left
  apply hits_mono
  change ∀ ⦃x : ℝ⦄, x - v < b → x < b
  intro x h
  linarith

theorem flow_rays (ma : MeasurableSet A) (pos : μ A ≠ 0) :
    ∀ᵐ k ∂μ, ∀ b : ℝ, k ∈ hits A (Set.Ioi b) ∧ k ∈ hits A (Set.Iio b) := by
  have f (n : ℕ) := (flow_after ma pos n).and (flow_before ma pos (-n : ℝ))
  filter_upwards [ae_all_iff.mpr f] with k hk
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt |b|
  rw [abs_lt] at hn
  exact ⟨hits_mono _ (Set.Ioi_subset_Ioi hn.2.le) (hk n).1,
    hits_mono _ (Set.Iio_subset_Iio hn.1.le) (hk n).2⟩

end Erdos197.Limits

end

/-! ## Varied -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

def Varies {X : Type} [MeasurableSpace X] (μ : Measure X) (A : Set X) (R : X → ℝ) : Prop :=
  ¬ ∃ r, ∀ᵐ x ∂μ, x ∈ A → R x = r

theorem Varies.cut {X : Type} [MeasurableSpace X]
    {μ : Measure X} {A : Set X} {R : X → ℝ} (h : Varies μ A R) :
    ∃ q : ℚ, μ {x | x ∈ A ∧ R x < q} ≠ 0 ∧ μ {x | x ∈ A ∧ (q:ℝ) ≤ R x} ≠ 0 := by
  by_contra fail
  let Good := fun x ↦ ∀ q : ℚ, x ∈ A →
    (μ {y | y ∈ A ∧ R y < q} = 0 → (q:ℝ) ≤ R x) ∧
    (μ {y | y ∈ A ∧ (q:ℝ) ≤ R y} = 0 → R x < q)
  have good : ∀ᵐ x ∂μ, Good x := by
    apply ae_all_iff.mpr
    intro q
    have l : ∀ᵐ x ∂μ, x ∈ A → μ {y | y ∈ A ∧ R y < q} = 0 → (q:ℝ) ≤ R x := by
      by_cases z : μ {y | y ∈ A ∧ R y < q} = 0
      · simp only [ae_iff,z,true_implies,not_forall,exists_prop,not_le]
      exact Eventually.of_forall fun _ _ b ↦ (z b).elim
    have u : ∀ᵐ x ∂μ, x ∈ A → μ {y | y ∈ A ∧ (q:ℝ) ≤ R y} = 0 → R x < q := by
      by_cases z : μ {y | y ∈ A ∧ (q:ℝ) ≤ R y} = 0
      · simp only [ae_iff,z,true_implies,not_forall,exists_prop,not_lt]
      exact Eventually.of_forall fun _ _ b ↦ (z b).elim
    exact (l.and u).mono fun _ a hx ↦ ⟨a.1 hx,a.2 hx⟩
  have le (x y : X) (ax : x ∈ A) (ay : y ∈ A) (gx : Good x) (gy : Good y) : R y ≤ R x := by
    by_contra! lt
    obtain ⟨q,p,t⟩ := exists_rat_btwn lt
    exact fail ⟨q,fun z ↦ p.not_ge ((gx q ax).1 z),fun z ↦ t.not_gt ((gy q ay).2 z)⟩
  apply h
  by_cases a : ∃ x ∈ A, Good x
  · obtain ⟨x,hx,gx⟩ := a
    exact ⟨R x,good.mono fun y gy hy ↦ le_antisymm (le x y hx hy gx gy) (le y x hy hx gy gx)⟩
  exact ⟨0,good.mono fun y gy hy ↦ (a ⟨y,hy,gy⟩).elim⟩

def Line.Returns (E : Set ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ b r : ℝ, volume {x | b < x ∧ x ∈ E ∧ R x ≠ r} ≠ 0 ∧
    volume {x | x < b ∧ x ∈ E ∧ R x ≠ r} ≠ 0

end Erdos197.Limits

end

/-! ## Line Regular -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter
open scoped ENNReal

structure RegularLine (E : Set ℝ) (R : ℝ → ℝ) : Prop extends Ordered E R where
  fixed : ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ E, y ∈ band x r → R y = R x
  left : ∀ x ∈ E, ∀ y < x, volume (E ∩ Set.Ioo y x) ≠ 0
  right : ∀ x ∈ E, ∀ y > x, volume (E ∩ Set.Ioo x y) ≠ 0
  returns : Returns E R

variable {E : Set ℝ} {R : ℝ → ℝ}

theorem DenseAt.portion {x r : ℝ} (hd : DenseAt E x r) (hr : 0 < r) {I : Set ℝ}
    (inc : I ⊆ band x (16*r)) (mass : volume.real I = r) : volume (E ∩ I) ≠ 0 := by
  intro eq
  have s : I ⊆ (band x (16*r) \ E) ∪ (E ∩ I) := by
    intro y hy
    by_cases e : y ∈ E
    · exact .inr ⟨e,hy⟩
    exact .inl ⟨inc hy,e⟩
  have f : volume (band x (16*r) \ E) ≠ ∞ :=
    measure_ne_top_of_subset Set.sdiff_subset (band_fin x (16*r))
  have le := (measureReal_mono s (measure_union_ne_top f (eq.trans_ne ENNReal.zero_ne_top))).trans
    (measureReal_union_le _ _)
  rw [mass,(measureReal_eq_zero_iff (eq.trans_ne ENNReal.zero_ne_top)).mpr eq] at le
  unfold DenseAt at hd
  linarith

theorem core_sides (m : MeasurableSet E) {x d : ℝ} (hx : x ∈ core E) (p : 0 < d) :
    volume (core E ∩ Set.Ioo (x-d) x) ≠ 0 ∧ volume (core E ∩ Set.Ioo x (x+d)) ≠ 0 := by
  obtain ⟨r,hr,lt,hd⟩ := small_core hx p
  have ne (J I : Set ℝ) (s : I ⊆ J) (b : I ⊆ band x (16*r)) (e : volume.real I = r) :
      volume (core E ∩ J) ≠ 0 := by
    have h : (core E ∩ J : Set ℝ) =ᵐ[volume] (E ∩ J : Set ℝ) := by
      filter_upwards [core_ae m] with y hy
      exact propext (and_congr_left fun _ ↦ Iff.of_eq hy)
    rw [measure_congr h]
    exact fun z ↦ hd.portion hr b e (measure_mono_null
      (Set.inter_subset_inter (Set.Subset.refl _) s) z)
  constructor
  · refine ne _ (Set.Ioo (x-r) x) ?_ ?_ ?_
    · exact Set.Ioo_subset_Ioo (by linarith) le_rfl
    · exact Set.Ioo_subset_Ioo (by linarith) (by linarith)
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  refine ne _ (Set.Ioo x (x+r)) ?_ ?_ ?_
  · exact Set.Ioo_subset_Ioo le_rfl (by linarith)
  · exact Set.Ioo_subset_Ioo (by linarith) (by linarith)
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  ring

theorem Ordered.regular (ord : Ordered E R) (m : MeasurableSet (core E))
    (recurs : Returns E R) : RegularLine (core E) R := by
  refine ⟨⟨m,ord.rank,fun x hx z hz y hy ↦ ord.extreme x hx.1 z hz.1 y hy.1⟩,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,_,hd⟩ := small_core hx zero_lt_one
    exact ⟨r,hr,fun y hy v ↦ ord.uniform hr hd y ⟨v,hy.1⟩ x
      ⟨mem_band.mpr (by simpa using hr),hx.1⟩⟩
  · intro x hx y hy
    simpa using (core_sides ord.meas hx (sub_pos.mpr hy)).1
  · intro x hx y hy
    simpa using (core_sides ord.meas hx (sub_pos.mpr hy)).2
  intro b r
  have e (P : ℝ → Prop) :
      volume {x | P x ∧ x ∈ core E ∧ R x ≠ r} = volume {x | P x ∧ x ∈ E ∧ R x ≠ r} := by
    apply measure_congr
    filter_upwards [core_ae ord.meas] with x h
    exact propext (and_congr_right fun _ ↦ and_congr_left fun _ ↦ Iff.of_eq h)
  rw [e,e]
  exact recurs b r

end Erdos197.Limits.Line

end

/-! ## Line Fold -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter
open scoped ENNReal

def half (a : ℝ) (E : Set ℝ) := (fun x ↦ x+x-a) ⁻¹' E

theorem mhalf {E : Set ℝ} (m : MeasurableSet E) (a : ℝ) : MeasurableSet (half a E) :=
  ((measurable_id.add measurable_id).sub measurable_const) m

theorem double_map_real (a : ℝ) :
    (volume : Measure ℝ).map (fun x ↦ x+x-a) = (2:ℝ≥0∞)⁻¹ • volume := by
  have e : (fun x : ℝ ↦ x+x-a) = (· - a) ∘ (fun x ↦ 2*x) := by
    ext x
    simp [two_mul]
  rw [e,← Measure.map_map (measurePreserving_sub_right volume a).measurable
    (measurable_const_mul _),Real.map_volume_mul_left (by norm_num : (2:ℝ) ≠ 0),
    Measure.map_smul,(measurePreserving_sub_right volume a).map_eq]
  rw [abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

theorem half_vol {E : Set ℝ} (m : MeasurableSet E) (a : ℝ) :
    volume (half a E) = (2:ℝ≥0∞)⁻¹ * volume E := by
  rw [half,← Measure.map_apply (by fun_prop) m,double_map_real,Measure.smul_apply,smul_eq_mul]

theorem half_mass {E : Set ℝ} (m : MeasurableSet E) (a : ℝ) :
    volume.real (half a E) = volume.real E / 2 := by
  rw [Measure.real,half_vol m,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    Measure.real]
  ring

theorem half_bound (a : ℝ) :
    (volume : Measure ℝ).map (fun x ↦ x+x-a) ≤ volume := by
  rw [double_map_real]
  intro E
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left' (ENNReal.inv_le_one.mpr (by norm_num))

theorem Ordered.half_null {A : Set ℝ} {R : ℝ → ℝ} (ord : Ordered A R)
    {E : Set ℝ} (m : MeasurableSet E) (f : volume E ≠ ∞)
    (sub : E ⊆ A) {r : ℝ} (fixed : ∀ x ∈ E, R x = r)
    {a : ℝ} (lim : a ∈ closure {x | x ∈ A ∧ R x ≠ r}) :
    volume (E ∩ half a E) = 0 := by
  apply closed_offsets (A := E) m f half_bound _ lim
  intro x hx
  have none : {z | z ∈ E ∧ z+z-x ∈ E} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    have e := ord.extreme _ (sub hz.2) z (sub hz.1) x hx.1 (by ring)
    rw [fixed _ hz.2,fixed _ hz.1] at e
    exact hx.2 e.unique
  rw [none,measure_empty]

end Erdos197.Limits.Line

end

/-! ## Line Trim -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter
open scoped ENNReal

def trim (l u a b : ℝ) := Set.Ioo ((l+a)/2) ((u+b)/2)
def tiles (E : Set ℝ) (l u : ℝ) := E ∪ (half l E ∪ half u E)

structure Fold (E : Set ℝ) (l u a b : ℝ) : Prop where
  meas : MeasurableSet E
  lo : l ≤ a
  pos : a < b
  hi : b ≤ u
  sub : E ⊆ Set.Ioo a b
  left : volume (E ∩ half l E) = 0
  right : volume (E ∩ half u E) = 0

variable {E : Set ℝ} {l u a b : ℝ} (h : Fold E l u a b)

namespace Fold
include h

theorem inside : tiles E l u ⊆ trim l u a b := by
  have lo := h.lo
  have hi := h.hi
  have pos := h.pos
  rintro z (v|v|v)
  · obtain ⟨p,q⟩ := h.sub v
    exact ⟨by linarith,by linarith⟩
  · obtain ⟨p,q⟩ := h.sub (show z+z-l ∈ E from v)
    exact ⟨by linarith,by linarith⟩
  obtain ⟨p,q⟩ := h.sub (show z+z-u ∈ E from v)
  exact ⟨by linarith,by linarith⟩

theorem apart : Disjoint (half l E) (half u E) := by
  refine Set.disjoint_left.mpr fun z x y ↦ ?_
  have p := (h.sub (show z+z-l ∈ E from x)).2
  have q := (h.sub (show z+z-u ∈ E from y)).1
  linarith [h.lo,h.hi]

theorem size : volume.real (tiles E l u) = 2*volume.real E := by
  have f : volume E ≠ ∞ := by
    apply measure_ne_top_of_subset h.sub
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have fh (x : ℝ) : volume (half x E) ≠ ∞ := by
    rw [half_vol h.meas]
    finiteness
  have d : AEDisjoint volume E (half l E ∪ half u E) := by
    change volume (E ∩ (half l E ∪ half u E)) = 0
    rw [Set.inter_union_distrib_left]
    exact measure_union_null h.left h.right
  rw [tiles,measureReal_union₀ ((mhalf h.meas l).union (mhalf h.meas u)).nullMeasurableSet
    d f (measure_union_ne_top (fh l) (fh u)),
    measureReal_union h.apart (mhalf h.meas u) (fh l) (fh u),half_mass h.meas,half_mass h.meas]
  ring

theorem bound : 2*volume.real E ≤ volume.real (trim l u a b) := by
  rw [← h.size]
  refine measureReal_mono h.inside ?_
  rw [trim,Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

theorem fill (eq : 2*volume.real E = volume.real (trim l u a b)) :
    tiles E l u =ᵐ[volume] trim l u a b := by
  have fin : volume (trim l u a b) ≠ ∞ := by
    rw [trim,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have mt : MeasurableSet (tiles E l u) :=
    h.meas.union ((mhalf h.meas l).union (mhalf h.meas u))
  apply ae_eq_of_subset_of_measure_ge h.inside _ mt.nullMeasurableSet fin
  have e := congrArg ENNReal.ofReal (h.size.trans eq)
  rw [ofReal_measureReal (measure_ne_top_of_subset h.inside fin),ofReal_measureReal fin] at e
  exact e.ge

end Fold
end Erdos197.Limits.Line

end

/-! ## Plateau -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter

def part (E : Set ℝ) (l u : ℝ) := E ∩ Set.Ioo l u
def leftEdge (E : Set ℝ) (l u : ℝ) := sInf (part E l u)
def rightEdge (E : Set ℝ) (l u : ℝ) := sSup (part E l u)
def inner (E : Set ℝ) (l u : ℝ) := trim l u (leftEdge E l u) (rightEdge E l u)

def rivals (E : Set ℝ) (R : ℝ → ℝ) (r : ℝ) := {x | x ∈ E ∧ R x ≠ r}
def prior (E : Set ℝ) (R : ℝ → ℝ) (x : ℝ) := Set.Iio x ∩ rivals E R (R x)
def later (E : Set ℝ) (R : ℝ → ℝ) (x : ℝ) := Set.Ioi x ∩ rivals E R (R x)
def start (E : Set ℝ) (R : ℝ → ℝ) (x : ℝ) := sSup (prior E R x)
def stop (E : Set ℝ) (R : ℝ → ℝ) (x : ℝ) := sInf (later E R x)

structure Plateau (E : Set ℝ) (R : ℝ → ℝ) (r l u : ℝ) : Prop where
  occurs : (part E l u).Nonempty
  fixed : ∀ x ∈ part E l u, R x = r
  left : l ∈ closure (rivals E R r)
  right : u ∈ closure (rivals E R r)

variable {E : Set ℝ} {R : ℝ → ℝ} {r l u x : ℝ}

theorem RegularLine.bounds (h : RegularLine E R) (hx : x ∈ E) :
    start E R x < x ∧ x < stop E R x ∧ Plateau E R (R x) (start E R x) (stop E R x) := by
  have la : (prior E R x).Nonempty := nonempty_of_measure_ne_zero (h.returns x (R x)).2
  have ra : (later E R x).Nonempty := nonempty_of_measure_ne_zero (h.returns x (R x)).1
  obtain ⟨d,p,a⟩ := h.fixed x hx
  have b : x-d ∈ upperBounds (prior E R x) := by
    intro y hy
    exact le_of_not_gt fun lt ↦ hy.2.2 (a y hy.2.1 ⟨lt,lt_trans hy.1 (by linarith)⟩)
  have c : x+d ∈ lowerBounds (later E R x) := by
    intro y hy
    exact le_of_not_gt fun lt ↦ hy.2.2 (a y hy.2.1 ⟨lt_trans (by linarith) hy.1,lt⟩)
  have lb : BddAbove (prior E R x) := ⟨_,b⟩
  have rb : BddBelow (later E R x) := ⟨_,c⟩
  have l : start E R x < x := (csSup_le la b).trans_lt (by linarith)
  have g : x < stop E R x := (lt_add_of_pos_right x p).trans_le (le_csInf ra c)
  refine ⟨l,g,⟨x,hx,l,g⟩,?_,closure_mono Set.inter_subset_right (csSup_mem_closure la lb),
    closure_mono Set.inter_subset_right (csInf_mem_closure ra rb)⟩
  intro y hy
  rcases lt_trichotomy y x with eq|eq|eq
  · by_contra ne
    exact hy.2.1.not_ge (le_csSup lb ⟨eq,hy.1,ne⟩)
  · rw [eq]
  by_contra ne
  exact hy.2.2.not_ge (csInf_le rb ⟨eq,hy.1,ne⟩)

end Erdos197.Limits.Line

end

/-! ## Part Edges -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter
open scoped ENNReal

variable {E : Set ℝ} {R : ℝ → ℝ} {r l u x : ℝ}

theorem part_lb (E : Set ℝ) (l u : ℝ) : BddBelow (part E l u) :=
  ⟨l,fun _ h ↦ h.2.1.le⟩

theorem part_ub (E : Set ℝ) (l u : ℝ) : BddAbove (part E l u) :=
  ⟨u,fun _ h ↦ h.2.2.le⟩

namespace Plateau
variable (h : Plateau E R r l u)
include h

theorem left_le : l ≤ leftEdge E l u := le_csInf h.occurs fun _ v ↦ v.2.1.le

theorem right_le : rightEdge E l u ≤ u := csSup_le h.occurs fun _ v ↦ v.2.2.le

theorem length : l < u := by
  obtain ⟨x,_,a,b⟩ := h.occurs
  exact a.trans b

theorem inner_sub : inner E l u ⊆ Set.Ioo l u := by
  intro x hx
  exact ⟨by linarith [hx.1,h.left_le],by linarith [hx.2,h.right_le]⟩

theorem pos (g : RegularLine E R) : volume (part E l u) ≠ 0 := by
  obtain ⟨x,hx,p,q⟩ := h.occurs
  exact fun z ↦ g.left x hx l p (measure_mono_null
    (Set.inter_subset_inter (Set.Subset.refl _) (Set.Ioo_subset_Ioo le_rfl q.le)) z)

omit h in
theorem between (g : RegularLine E R) :
    part E l u ⊆ Set.Ioo (leftEdge E l u) (rightEdge E l u) := by
  rintro t ⟨ht,p,q⟩
  obtain ⟨x,hx,a,b⟩ := nonempty_of_measure_ne_zero (g.left t ht l p)
  obtain ⟨y,hy,c,d⟩ := nonempty_of_measure_ne_zero (g.right t ht u q)
  exact ⟨(csInf_le (part_lb E l u) ⟨hx,a,b.trans q⟩).trans_lt b,
    c.trans_le (le_csSup (part_ub E l u) ⟨hy,p.trans c,d⟩)⟩

theorem fold (g : RegularLine E R) :
    Fold (part E l u) l u (leftEdge E l u) (rightEdge E l u) := by
  have m : MeasurableSet (part E l u) := g.meas.inter measurableSet_Ioo
  have f : volume (part E l u) ≠ ∞ := by
    apply measure_ne_top_of_subset Set.inter_subset_right
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  obtain ⟨y,hy⟩ := h.occurs
  have b := between g hy
  exact ⟨m,h.left_le,b.1.trans b.2,h.right_le,between g,
    g.toOrdered.half_null m f Set.inter_subset_left h.fixed h.left,
    g.toOrdered.half_null m f Set.inter_subset_left h.fixed h.right⟩

theorem inner_bound (g : RegularLine E R) : 2*volume.real (part E l u) ≤ volume.real (inner E l u) :=
  (h.fold g).bound

theorem inner_pos (g : RegularLine E R) : 0 < volume.real (inner E l u) := by
  have f : volume (part E l u) ≠ ∞ := by
    apply measure_ne_top_of_subset Set.inter_subset_right
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact lt_of_lt_of_le (mul_pos (by norm_num) (ENNReal.toReal_pos (h.pos g) f)) (h.inner_bound g)

end Plateau
end Erdos197.Limits.Line

end

/-! ## Part Unique -/

noncomputable section
namespace Erdos197.Limits.Line.Plateau

variable {E : Set ℝ} {R : ℝ → ℝ} {r s l u L U x : ℝ} (h : Plateau E R r l u)
include h

theorem outside {y : ℝ} (hy : y ∈ closure (rivals E R r)) : y ∉ Set.Ioo l u := by
  intro iy
  obtain ⟨z,iz,hz,ne⟩ := mem_closure_iff_nhds.mp hy _ (isOpen_Ioo.mem_nhds iy)
  exact ne (h.fixed z ⟨hz,iz⟩)

theorem same (g : Plateau E R r L U) (a : x ∈ Set.Ioo l u) (b : x ∈ Set.Ioo L U) :
    l = L ∧ u = U := by
  have p := h.outside g.left
  have q := g.outside h.left
  have v := h.outside g.right
  have w := g.outside h.right
  exact ⟨le_antisymm (le_of_not_gt fun t ↦ q ⟨t,a.1.trans b.2⟩)
    (le_of_not_gt fun t ↦ p ⟨t,b.1.trans a.2⟩),
    le_antisymm (le_of_not_gt fun t ↦ v ⟨a.1.trans b.2,t⟩)
      (le_of_not_gt fun t ↦ w ⟨b.1.trans a.2,t⟩)⟩

theorem separate (g : Plateau E R s L U) (ne : r ≠ s) (ord : l ≤ L) :
    u ≤ leftEdge E L U ∧ rightEdge E l u ≤ L := by
  have upper (y) (hy : y ∈ part E L U) : u ≤ y := by
    by_contra! lt
    exact ne ((h.fixed y ⟨hy.1,ord.trans_lt hy.2.1,lt⟩).symm.trans (g.fixed y hy))
  refine ⟨le_csInf g.occurs upper,csSup_le h.occurs ?_⟩
  obtain ⟨z,hz⟩ := g.occurs
  intro y hy
  by_contra! lt
  have t := hy.2.2.trans_le (upper z hz)
  exact ne ((h.fixed y hy).symm.trans (g.fixed y ⟨hy.1,lt,t.trans hz.2.2⟩))

theorem unique (g : Plateau E R s L U) (a : x ∈ inner E l u) (b : x ∈ inner E L U) :
    l = L ∧ u = U := by
  by_cases e : r = s
  · subst s
    exact h.same g (h.inner_sub a) (g.inner_sub b)
  exfalso
  rcases le_total l L with c | c
  · obtain ⟨p,q⟩ := h.separate g e c
    linarith [a.2,b.1]
  obtain ⟨p,q⟩ := g.separate h (Ne.symm e) c
  linarith [a.1,b.2]

end Erdos197.Limits.Line.Plateau

end

/-! ## Measure Edges -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory

def Thick (S : Set ℝ) := ∀ x ∈ S, ∀ I : Set ℝ, IsOpen I → x ∈ I → volume (S ∩ I) ≠ 0

theorem Thick.open_inter {S I : Set ℝ} (h : Thick S) (op : IsOpen I) :
    Thick (I ∩ S) := by
  intro x hx J oj j z
  apply h x hx.2 (I ∩ J) (op.inter oj) ⟨hx.1,j⟩
  have sub : S ∩ (I ∩ J) ⊆ (I ∩ S) ∩ J := fun _ p ↦ ⟨⟨p.2.1,p.1⟩,p.2.2⟩
  exact measure_mono_null sub z

theorem Thick.exists_iff {S I : Set ℝ} (h : Thick S) (op : IsOpen I) :
    (∃ x ∈ S, x ∈ I) ↔ volume (S ∩ I) ≠ 0 := by
  constructor
  · rintro ⟨x,hx,i⟩
    exact h x hx I op i
  exact fun e ↦ nonempty_of_measure_ne_zero e

variable {X : Type} [MeasurableSpace X] {F : X → Set ℝ}
    (m : MeasurableSet {p : X × ℝ | p.2 ∈ F p.1}) (t : ∀ k, Thick (F k))
include m t

theorem empty_fibres : MeasurableSet {k | F k = ∅} := by
  have e : {k | F k = ∅} = {k | volume (F k) = 0} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro s
      rw [s,measure_empty]
    intro h
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact t k x hx Set.univ isOpen_univ trivial (by rwa [Set.inter_univ])
  rw [e]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left m) measurable_const

theorem high_edge (b : ∀ k, BddAbove (F k)) : Measurable fun k ↦ sSup (F k) := by
  refine measurable_of_Ioi fun u ↦ ?_
  have e : (fun k ↦ sSup (F k)) ⁻¹' Set.Ioi u =
      ({k | F k = ∅} ∩ {k : X | u < 0}) ∪ {k | volume (F k ∩ Set.Ioi u) ≠ 0} := by
    ext k
    simp only [Set.mem_preimage,Set.mem_Ioi,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq]
    rcases (F k).eq_empty_or_nonempty with z|p
    · simp [z]
    rw [← (t k).exists_iff isOpen_Ioi]
    exact ⟨fun l ↦ .inr (exists_lt_of_lt_csSup p l),fun g ↦ by
      obtain ⟨x,hx,ux⟩ := g.resolve_left fun a ↦ p.ne_empty a.1
      exact lt_of_lt_of_le ux (le_csSup (b k) hx)⟩
  rw [e]
  have c : MeasurableSet {k : X | u < 0} := by by_cases h : u < 0 <;> simp [h]
  exact ((empty_fibres m t).inter c).union (measurableSet_eq_fun
    (measurable_measure_prodMk_left (m.inter (measurable_snd measurableSet_Ioi)))
    measurable_const).compl

theorem low_edge (b : ∀ k, BddBelow (F k)) : Measurable fun k ↦ sInf (F k) := by
  refine measurable_of_Iio fun u ↦ ?_
  have e : (fun k ↦ sInf (F k)) ⁻¹' Set.Iio u =
      ({k | F k = ∅} ∩ {k : X | 0 < u}) ∪ {k | volume (F k ∩ Set.Iio u) ≠ 0} := by
    ext k
    simp only [Set.mem_preimage,Set.mem_Iio,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq]
    rcases (F k).eq_empty_or_nonempty with z|p
    · simp [z]
    rw [← (t k).exists_iff isOpen_Iio]
    exact ⟨fun l ↦ .inr (exists_lt_of_csInf_lt p l),fun g ↦ by
      obtain ⟨x,hx,xu⟩ := g.resolve_left fun a ↦ p.ne_empty a.1
      exact lt_of_le_of_lt (csInf_le (b k) hx) xu⟩
  rw [e]
  have c : MeasurableSet {k : X | 0 < u} := by by_cases h : 0 < u <;> simp [h]
  exact ((empty_fibres m t).inter c).union (measurableSet_eq_fun
    (measurable_measure_prodMk_left (m.inter (measurable_snd measurableSet_Iio)))
    measurable_const).compl

end Erdos197.Limits.Line

end

/-! ## Core Thick -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter

variable {E : Set ℝ} {R : ℝ → ℝ}

theorem core_thick (m : MeasurableSet E) : Thick (core E) := by
  intro x hx I op hxI z
  obtain ⟨d,p,b⟩ := Metric.isOpen_iff.mp op x hxI
  rw [← band_ball] at b
  exact (core_sides m hx p).2 (measure_mono_null
    (Set.inter_subset_inter (Set.Subset.refl _)
      (show Set.Ioo x (x+d) ⊆ I from (Set.Ioo_subset_Ioo
        (show x-d ≤ x by linarith) le_rfl).trans b)) z)

theorem Ordered.thick_rivals (ord : Ordered E R) (r : ℝ) : Thick (rivals (core E) R r) := by
  intro x hx I op xi z
  obtain ⟨d,p,_,hd⟩ := small_core hx.1 zero_lt_one
  have ex : x ∈ band x d := mem_band.mpr (by simpa using p)
  have sub : core E ∩ (I ∩ band x d) ⊆ rivals (core E) R r ∩ I := by
    rintro y ⟨hy,yi,b⟩
    have e := ord.uniform p hd y ⟨b,hy.1⟩ x ⟨ex,hx.1.1⟩
    exact ⟨⟨hy,e.trans_ne hx.2⟩,yi⟩
  exact core_thick ord.meas x hx.1 _ (op.inter isOpen_Ioo) ⟨xi,ex⟩ (measure_mono_null sub z)

theorem Thick.part_thick (h : Thick E) (l u : ℝ) : Thick (part E l u) := by
  rw [part,Set.inter_comm]
  exact h.open_inter isOpen_Ioo

end Erdos197.Limits.Line

end

/-! ## Phase Core -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {A : Set (Phases H)}

def innerPhase (A : Set (Phases H)) := {k | 0 ∈ core (traceSet A k)}

theorem trace_density (ma : MeasurableSet A) (k : Phases H) (t r : ℝ) :
    DenseAt (traceSet A (k + flow t)) 0 r ↔ DenseAt (traceSet A k) t r := by
  have e : band 0 (16*r) \ traceSet A (k + flow t) =
      (t + ·) ⁻¹' (band t (16*r) \ traceSet A k) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_sdiff,mem_band,sub_zero,add_sub_cancel_left,
      traceSet,Set.mem_ofPred_eq,map_add,add_assoc]
  unfold DenseAt Measure.real
  rw [e,(measurePreserving_add_left volume t).measure_preimage
    (show MeasurableSet (band t (16*r) \ traceSet A k) from
      measurableSet_Ioo.diff (trace_meas ma k)).nullMeasurableSet]

theorem trace_inner (ma : MeasurableSet A) (k : Phases H) :
    traceSet (innerPhase A) k = core (traceSet A k) := by
  ext x
  change 0 ∈ core (traceSet A (k + flow x)) ↔ x ∈ core (traceSet A k)
  simp only [core,Set.mem_ofPred_eq,trace_density ma k x]
  simp [traceSet]

theorem inner_meas (ma : MeasurableSet A) : MeasurableSet (innerPhase A) := by
  have d (q : ℚ) : MeasurableSet {k | DenseAt (traceSet A k) 0 q} := by
    have e : MeasurableSet {z : Phases H × ℝ | z.2 ∈ band 0 (16*(q:ℝ)) ∧
        z.2 ∉ traceSet A z.1} := (measurable_snd measurableSet_Ioo).inter (trace_joint ma).compl
    exact measurableSet_le (measurable_measure_prodMk_left (ν := volume) e).ennreal_toReal
      measurable_const
  have a : {k : Phases H | 0 ∈ traceSet A k} = A := by ext; simp [traceSet]
  change MeasurableSet {k | 0 ∈ traceSet A k ∧ ∀ b : ℚ, 0 < (b:ℝ) →
    ∃ q : ℚ, 0 < (q:ℝ) ∧ q < b ∧ DenseAt (traceSet A k) 0 q}
  rw [Set.ofPred_and,a,Set.ofPred_forall]
  refine ma.inter (MeasurableSet.iInter fun b ↦ ?_)
  by_cases hb : 0 < (b:ℝ)
  · simp only [hb,true_implies,Set.ofPred_exists,Set.ofPred_and]
    have c (P : Prop) : MeasurableSet {k : Phases H | P} := by
      by_cases e : P <;> simp [e]
    exact MeasurableSet.iUnion fun q : ℚ ↦ (c (0 < (q:ℝ))).inter ((c (q < b)).inter (d q))
  simp [hb]

end Erdos197.Limits

end

/-! ## Phase Order -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

structure PhaseOrder {H : Type} [AddCommGroup H] [MeasurableSpace (Phases H)]
    (A : Set (Phases H)) (R : Phases H → ℝ) : Prop where
  meas : MeasurableSet A
  rank : Measurable R
  extreme : ∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ A, y = 2 • z - x → Extreme (R x) (R z) (R y)

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {A : Set (Phases H)} {R : Phases H → ℝ}

def lineRank (R : Phases H → ℝ) (k : Phases H) (x : ℝ) := R (k + flow x)

theorem PhaseOrder.trace (h : PhaseOrder A R) (k : Phases H) :
    Line.Ordered (traceSet A k) (lineRank R k) := by
  refine ⟨trace_meas h.meas k,h.rank.comp (continuous_const.add flow_continuous).measurable,?_⟩
  intro x hx z hz y hy ap
  apply h.extreme (k+flow x) hx (k+flow z) hz (k+flow y) hy
  rw [show y = z+z-x by linarith,map_sub,map_add,two_smul]
  abel

theorem PhaseOrder.returns {μ : Measure (Phases H)} [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] [μ.WeaklyRegular] (h : PhaseOrder A R) (non : Varies μ A R) :
    ∀ᵐ k ∂μ, Line.Returns (traceSet A k) (lineRank R k) := by
  obtain ⟨q,l,u⟩ := non.cut
  have ml : MeasurableSet {x | x ∈ A ∧ R x < q} :=
    h.meas.inter (measurableSet_lt h.rank measurable_const)
  have mu : MeasurableSet {x | x ∈ A ∧ (q:ℝ) ≤ R x} :=
    h.meas.inter (measurableSet_le measurable_const h.rank)
  filter_upwards [flow_rays ml l,flow_rays mu u] with k kl ku
  intro b r
  have sub (I : Set ℝ) :
      k ∈ hits {x | x ∈ A ∧ R x < q} I →
      k ∈ hits {x | x ∈ A ∧ (q:ℝ) ≤ R x} I →
      volume {x | x ∈ I ∧ x ∈ traceSet A k ∧ lineRank R k x ≠ r} ≠ 0 := by
    intro hl hu z
    rcases lt_or_ge r (q:ℝ) with a|a
    · apply hu
      apply measure_mono_null _ z
      exact fun t ht ↦ ⟨ht.1,ht.2.1,(a.trans_le ht.2.2).ne'⟩
    apply hl
    apply measure_mono_null _ z
    exact fun t ht ↦ ⟨ht.1,ht.2.1,lt_of_lt_of_le ht.2.2 a |>.ne⟩
  exact ⟨sub (Set.Ioi b) (kl b).1 (ku b).1,sub (Set.Iio b) (kl b).2 (ku b).2⟩

end Erdos197.Limits

end

/-! ## Phase Regular -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {A : Set (Phases H)} {R : Phases H → ℝ}

theorem inner_ae (ma : MeasurableSet A) : innerPhase A =ᵐ[μ] A := by
  have e : ∀ᵐ k ∂μ, ∀ᵐ x : ℝ, x ∈ traceSet A k → x ∈ traceSet (innerPhase A) k := by
    apply Eventually.of_forall
    intro k
    rw [trace_inner ma]
    filter_upwards [core_ae (trace_meas ma k)] with x hx
    exact (Iff.of_eq hx).mpr
  have m : MeasurableSet {p : Phases H × ℝ | p.2 ∈ traceSet A p.1 →
      p.2 ∈ traceSet (innerPhase A) p.1} := by
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact (trace_joint ma).compl.union (trace_joint (inner_meas ma))
  obtain ⟨x,hx⟩ := ((Measure.ae_ae_comm m).mp e).exists
  have pres := measurePreserving_add_right μ (flow (H := H) (-x))
  filter_upwards [pres.quasiMeasurePreserving.ae hx] with k hk
  change k + flow (-x) + flow x ∈ A → k + flow (-x) + flow x ∈ innerPhase A at hk
  rw [map_neg,add_assoc,neg_add_cancel,add_zero] at hk
  exact propext ⟨fun v ↦ by simpa [traceSet] using!
    (show 0 ∈ traceSet A k from (show 0 ∈ core (traceSet A k) from v).1),hk⟩

theorem PhaseOrder.regular [μ.WeaklyRegular] (ord : PhaseOrder A R) (non : Varies μ A R) :
    ∀ᵐ k ∂μ, RegularLine (traceSet (innerPhase A) k) (lineRank R k) := by
  filter_upwards [ord.returns non] with k hk
  rw [trace_inner ord.meas]
  apply (ord.trace k).regular _ hk
  rw [← trace_inner ord.meas]
  exact trace_meas (inner_meas ord.meas) k

end Erdos197.Limits

end

/-! ## Phase Window -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Line

namespace Line

def window (E : Set ℝ) (R : ℝ → ℝ) (x : ℝ) := inner E (start E R x) (stop E R x)

end Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {A : Set (Phases H)} {R : Phases H → ℝ}

def zone (A : Set (Phases H)) (R : Phases H → ℝ) (k : Phases H) :=
  window (traceSet A k) (lineRank R k) 0

theorem PhaseOrder.meas_ends (ord : PhaseOrder A R) :
    Measurable (fun k ↦ start (traceSet (innerPhase A) k) (lineRank R k) 0) ∧
    Measurable (fun k ↦ stop (traceSet (innerPhase A) k) (lineRank R k) 0) := by
  let F (k : Phases H) := rivals (traceSet (innerPhase A) k) (lineRank R k) (lineRank R k 0)
  have m : MeasurableSet {p : Phases H × ℝ | p.2 ∈ F p.1} := by
    have a : Measurable (fun p : Phases H × ℝ ↦ lineRank R p.1 p.2) :=
      ord.rank.comp (continuous_fst.add (flow_continuous.comp continuous_snd)).measurable
    have b : Measurable (fun p : Phases H × ℝ ↦ lineRank R p.1 0) := by
      simp only [lineRank,map_zero,add_zero]
      exact ord.rank.comp measurable_fst
    exact (trace_joint (inner_meas ord.meas)).inter (measurableSet_eq_fun a b).compl
  have t : ∀ k, Thick (F k) := by
    intro k
    unfold F
    rw [trace_inner ord.meas]
    exact (ord.trace k).thick_rivals _
  constructor
  · exact high_edge (F := fun k ↦ Set.Iio 0 ∩ F k)
      ((measurable_snd measurableSet_Iio).inter m)
      (fun k ↦ (t k).open_inter isOpen_Iio) (fun k ↦ ⟨0,fun _ h ↦ h.1.le⟩)
  exact low_edge (F := fun k ↦ Set.Ioi 0 ∩ F k)
    ((measurable_snd measurableSet_Ioi).inter m)
    (fun k ↦ (t k).open_inter isOpen_Ioi) (fun k ↦ ⟨0,fun _ h ↦ h.1.le⟩)

theorem PhaseOrder.meas_zone (ord : PhaseOrder A R) :
    MeasurableSet {p : Phases H × ℝ | p.2 ∈ zone (innerPhase A) R p.1} := by
  let E := traceSet (innerPhase A)
  let L k := start (E k) (lineRank R k) 0
  let U k := stop (E k) (lineRank R k) 0
  obtain ⟨ml,mu⟩ : Measurable L ∧ Measurable U := ord.meas_ends
  let F k := part (E k) (L k) (U k)
  have m : MeasurableSet {p : Phases H × ℝ | p.2 ∈ F p.1} :=
    (trace_joint (inner_meas ord.meas)).inter
      ((measurableSet_lt (ml.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (mu.comp measurable_fst)))
  have t : ∀ k, Thick (F k) := by
    intro k
    apply Thick.part_thick
    unfold E
    rw [trace_inner ord.meas]
    exact core_thick (trace_meas ord.meas k)
  have ma := low_edge m t (fun _ ↦ part_lb _ _ _)
  have mb := high_edge m t (fun _ ↦ part_ub _ _ _)
  have left := ((ml.add ma).div_const (2:ℝ)).comp (show Measurable (Prod.fst : Phases H × ℝ → Phases H) from measurable_fst)
  have right := ((mu.add mb).div_const (2:ℝ)).comp (show Measurable (Prod.fst : Phases H × ℝ → Phases H) from measurable_fst)
  exact (measurableSet_lt left measurable_snd).inter (measurableSet_lt measurable_snd right)

end Erdos197.Limits

end

/-! ## Line Receipt -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter
open scoped ENNReal

def receipt (E : Set ℝ) (R : ℝ → ℝ) (x : ℝ) :=
  ∫⁻ y, {z | z ∈ E ∧ x ∈ window E R z}.indicator
    (fun z ↦ (volume (window E R z))⁻¹) y

def Covered (E : Set ℝ) (R : ℝ → ℝ) (x : ℝ) :=
  ∃ r l u, Plateau E R r l u ∧ x ∈ inner E l u

variable {E : Set ℝ} {R : ℝ → ℝ} {r l u x : ℝ} (g : RegularLine E R)

theorem inner_finite (E : Set ℝ) (l u : ℝ) : volume (inner E l u) ≠ ∞ := by
  rw [inner,trim,Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

theorem part_finite (E : Set ℝ) (l u : ℝ) : volume (part E l u) ≠ ∞ := by
  apply measure_ne_top_of_subset Set.inter_subset_right
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

include g

theorem Plateau.inner_ne (h : Plateau E R r l u) : volume (inner E l u) ≠ 0 :=
  (measureReal_ne_zero_iff (inner_finite _ _ _)).mp (h.inner_pos g).ne'

theorem Plateau.win (h : Plateau E R r l u) (hx : x ∈ part E l u) :
    window E R x = inner E l u := by
  obtain ⟨a,b,t⟩ := g.bounds hx.1
  rw [h.fixed x hx] at t
  obtain ⟨p,q⟩ := t.same h ⟨a,b⟩ hx.2
  rw [window,p,q]

theorem Plateau.amount (h : Plateau E R r l u) (hx : x ∈ inner E l u) :
    receipt E R x = (volume (inner E l u))⁻¹ * volume (part E l u) := by
  rw [receipt,← setLIntegral_const,← lintegral_indicator
    (show MeasurableSet (part E l u) from g.meas.inter measurableSet_Ioo)]
  apply lintegral_congr
  intro y
  by_cases e : y ∈ part E l u
  · have eq := h.win g e
    have v : y ∈ {z | z ∈ E ∧ x ∈ window E R z} := ⟨e.1,eq.symm ▸ hx⟩
    rw [Set.indicator_of_mem v,Set.indicator_of_mem e,eq]
  have v : y ∉ {z | z ∈ E ∧ x ∈ window E R z} := by
    intro mem
    obtain ⟨a,b,t⟩ := g.bounds mem.1
    obtain ⟨p,q⟩ := t.unique h mem.2 hx
    exact e ⟨mem.1,p ▸ a,q ▸ b⟩
  rw [Set.indicator_of_notMem v,Set.indicator_of_notMem e]

theorem receipt_zero (n : ¬ Covered E R x) : receipt E R x = 0 := by
  have e : {z | z ∈ E ∧ x ∈ window E R z} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    exact n ⟨_,_,_,(g.bounds hz.1).2.2,hz.2⟩
  simp [receipt,e]

theorem receipt_bound (x : ℝ) : receipt E R x ≤ (2:ℝ≥0∞)⁻¹ := by
  by_cases c : Covered E R x
  · obtain ⟨r,l,u,h,hx⟩ := c
    rw [h.amount g hx,ENNReal.inv_mul_le_iff (h.inner_ne g) (inner_finite _ _ _)]
    apply (ENNReal.toReal_le_toReal (part_finite _ _ _)
      (ENNReal.mul_ne_top (inner_finite _ _ _) (by simp))).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
    change volume.real _ ≤ volume.real _ * _
    linarith [h.inner_bound g]
  rw [receipt_zero g c]
  exact bot_le

end Erdos197.Limits.Line

end

/-! ## Line Sharp -/

noncomputable section
namespace Erdos197.Limits.Line
open MeasureTheory Filter
open scoped ENNReal

structure Tiling (E : Set ℝ) (R : ℝ → ℝ) : Prop extends RegularLine E R where
  cover : ∀ᵐ x, Covered E R x
  full : ∀ r l u, Plateau E R r l u →
    2 * volume.real (part E l u) = volume.real (inner E l u)

variable {E : Set ℝ} {R : ℝ → ℝ}

theorem RegularLine.tiling (g : RegularLine E R)
    (eq : ∀ᵐ x, receipt E R x = (2:ℝ≥0∞)⁻¹) : Tiling E R := by
  refine ⟨g,?_,?_⟩
  · filter_upwards [eq] with x h
    by_contra n
    rw [receipt_zero g n] at h
    exact (ENNReal.inv_ne_zero.mpr (by simp : (2:ℝ≥0∞) ≠ ∞)) h.symm
  intro r l u p
  obtain ⟨x,hx,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (p.inner_ne g)
    (ae_restrict_of_ae eq)
  rw [p.amount g hx] at h
  have e := congrArg (fun t : ℝ≥0∞ ↦ volume (inner E l u) * t) h
  rw [← mul_assoc,ENNReal.mul_inv_cancel (p.inner_ne g) (inner_finite _ _ _),one_mul] at e
  have v := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat] at v
  unfold Measure.real
  linarith

theorem Tiling.fill {r l u : ℝ} (t : Tiling E R) (p : Plateau E R r l u) :
    tiles (part E l u) l u =ᵐ[volume] inner E l u :=
  (p.fold t.toRegularLine).fill (t.full r l u p)

end Erdos197.Limits.Line

end
