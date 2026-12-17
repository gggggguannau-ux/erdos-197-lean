import CompactModel
import Density
import EndLimits
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.IntermediateValue
import RankOrder
import SampleOrders

/-! ## Iteration -/

noncomputable section
namespace Erdos197.Limits
open Filter Topology

/-- First choose the progression, then take the original scale arbitrarily far
along the limiting ultrafilter. The two limits need not be uniform. -/
def nested (U : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  U.bind fun j ↦ U.map (Prod.mk j)

variable {U : Ultrafilter ℕ}

theorem nested_eventually {P : ℕ × ℕ → Prop} :
    (∀ᶠ z in nested U, P z) ↔ (∀ᶠ j in U, ∀ᶠ n in U, P (j,n)) := Iff.rfl

theorem Diverges.depth (hu : Diverges U) (h : ℕ) : ∀ᶠ j in U, h ≤ j := by
  filter_upwards [hu h] with j hj
  exact_mod_cast hj.le

theorem Diverges.infinity (hu : Diverges U) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)) (U : Filter ℕ) atTop :=
  tendsto_atTop.mpr fun x ↦ (hu x).mono fun _ h ↦ h.le

def tolerance (j : ℕ) : ℝ := 1 / (j+1 : ℝ)

theorem tolerance_pos (j) : 0 < tolerance j := by unfold tolerance; positivity

theorem Diverges.tolerance_zero (hu : Diverges U) :
    Tendsto tolerance (U : Filter ℕ) (𝓝 0) := by
  have t : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) (U : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [hu x] with j hj
    linarith
  simp only [show tolerance = fun j : ℕ ↦ (↑j+1 : ℝ)⁻¹ by ext; simp [tolerance]]
  exact tendsto_inv_atTop_zero.comp t

theorem eventually_code {q : ℕ} (U : Ultrafilter ℕ) (a : ℕ → Code q) :
    ∃ A, ∀ᶠ j in U, a j = A := by
  let _ := Code.finite q
  by_contra hn
  have no := not_exists.mp hn
  have ev (A : Code q) : ∀ᶠ j in U, a j ≠ A := by
    apply Ultrafilter.frequently_iff_eventually.mp
    intro he
    exact no A (he.mono fun _ h ↦ not_not.mp h)
  obtain ⟨p,hp⟩ := (eventually_all.mpr ev).exists
  exact hp (a p) rfl

theorem nested_approx (hu : Diverges U) {x : ℕ × ℕ → ℝ} {y : ℕ → ℝ} {c L : ℝ}
    (hy : Tendsto y (U : Filter ℕ) (𝓝 L))
    (h : ∀ᶠ j in U, ∀ᶠ n in U, |x (j,n) - y j| ≤ c * tolerance j) :
    Tendsto x (nested U : Filter (ℕ × ℕ)) (𝓝 L) := by
  have zero := hu.tolerance_zero.const_mul c
  rw [mul_zero] at zero
  have up := hy.add zero
  have lo := hy.sub zero
  rw [add_zero] at up
  rw [sub_zero] at lo
  have fst : Tendsto Prod.fst (nested U : Filter (ℕ × ℕ)) (U : Filter ℕ) := by
    intro E hE
    change ∀ᶠ j in U, ∀ᶠ _n in (U : Filter ℕ), j ∈ E
    filter_upwards [hE] with j hj
    exact Eventually.of_forall fun _ ↦ hj
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lo.comp fst) (up.comp fst)
  · apply nested_eventually.mpr
    filter_upwards [h] with j hj
    filter_upwards [hj] with n hn
    have := (abs_le.mp hn).1
    exact show y j - c*tolerance j ≤ x (j,n) by linarith
  · apply nested_eventually.mpr
    filter_upwards [h] with j hj
    filter_upwards [hj] with n hn
    have := (abs_le.mp hn).2
    exact show x (j,n) ≤ y j + c*tolerance j by linarith

end Erdos197.Limits

end

/-! ## Fixed Rank -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K)
    (c : Bool) (p : Residues)

def FixedRank (J : Set ℝ) (r : ℝ) : Prop :=
  ∀ᵐ z ∂positiveLaw π, z.1 ∈ J → 0 < share κ c (z.1,p,z.2) →
    rating κ c (z.1,p,z.2) = r

variable [IsMarkovKernel κ] [IsProbabilityMeasure π]

theorem share_int (t : ℝ) : Integrable (fun k ↦ share κ c (t,p,k)) π := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_share κ c).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  filter_upwards with k
  change ‖share κ c (t,p,k)‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (share_bounds κ c _).1]
  exact (share_bounds κ c _).2

theorem mix_add (t : ℝ) : mix κ π c p t + mix κ π (!c) p t = 1 := by
  rw [mix,mix,← integral_add (share_int κ π c p t) (share_int κ π (!c) p t)]
  simp only [share_add,integral_const,probReal_univ,one_smul]

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {η : Kernel (ℝ × Residues × Phases H) Label} [IsMarkovKernel η]
    {ρ : Measure (Phases H)} [IsProbabilityMeasure ρ] [ρ.IsAddLeftInvariant]
    {c p} {q : Residues} {J : Set ℝ} {r s : ℝ} {d : Phases H}

theorem Cross.average (h : Cross η ρ c p q d)
    (a : FixedRank η ρ c p J r) (b : FixedRank η ρ c q J s) (lt : r < s) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∈ J → 2*t ∈ J →
      mix η ρ c p t + mix η ρ c q (2*t) ≤ 1 := by
  unfold FixedRank at a b
  unfold Cross at h
  have e := phase_ae ρ d b
  filter_upwards [Measure.ae_ae_of_ae_prod a,Measure.ae_ae_of_ae_prod e,
    Measure.ae_ae_of_ae_prod h] with t atx aty le
  intro tj yj
  let f := fun k ↦ share η c (t,p,k)
  let g := fun k ↦ share η c (2*t,q,k)
  let T := fun k : Phases H ↦ 2 • k - d
  have mt : Measurable T := by
    unfold T
    simp only [two_smul]
    exact (measurable_id.add measurable_id).sub measurable_const
  have ig : Integrable g (ρ.map T) := by
    rw [show ρ.map T = ρ from twice_phase_map ρ d]
    exact share_int η ρ c q _
  have eq : mix η ρ c q (2*t) = ∫ k, g (T k) ∂ρ := by
    rw [← integral_map mt.aemeasurable ig.aestronglyMeasurable,
      show ρ.map T = ρ from twice_phase_map ρ d]
    rfl
  rw [eq]
  change (∫ k, f k ∂ρ) + (∫ k, (g ∘ T) k ∂ρ) ≤ 1
  rw [← integral_add (share_int η ρ c p t) (ig.comp_measurable mt)]
  refine le_trans (integral_mono_ae ((share_int η ρ c p t).add (ig.comp_measurable mt))
    (integrable_const (1 : ℝ)) ?_) (by simp)
  filter_upwards [atx,aty,le] with k x y L
  change share η c (t,p,k) + share η c (2*t,q,2 • k-d) ≤ 1
  obtain ⟨px,bx⟩ := share_bounds η c (t,p,k)
  obtain ⟨py,by'⟩ := share_bounds η c (2*t,q,2 • k-d)
  rcases px.eq_or_lt with zx | hx
  · rwa [← zx,zero_add]
  rcases py.eq_or_lt with zy | hy
  · rwa [← zy,add_zero]
  apply L
  change rating η c (t,p,k) < rating η c (2*t,q,2 • k-d)
  exact lt_of_eq_of_lt (x tj hx) (lt.trans_eq (y yj hy).symm)

end Erdos197.Limits

end

/-! ## Canonical Rank -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K) (c : Bool) (u v : ℝ)

def canonicalRank (p : Residues) : ℝ :=
  (∫ t in Set.Ioo u v, ∫ k, rating κ c (t,p,k) * share κ c (t,p,k) ∂π) /
    (∫ t in Set.Ioo u v, mix κ π c p t)

variable [IsProbabilityMeasure π]

theorem canonicalRank_measurable : Measurable (canonicalRank κ π c u v) := by
  let τ := volume.restrict (Set.Ioo u v)
  have m : Measurable (fun z : (Residues × ℝ) × K ↦
      rating κ c (z.1.2,z.1.1,z.2) * share κ c (z.1.2,z.1.1,z.2)) :=
    ((measurable_rating κ c).mul (measurable_share κ c)).comp
      (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  exact ((m.stronglyMeasurable.integral_prod_right' (ν := π)).integral_prod_right'
    (ν := τ)).measurable.div (((mix_measurable κ π c).stronglyMeasurable.integral_prod_right'
      (ν := τ)).measurable)

theorem fixedRank_measurable {J : Set ℝ} (mj : MeasurableSet J) {r : Residues → ℝ}
    (mr : Measurable r) :
    MeasurableSet {p | FixedRank κ π c p J (r p)} := by
  let A := {x : Residues × ℝ × K | ¬ (x.2.1 ∈ J → 0 < share κ c (x.2.1,x.1,x.2.2) →
      rating κ c (x.2.1,x.1,x.2.2) = r x.1)}
  have m : Measurable (fun z : Residues × ℝ × K ↦ (z.2.1,z.1,z.2.2)) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have ma : MeasurableSet A := by
    unfold A
    simp only [imp_iff_not_or]
    exact ((measurable_snd.fst mj).compl.union
      ((measurableSet_lt measurable_const ((measurable_share κ c).comp m)).compl.union
        (measurableSet_eq_fun ((measurable_rating κ c).comp m)
          (mr.comp measurable_fst)))).compl
  simp only [FixedRank,ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := positiveLaw π) ma)
    measurable_const

variable {κ π c u v} [IsMarkovKernel κ]

theorem FixedRank.canonical {p : Residues} {r : ℝ} {J : Set ℝ}
    (h : FixedRank κ π c p J r) (hu : 0 ≤ u) (sub : Set.Ioo u v ⊆ J)
    (pos : 0 < ∫ t in Set.Ioo u v, mix κ π c p t) :
    canonicalRank κ π c u v p = r := by
  have a : Set.Ioo u v ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ hu.trans_lt ht.1
  rw [canonicalRank,div_eq_iff pos.ne',← integral_const_mul]
  apply integral_congr_ae
  unfold FixedRank at h
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (Measure.ae_ae_of_ae_prod h).filter_mono (ae_mono (Measure.restrict_mono a le_rfl))]
    with t ht b
  rw [mix,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [b] with k hk
  by_cases z : 0 < share κ c (t,p,k)
  · rw [hk (sub ht) z]
  rw [le_antisymm (not_lt.mp z) (share_bounds κ c _).1,mul_zero,mul_zero]

end Erdos197.Limits

end

/-! ## Diagonal -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {P : Type} [MeasurableSpace P] {μ : Measure P}

theorem diagonal_point {F G : P → ℝ} (h : ∀ᵐ p ∂μ, ∀ᵐ q ∂μ,
    F p + G q ≤ 1 ∨ F q + G p ≤ 1) : ∀ᵐ p ∂μ, F p + G p ≤ 1 := by
  have each (r : ℚ) : ∀ᵐ p ∂μ, ¬((r : ℝ) < F p ∧ 1-(r : ℝ) < G p) := by
    apply ae_iff.mpr
    simp only [not_not]
    by_contra ne
    obtain ⟨p,⟨a,b⟩,hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ne (ae_restrict_of_ae h)
    obtain ⟨q,⟨c,d⟩,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ne (ae_restrict_of_ae hp)
    rcases e with l|l <;> linarith
  filter_upwards [ae_all_iff.mpr each] with p hp
  by_contra! bad
  obtain ⟨r,lo,hi⟩ := exists_rat_btwn (show 1-G p < F p by linarith)
  exact hp r ⟨hi,by linarith⟩

variable [SFinite μ] {τ : Measure ℝ} [SFinite τ]

theorem diagonal_time {F G : P → ℝ → ℝ}
    (mf : Measurable (Function.uncurry F)) (mg : Measurable (Function.uncurry G))
    (h : ∀ᵐ p ∂μ, ∀ᵐ q ∂μ, ∀ᵐ t ∂τ,
      F p t + G q t ≤ 1 ∨ F q t + G p t ≤ 1) :
    ∀ᵐ p ∂μ, ∀ᵐ t ∂τ, F p t + G p t ≤ 1 := by
  let R (p q : P) (t : ℝ) := F p t + G q t ≤ 1 ∨ F q t + G p t ≤ 1
  have m : MeasurableSet {z : (P × P) × ℝ | R z.1.1 z.1.2 z.2} := by
    have a : Measurable (fun z : (P × P) × ℝ ↦ (z.1.1,z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have b : Measurable (fun z : (P × P) × ℝ ↦ (z.1.2,z.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    exact (measurableSet_le ((mf.comp a).add (mg.comp b)) measurable_const).union
      (measurableSet_le ((mf.comp b).add (mg.comp a)) measurable_const)
  have e : ∀ᵐ z ∂μ.prod μ, ∀ᵐ t ∂τ, R z.1 z.2 t := by
    have mm : MeasurableSet {z : P × P | ∀ᵐ t ∂τ, R z.1 z.2 t} := by
      simp only [ae_iff]
      exact measurableSet_eq_fun (measurable_measure_prodMk_left m.compl) measurable_const
    exact (Measure.ae_prod_iff_ae_ae mm).mpr h
  have rev : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ.prod μ, R z.1 z.2 t :=
    (Measure.ae_ae_comm m).mp e
  apply (Measure.ae_ae_comm (show MeasurableSet {z : P × ℝ | F z.1 z.2 + G z.1 z.2 ≤ 1}
    from measurableSet_le (mf.add mg) measurable_const)).mpr
  filter_upwards [rev] with t ht
  exact diagonal_point (F := fun p ↦ F p t) (G := fun p ↦ G p t)
    (Measure.ae_ae_of_ae_prod ht)

end Erdos197.Limits

end

/-! ## Pair Mean -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

abbrev positiveTime : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

def doubles (J : Set ℝ) := {t : ℝ | t ∈ J ∧ 2*t ∈ J}

theorem doubles_measurable {J : Set ℝ} (mj : MeasurableSet J) :
    MeasurableSet (doubles J) := mj.inter ((measurable_const_mul (2 : ℝ)) mj)

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K) (c : Bool)

def PairMean (J : Set ℝ) (p q : Residues) : Prop :=
  ∀ᵐ t ∂positiveTime.restrict (doubles J), mix κ π c p t + mix κ π c q (2*t) ≤ 1

variable [IsProbabilityMeasure π]

theorem diagonal_mean {ν : Measure Residues} [SFinite ν] {J : Set ℝ}
    (pair : ∀ᵐ p ∂ν, ∀ᵐ q ∂ν, PairMean κ π c J p q ∨ PairMean κ π c J q p) :
    ∀ᵐ p ∂ν, PairMean κ π c J p p := by
  have m := mix_measurable κ π c
  have g : Measurable (Function.uncurry (fun p t ↦ mix κ π c p (2*t))) :=
    m.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))
  apply diagonal_time (F := mix κ π c) (G := fun p t ↦ mix κ π c p (2*t)) m g
  filter_upwards [pair] with p hp
  filter_upwards [hp] with q hq
  unfold PairMean at hq
  rcases hq with a|b
  · exact a.mono fun _ h ↦ .inl h
  · exact b.mono fun _ h ↦ .inr h

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [BorelSpace Residues] [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (ρ : Measure (Phases S.phase)) [IsProbabilityMeasure ρ] [ρ.IsAddHaarMeasure]

theorem mean_order {J : Set ℝ} (mj : MeasurableSet J) :
    ∃ P : Residues → Prop, (∀ᵐ p ∂μ, P p) ∧
      ∀ p q, P p → P q → ∀ (c : Bool) (r s : ℝ),
        FixedRank (S.labels w hu) ρ c p J r → FixedRank (S.labels w hu) ρ c q J s →
        r < s → PairMean (S.labels w hu) ρ c J p q := by
  let _ : Countable S.phase := S.small
  obtain ⟨P,full,cmp⟩ := S.crossing hu μ ρ
  refine ⟨P,full,?_⟩
  intro p q hp hq c r s fr fs lt
  obtain ⟨d,hd⟩ := S.choose_offset c p q
  have e := (cmp p q hp hq c d hd).average fr fs lt
  exact (ae_restrict_iff' (doubles_measurable mj)).mpr
    (e.mono fun _ h ht ↦ h ht.1 ht.2)

end Spectrum
end Erdos197.Limits

end

/-! ## Anti Mean -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

theorem twice_ae {P : ℝ → Prop} (h : ∀ᵐ t ∂positiveTime, P t) :
    ∀ᵐ t ∂positiveTime, P (2*t) := by
  apply ae_of_ae_map (measurable_const_mul (2 : ℝ)).aemeasurable
  rw [twice_time]
  apply ae_iff.mpr
  rw [Measure.smul_apply,ae_iff.mp h,smul_zero]

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K)

def AntiMean (J : Set ℝ) (p : Residues) : Prop :=
  ∀ᵐ t ∂positiveTime, t ∈ J → 2*t ∈ J →
    ∀ c, mix κ π c p t + mix κ π c p (2*t) = 1

variable {κ π} [IsMarkovKernel κ] [IsProbabilityMeasure π] {J : Set ℝ}
    {p q : Residues}

theorem anti_mean (mj : MeasurableSet J) (h : ∀ c, PairMean κ π c J p p) :
    AntiMean κ π J p := by
  have b := (ae_restrict_iff' (doubles_measurable mj)).mp (ae_all_iff.mpr h)
  filter_upwards [b] with t ht
  intro a d c
  have e := ht ⟨a,d⟩
  have f := mix_add κ π c p t
  have g := mix_add κ π c p (2*t)
  linarith [e c,e (!c)]

def SameMean (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K)
    (J : Set ℝ) (p q : Residues) : Prop :=
  ∀ᵐ t ∂positiveTime, t ∈ J → 2*t ∈ J → 4*t ∈ J →
    ∀ c, mix κ π c p t = mix κ π c q t

theorem same_mean (mj : MeasurableSet J) (hp : AntiMean κ π J p) (hq : AntiMean κ π J q)
    (cmp : PairMean κ π true J p q) : SameMean κ π J p q := by
  have cross := (ae_restrict_iff' (doubles_measurable mj)).mp cmp
  unfold AntiMean at hp hq
  filter_upwards [hp,hq,twice_ae hp,twice_ae hq,cross,twice_ae cross]
    with t a b f g e u
  intro h h2 h4 c
  have l : 2*(2*t) ∈ J := by rwa [show 2*(2*t) = 4*t by ring]
  have x := e ⟨h,h2⟩
  have y := u ⟨h2,l⟩
  have same : mix κ π true p t = mix κ π true q t := by
    linarith [a h h2 true,b h h2 true,f h2 l true,g h2 l true]
  cases c
  · have b₁ := mix_add κ π true p t
    have b₂ := mix_add κ π true q t
    change mix κ π true p t + mix κ π false p t = 1 at b₁
    change mix κ π true q t + mix κ π false q t = 1 at b₂
    linarith
  exact same

end Erdos197.Limits

end

/-! ## Fixed Null -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ]
    {π : Measure K} [IsProbabilityMeasure π]
    {c : Bool} {p : Residues} {J : Set ℝ} {r : ℝ}

theorem FixedRank.visible (fixed : FixedRank κ π c p J r)
    {u v : ℝ} (hu : 0 ≤ u) (sub : Set.Ioo u v ⊆ J)
    (pos : 0 < ∫ t in Set.Ioo u v, mix κ π c p t) :
    ¬ (∀ᵐ z ∂positiveLaw π,
      0 < share κ c (z.1,p,z.2) → rating κ c (z.1,p,z.2) ≠ r) := by
  intro bad
  unfold FixedRank at fixed
  have h := Measure.ae_ae_of_ae_prod (fixed.and bad)
  have ht : ∀ᵐ t ∂volume.restrict (Set.Ioo u v), mix κ π c p t = 0 := by
    have inc : Set.Ioo u v ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ hu.trans_lt hx.1
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      h.filter_mono (ae_mono (Measure.restrict_mono inc le_rfl))] with t a b
    unfold mix
    apply integral_eq_zero_of_ae
    filter_upwards [b] with k hk
    exact le_antisymm (not_lt.mp fun g ↦ hk.2 g (hk.1 (sub a) g)) (share_bounds κ c _).1
  exact pos.ne' (integral_eq_zero_of_ae ht)

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [BorelSpace Residues] [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem fixed_null (c : Bool) (r : ℝ) {u v : ℝ} (hu' : 0 ≤ u) (uv : u < v)
    (sub : Set.Ioo u v ⊆ J) :
    ∀ᵐ p ∂μ, ¬ FixedRank (S.labels w hu) π c p J r := by
  let _ : Countable S.phase := S.small
  let κ := S.labels w hu
  obtain ⟨W,h⟩ := S.sections hu (μ.prod π)
  have z : (positiveLaw (μ.prod π) ⊗ₘ κ) {p | value p = r} = 0 := by
    rw [show positiveLaw (μ.prod π) ⊗ₘ κ = _ from S.recover w hu (μ.prod π)]
    exact S.rank_null w hu r
  have ma : MeasurableSet {x : S.Axis | 0 < share κ c x → rating κ c x ≠ r} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_lt measurable_const (measurable_share κ c)).compl.union
      (measurableSet_eq_fun (measurable_rating κ c) measurable_const).compl
  have ha := across (μ := μ) (π := π) ma (h.rating_avoids z c)
  filter_upwards [ha,S.full_time w hu μ π] with p hp full
  exact fun f ↦ f.visible hu' sub (full c u v hu' uv) hp

end Spectrum
end Erdos197.Limits

end

/-! ## Vertical Average -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem vertical_average {J : Set ℝ} (mj : MeasurableSet J)
    {u v : ℝ} (hu' : 0 ≤ u) (uv : u < v) (sub : Set.Ioo u v ⊆ J)
    {P : Set Residues} {c : Bool} {r : Residues → ℝ}
    (rank : ∀ᵐ p ∂μ.restrict P, FixedRank (S.labels w hu) π c p J (r p)) :
    (∀ᵐ p ∂μ.restrict P, PairMean (S.labels w hu) π c J p p) ∧
    (∀ᵐ p ∂μ.restrict P, ∀ᵐ q ∂μ.restrict P,
      (r p < r q ∧ PairMean (S.labels w hu) π c J p q) ∨
      (r q < r p ∧ PairMean (S.labels w hu) π c J q p)) := by
  let κ := S.labels w hu
  obtain ⟨D,full,compare⟩ := S.mean_order hu μ π mj
  have good : ∀ᵐ p ∂μ.restrict P, D p ∧ FixedRank κ π c p J (r p) :=
    (ae_restrict_of_ae full).and rank
  have pair : ∀ᵐ p ∂μ.restrict P, ∀ᵐ q ∂μ.restrict P,
      (r p < r q ∧ PairMean κ π c J p q) ∨ (r q < r p ∧ PairMean κ π c J q p) := by
    filter_upwards [good] with p hp
    have ne := S.fixed_null hu μ π c (r p) hu' uv sub
    filter_upwards [good,ae_restrict_of_ae ne] with q hq hn
    rcases lt_trichotomy (r p) (r q) with l | e | g
    · exact .inl ⟨l,compare p q hp.1 hq.1 _ _ _ hp.2 hq.2 l⟩
    · exact (hn (e.symm ▸ hq.2)).elim
    · exact .inr ⟨g,compare q p hq.1 hp.1 _ _ _ hq.2 hp.2 g⟩
  refine ⟨diagonal_mean κ π c ?_,pair⟩
  filter_upwards [pair] with p hp
  filter_upwards [hp] with q hq
  exact hq.imp And.right And.right

end Erdos197.Limits.Spectrum

end

/-! ## Common Mean -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem common_mean {J : Set ℝ} (mj : MeasurableSet J)
    {u v : ℝ} (hu' : 0 ≤ u) (uv : u < v) (sub : Set.Ioo u v ⊆ J)
    {P : Set Residues} (pos : 0 < μ P) {r : Bool → Residues → ℝ}
    (rank : ∀ c, ∀ᵐ p ∂μ.restrict P, FixedRank (S.labels w hu) π c p J (r c p)) :
    ∃ p, AntiMean (S.labels w hu) π J p ∧
      (∀ c : Bool, ∀ a b : ℝ, 0 ≤ a → a < b →
        0 < ∫ t in Set.Ioo a b, mix (S.labels w hu) π c p t) ∧
      ∀ᵐ q ∂μ.restrict P, SameMean (S.labels w hu) π J p q := by
  let κ := S.labels w hu
  have comp (c : Bool) := S.vertical_average hu μ π mj hu' uv sub (rank c)
  have anti : ∀ᵐ p ∂μ.restrict P, AntiMean κ π J p := by
    filter_upwards [ae_all_iff.mpr fun c ↦ (comp c).1] with p hp
    exact anti_mean mj hp
  have : NeZero (μ.restrict P) := ⟨mt Measure.restrict_eq_zero.mp pos.ne'⟩
  obtain ⟨p,ap,hp,cp⟩ := (anti.and ((ae_restrict_of_ae (S.full_time w hu μ π)).and
    (comp true).2)).exists
  refine ⟨p,ap,hp,?_⟩
  filter_upwards [anti,cp] with q aq hq
  rcases hq with h|h
  · exact same_mean mj ap aq h.2
  have e := same_mean mj aq ap h.2
  unfold SameMean at *
  filter_upwards [e] with t ht
  exact fun a b d c ↦ (ht a b d c).symm

end Erdos197.Limits.Spectrum

end

/-! ## Common Slice -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν]

theorem common_slice {P : Set X} (pos : 0 < μ P)
    {A : X → Y → Prop} (ma : MeasurableSet {z : X × Y | A z.1 z.2})
    (vis : ∀ᵐ p ∂μ.restrict P, ¬ (∀ᵐ y ∂ν, ¬ A p y)) :
    ∃ y, 0 < μ ({p | A p y} ∩ P) := by
  by_contra! bad
  have h : ∀ᵐ z ∂ν.prod (μ.restrict P), ¬ A z.2 z.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_swap ma.compl)).mpr
    exact Eventually.of_forall fun y ↦ ae_iff.mpr (by
      change μ.restrict P {p | ¬ ¬ A p y} = 0
      simp only [not_not]
      rw [Measure.restrict_apply (show MeasurableSet {p | A p y} from measurable_prodMk_right ma)]
      exact le_bot_iff.mp (bad y))
  have h' : ∀ᵐ z ∂(μ.restrict P).prod ν, ¬ A z.1 z.2 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  have : NeZero (μ.restrict P) := ⟨mt Measure.restrict_eq_zero.mp pos.ne'⟩
  obtain ⟨p,hp,hq⟩ := (vis.and (Measure.ae_ae_of_ae_prod h')).exists
  exact hp hq

end Erdos197.Limits

end

/-! ## Opposite Density -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped ENNReal

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [FirstCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    {ν : Measure G} [ν.IsAddHaarMeasure] [ν.Regular] [SFinite ν]

/-- A common displacement for the two ends, chosen in the image of f. -/
theorem opposite_density {A : Set G} (ma : MeasurableSet A) (fa : ν A ≠ ∞)
    {f : G → G} (cf : Continuous f) (zf : f 0 = 0) :
    ∃ D : G → Prop, (∀ᵐ x ∂ν, D x) ∧ ∀ x y, D x → D y → x ∈ A → y ∈ A →
      ∃ h, -f h+x ∈ A ∧ f h+y ∈ A := by
  let ε (n : ℕ) := (1/2 : ℝ)^n
  let U (n : ℕ) := {h : G | ν {x | x ∈ A ∧ -f h+x ∉ A} ≤ ENNReal.ofReal (ε n) ∧
    ν {y | y ∈ A ∧ f h+y ∉ A} ≤ ENNReal.ofReal (ε n)}
  have hu (n : ℕ) : U n ∈ 𝓝 (0 : G) := by
    have d : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [zf] using cf.tendsto 0
    have e := d.neg
    rw [neg_zero] at e
    have p : 0 < ε n := by unfold ε; positivity
    exact (e.eventually (small_shift ma fa p)).and (d.eventually (small_shift ma fa p))
  obtain ⟨B,hb,inc⟩ := shrink_inside ν U hu
  have la := miss_limit cf.measurable.neg ma hb (fun n h hh ↦ (inc n hh).1)
  have lc := miss_limit cf.measurable ma hb (fun n h hh ↦ (inc n hh).2)
  refine ⟨_,((ae_restrict_iff' ma).mp la).and ((ae_restrict_iff' ma).mp lc),?_⟩
  intro x y dx dy ax ay
  have sum := (dx.1 ax).add (dy.2 ay)
  rw [zero_add] at sum
  obtain ⟨n,hn⟩ := (sum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
  by_contra bad
  let E := {h | h ∈ B n ∧ -f h+x ∉ A}
  let F := {h | h ∈ B n ∧ f h+y ∉ A}
  have sub : B n ⊆ E ∪ F := by
    intro h hh
    by_cases a : -f h+x ∈ A
    · exact .inr ⟨hh,fun b ↦ bad ⟨h,a,b⟩⟩
    exact .inl ⟨hh,a⟩
  have le : ν (B n) ≤ ν E + ν F := (measure_mono sub).trans (measure_union_le _ _)
  change ν E / ν (B n) + ν F / ν (B n) < 1 at hn
  rw [← ENNReal.add_div] at hn
  apply hn.not_ge
  exact (ENNReal.div_self (hb.pos n).ne' (hb.fin n)).symm.le.trans (ENNReal.div_le_div_right le _)

end Erdos197.Limits

end

/-! ## Visible On -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ]
    {π : Measure K} [IsProbabilityMeasure π]
    {c : Bool} {p : Residues} {J : Set ℝ} {r : ℝ}

theorem FixedRank.visible_on (fixed : FixedRank κ π c p J r)
    {u v : ℝ} (hu : 0 ≤ u) (sub : Set.Ioo u v ⊆ J)
    (pos : 0 < ∫ t in Set.Ioo u v, mix κ π c p t) :
    ¬ (∀ᵐ z ∂positiveLaw π,
      z.1 ∈ Set.Ioo u v → 0 < share κ c (z.1,p,z.2) → rating κ c (z.1,p,z.2) ≠ r) := by
  intro bad
  unfold FixedRank at fixed
  have h := Measure.ae_ae_of_ae_prod (fixed.and bad)
  have ht : ∀ᵐ t ∂volume.restrict (Set.Ioo u v), mix κ π c p t = 0 := by
    have inc : Set.Ioo u v ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ hu.trans_lt hx.1
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      h.filter_mono (ae_mono (Measure.restrict_mono inc le_rfl))] with t a b
    unfold mix
    apply integral_eq_zero_of_ae
    filter_upwards [b] with k hk
    exact le_antisymm (not_lt.mp fun g ↦ hk.2 a g (hk.1 (sub a) g)) (share_bounds κ c _).1
  exact pos.ne' (integral_eq_zero_of_ae ht)


end Erdos197.Limits

end

/-! ## Rank Slice -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter ProbabilityTheory

def ResOrder (P : Set Residues) (r : Residues → ℝ) : Prop :=
  ∀ x ∈ P, ∀ z ∈ P, ∀ y ∈ P, y = 2 • z - x → Extreme (r x) (r z) (r y)

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem rank_slice {J : Set ℝ} {u v : ℝ} (hu' : 0 ≤ u) (uv : u < v)
    (sub : Set.Ioo u v ⊆ J)
    {P : Set Residues} (mp : MeasurableSet P) (pos : 0 < μ P)
    {c : Bool} {r : Residues → ℝ} (mr : Measurable r)
    (rank : ∀ᵐ p ∂μ.restrict P, FixedRank (S.labels w hu) π c p J (r p)) :
    ∃ Q ⊆ P, MeasurableSet Q ∧ 0 < μ Q ∧ ResOrder Q r := by
  let _ : Countable S.phase := S.small
  let _ : TopologicalSpace.PseudoMetrizableSpace S.Axis :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let _ : (μ.prod π).IsAddHaarMeasure := by infer_instance
  let _ : IsProbabilityMeasure (μ.prod π) := by infer_instance
  let ν := (volume : Measure ℝ).prod (μ.prod π)
  let _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  let κ := S.labels w hu
  obtain ⟨W,hw⟩ := S.sections hu (μ.prod π)
  let A := {x : S.Axis | x ∈ W ∧ x.1 ∈ Set.Ioo u v ∧ 0 < share κ c x ∧
    rating κ c x = r x.2.1}
  have ma : MeasurableSet A := hw.meas.inter ((measurable_fst measurableSet_Ioo).inter
    ((measurableSet_lt measurable_const (measurable_share κ c)).inter
      (measurableSet_eq_fun (measurable_rating κ c) (mr.comp measurable_snd.fst))))
  obtain ⟨n,hn⟩ := exists_nat_gt v
  have fa : ν A ≠ ⊤ := time_finite n (μ.prod π) fun _ h ↦
    ⟨hu'.trans_lt h.2.1.1,h.2.1.2.trans hn⟩
  let f := fun x : S.Axis ↦ (x.1,(0 : Residues),x.2.2)
  have cf : Continuous f := continuous_fst.prodMk
    (continuous_const.prodMk continuous_snd.snd)
  obtain ⟨D,full,good⟩ := opposite_density ma fa cf rfl
  obtain ⟨N,inc,mn,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp full)
  have dx (x) (hx : x ∈ Nᶜ) : D x := Classical.byContradiction fun bad ↦ hx (inc bad)
  have hN : ∀ᵐ x ∂positiveLaw (μ.prod π), x ∈ Nᶜ :=
    (show ∀ᵐ x ∂ν, x ∈ Nᶜ from ae_iff.mpr (by simpa using zero)).filter_mono
      (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl))
  let ok := fun (p : Residues) (z : ℝ × Phases S.phase) ↦ (z.1,p,z.2) ∈ A ∩ Nᶜ
  have mk : MeasurableSet {x : Residues × ℝ × Phases S.phase | ok x.1 x.2} :=
    (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)) (ma.inter mn.compl)
  have vis : ∀ᵐ p ∂μ.restrict P, ¬ (∀ᵐ z ∂positiveLaw π, ¬ ok p z) := by
    filter_upwards [rank,ae_restrict_of_ae (S.full_time w hu μ π),
      ae_restrict_of_ae (atResidue_full (hw.meas.inter mn.compl) (hw.full.and hN))]
      with p hp hpos hpW
    intro bad
    have fx : FixedRank κ π c p (Set.Ioo u v) (r p) :=
      Filter.Eventually.mono hp fun _ h a ↦ h (sub a)
    apply fx.visible_on hu' (Set.Subset.refl _) (hpos c u v hu' uv)
    unfold atResidue at hpW
    filter_upwards [hpW,bad] with z hz no
    intro t col eq
    exact no ⟨⟨hz.1,t,col,eq⟩,hz.2⟩
  obtain ⟨z,qpos⟩ := common_slice pos mk vis
  have mq : MeasurableSet {p | ok p z} := measurable_prodMk_right mk
  refine ⟨{p | ok p z} ∩ P,Set.inter_subset_right,mq.inter mp,qpos,?_⟩
  rintro x ⟨⟨ax,nx⟩,_⟩ m ⟨⟨am,_⟩,_⟩ y ⟨⟨ay,ny⟩,_⟩ ap
  obtain ⟨h,l,b⟩ := good _ _ (dx _ nx) (dx _ ny) ax ay
  have eq : f h+(z.1,y,z.2) = 2 • (z.1,m,z.2) - (-f h+(z.1,x,z.2)) := by
    apply Prod.ext
    · change h.1+z.1 = 2 • z.1 - (-h.1+z.1)
      abel
    apply Prod.ext
    · change 0+y = 2 • m - (-0+x)
      rw [neg_zero,zero_add,zero_add,ap]
    change h.2.2+z.2 = 2 • z.2 - (-h.2.2+z.2)
    abel
  have ex := hw.strong _ l.1 _ am.1 _ b.1 eq c l.2.2.1 am.2.2.1 b.2.2.1
  rw [l.2.2.2,am.2.2.2,b.2.2.2] at ex
  change Extreme (r (-0+x)) (r m) (r (0+y)) at ex
  simpa only [neg_zero,zero_add] using ex

end Spectrum
end Erdos197.Limits

end

/-! ## Patch -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

/-- Data retained from a positive-measure set on which both colours have
a single rank on the specified time interval. -/
structure Patch {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K) (μ : Measure Residues)
    (J : Set ℝ) where
  P : Set Residues
  meas : MeasurableSet P
  pos : 0 < μ P
  r : Bool → Residues → ℝ
  mr : ∀ c, Measurable (r c)
  fixed : ∀ p ∈ P, ∀ c, FixedRank κ π c p J (r c p)
  null : ∀ c a, ∀ᵐ p ∂μ, p ∈ P → r c p ≠ a
  order : ∀ c, ResOrder P (r c)
  ref : Residues
  anti : AntiMean κ π J ref
  present : ∀ c : Bool, ∀ a b : ℝ, 0 ≤ a → a < b →
    0 < ∫ t in Set.Ioo a b, mix κ π c ref t
  same : ∀ᵐ p ∂μ.restrict P, SameMean κ π J ref p

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem patch {J : Set ℝ} (mj : MeasurableSet J)
    {u v : ℝ} (hu' : 0 ≤ u) (uv : u < v) (sub : Set.Ioo u v ⊆ J)
    (fail : ¬ (∀ᵐ p ∂μ, ¬ ∀ c, ∃ a, FixedRank (S.labels w hu) π c p J a)) :
    Nonempty (Patch (S.labels w hu) π μ J) := by
  let κ := S.labels w hu
  let r (c : Bool) := canonicalRank κ π c u v
  have mr (c) : Measurable (r c) := canonicalRank_measurable κ π c _ _
  let P := {p | ∀ c, FixedRank κ π c p J (r c p)}
  have mp : MeasurableSet P := by
    simp only [P,Set.ofPred_forall]
    exact MeasurableSet.iInter fun c ↦ fixedRank_measurable κ π c mj (mr c)
  have pos : 0 < μ P := by
    by_contra! h
    have e : ∀ᵐ p ∂μ, p ∉ P := ae_iff.mpr (by simpa using le_bot_iff.mp h)
    apply fail
    filter_upwards [e,S.full_time w hu μ π] with p np hpos
    intro ex
    apply np
    intro c
    obtain ⟨a,ha⟩ := ex c
    have eq : r c p = a := ha.canonical hu' sub (hpos c u v hu' uv)
    rw [eq]
    exact ha
  have fx (Q : Set Residues) (mq : MeasurableSet Q) (le : Q ⊆ P) (c) :
      ∀ᵐ p ∂μ.restrict Q, FixedRank κ π c p J (r c p) :=
    (ae_restrict_mem mq).mono fun _ h ↦ le h c
  obtain ⟨Q,qp,mq,pq,oq⟩ := S.rank_slice hu μ π hu' uv sub mp pos (mr true)
    (fx P mp (Set.Subset.refl _) true)
  obtain ⟨R,rq,mr',pr,orr⟩ := S.rank_slice hu μ π hu' uv sub mq pq (mr false)
    (fx Q mq qp false)
  have rp := rq.trans qp
  obtain ⟨x,anti,present,same⟩ := S.common_mean hu μ π mj hu' uv sub pr (r := r)
    (fx R mr' rp)
  refine ⟨⟨R,mr',pr,r,mr,fun _ h ↦ rp h,?_,?_,x,anti,present,same⟩⟩
  · intro c a
    filter_upwards [S.fixed_null hu μ π c a hu' uv sub] with p hn
    intro hp eq
    apply hn
    rw [← eq]
    exact rp hp c
  · intro c
    cases c
    · exact orr
    exact fun _ hx _ hz _ hy ↦ oq _ (rq hx) _ (rq hz) _ (rq hy)

end Spectrum
end Erdos197.Limits

end

/-! ## Visit Count -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Finset
open scoped Classical

def walk (x : Residues) (i : ℕ) := x + i • generator

def visits (A : Set Residues) (m : ℕ) (x : Residues) : ℕ :=
  ((range m).filter fun i ↦ walk x i ∈ A).card

theorem walk_mod (x : Residues) (i d : ℕ) [NeZero d] :
    residueMap d (walk x i) = residueMap d x + i := by
  rw [walk,map_add,map_nsmul,residue_generator,nsmul_eq_mul,mul_one]

theorem visit_eq (A : Set Residues) (m : ℕ) (x : Residues) :
    (visits A m x : ℝ) = ∑ i ∈ range m, A.indicator (fun _ ↦ (1 : ℝ)) (walk x i) := by
  simp only [visits,Set.indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem visits_sat (A : Set Residues) (n : ℕ) (x y : Residues) :
    visits (saturation A n) n.factorial x = visits (saturation A n) n.factorial y := by
  let d := n.factorial
  have le (p q : Residues) :
      visits (saturation A n) d p ≤ visits (saturation A n) d q := by
    let j (i : ℕ) := (residueMap d p + i - residueMap d q).val
    have e (i : ℕ) : residueMap d (walk q (j i)) = residueMap d (walk p i) := by
      rw [walk_mod,walk_mod]
      unfold j
      rw [ZMod.natCast_zmod_val]
      abel
    apply card_le_card_of_injOn j
    · intro i hi
      obtain ⟨_,h⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
      change residueMap d (walk q (j i)) ∈ residueMap d '' A
      rw [e]
      exact h
    intro i hi k hk eq
    have he := (e i).symm.trans ((congrArg (fun l ↦ residueMap d (walk q l)) eq).trans (e k))
    rw [walk_mod,walk_mod,add_right_inj] at he
    have g := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hk).1)] at g
    exact g
  exact le_antisymm (le x y) (le y x)

variable [MeasurableSpace Residues] [BorelSpace Residues] (μ : Measure Residues)
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem visits_average {A : Set Residues} (ma : MeasurableSet A) (m : ℕ) :
    Integrable (fun x ↦ (visits A m x : ℝ)) μ ∧
    (∫ x, (visits A m x : ℝ) ∂μ) = m * μ.real A := by
  let g := A.indicator (fun _ ↦ (1 : ℝ))
  have i (j : ℕ) (_ : j ∈ range m) : Integrable (fun x ↦ g (walk x j)) μ :=
    by
      have a := measurePreserving_add_right μ (j • generator)
      have ig : Integrable g (μ.map (fun x ↦ x + j • generator)) := by
        rw [a.map_eq]
        exact (integrable_const _).indicator ma
      exact ig.comp_measurable a.measurable
  simp_rw [visit_eq]
  refine ⟨integrable_finsetSum _ i,?_⟩
  rw [integral_finsetSum _ i]
  have e (j : ℕ) : (∫ x, g (walk x j) ∂μ) = μ.real A := by
    unfold walk
    rw [integral_add_right_eq_self]
    unfold g
    rw [integral_indicator ma,setIntegral_const,smul_eq_mul,mul_one]
  simp only [e,sum_const,card_range,nsmul_eq_mul]

theorem visits_exact (A : Set Residues) (n : ℕ) (x : Residues) :
    (visits (saturation A n) n.factorial x : ℝ) =
    n.factorial * μ.real (saturation A n) := by
  rw [← (visits_average μ (saturation_closed A n).measurableSet n.factorial).2]
  conv_rhs => enter [2,y]; rw [visits_sat A n y x]
  simp

end Erdos197.Limits

end

/-! ## Visit Compact -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology Finset
open scoped Classical

theorem visits_mono {A B : Set Residues} (inc : A ⊆ B) (m : ℕ) (x : Residues) :
    visits A m x ≤ visits B m x := by
  apply card_le_card
  exact fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,inc (mem_filter.mp h).2⟩

variable [MeasurableSpace Residues] [BorelSpace Residues] (μ : Measure Residues)
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] {ι : Type} [Fintype ι]

omit [μ.IsAddLeftInvariant] in
theorem sat_mean {A : Set Residues} (ha : IsCompact A) :
    Tendsto (fun n ↦ μ.real (saturation A n)) atTop (𝓝 (μ.real A)) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    saturation_limit ha (integrable_const (μ := μ) (1 : ℝ))

theorem visits_compact {P : Set Residues} (mp : MeasurableSet P)
    {K : ι → Set Residues} (hk : ∀ i, IsCompact (K i)) {δ : ℝ}
    (small : 2 * μ.real Pᶜ < δ) (L : ℕ) :
    ∃ m ≥ L, ∃ x, (visits Pᶜ (2*m) x : ℝ) < m * δ ∧
      ∀ i, (m : ℝ) * (μ.real (K i) - δ) < visits (K i) m x := by
  let E (n : ℕ) (i : ι) := μ.real (saturation (K i) n) - μ.real (K i)
  have conv : Tendsto (fun n ↦ 2 * μ.real Pᶜ + ∑ i, E n i)
      atTop (𝓝 (2 * μ.real Pᶜ)) := by
    have t (i : ι) (_ : i ∈ univ) : Tendsto (fun n ↦ E n i) atTop (𝓝 0) := by
      simpa only [sub_self] using (sat_mean μ (hk i)).sub_const (μ.real (K i))
    simpa using (tendsto_finsetSum _ t).const_add (2 * μ.real Pᶜ)
  obtain ⟨n,hn,bd⟩ := ((eventually_ge_atTop L).and
    (conv.eventually (gt_mem_nhds small))).exists
  change 2 * μ.real Pᶜ + ∑ i, E n i < δ at bd
  let m := n.factorial
  have pm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let error (i : ι) (x : Residues) :=
    (m : ℝ) * μ.real (saturation (K i) n) - visits (K i) m x
  have sub (i) : K i ⊆ saturation (K i) n := fun p hp ↦ ⟨p,hp,rfl⟩
  have nonneg (x i) : 0 ≤ error i x := by
    unfold error m
    rw [← visits_exact μ (K i) n x,sub_nonneg]
    exact Nat.cast_le.mpr (visits_mono (sub i) _ _)
  have integ (i) (_ : i ∈ univ) : Integrable (error i) μ :=
    (integrable_const _).sub (visits_average μ (hk i).measurableSet m).1
  have avg (i) : (∫ x, error i x ∂μ) = m * E n i := by
    unfold error E
    obtain ⟨h,e⟩ := visits_average μ (hk i).measurableSet m
    rw [integral_sub (integrable_const _) h,e,integral_const,probReal_univ,one_smul,mul_sub]
  let H (x : Residues) := (visits Pᶜ (2*m) x : ℝ) + ∑ i, error i x
  obtain ⟨h,e⟩ := visits_average μ mp.compl (2*m)
  have av : (∫ x, H x ∂μ) < m * δ := by
    unfold H
    rw [integral_add h (integrable_finsetSum _ integ),e,integral_finsetSum _ integ]
    simp only [avg,← mul_sum,Nat.cast_mul,Nat.cast_ofNat]
    rw [mul_comm (2 : ℝ) (m : ℝ),mul_assoc,← mul_add]
    exact mul_lt_mul_of_pos_left bd pm
  have ex : ∃ x, H x < m * δ := by
    by_contra! no
    have le := integral_mono (integrable_const _) (h.add (integrable_finsetSum _ integ)) no
    exact av.not_ge (by simpa using le)
  obtain ⟨x,hx⟩ := ex
  refine ⟨m,hn.trans (Nat.self_le_factorial _),x,?_,?_⟩
  · exact lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg fun i _ ↦ nonneg x i)) hx
  intro i
  have a : error i x < m * δ :=
    lt_of_le_of_lt ((single_le_sum (f := fun j ↦ error j x) (fun j _ ↦ nonneg x j)
      (mem_univ i)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))) hx
  have b := mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) (sub i)) pm.le
  unfold error at a
  rw [mul_sub]
  linarith

end Erdos197.Limits

end

/-! ## Visit Many -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues] (μ : Measure Residues)
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.Regular]
    {ι : Type} [Fintype ι]

theorem visits_many {P : Set Residues} (mp : MeasurableSet P)
    {A : ι → Set Residues} (ma : ∀ i, MeasurableSet (A i))
    {δ ε : ℝ} (small : 2 * μ.real Pᶜ < δ) (ep : 0 ≤ ε)
    (many : ∀ i, ε < μ.real (A i)) (L : ℕ) :
    ∃ m ≥ L, ∃ x, (visits Pᶜ (2*m) x : ℝ) < m * δ ∧
      ∀ i, (m : ℝ) * (ε - δ) ≤ visits (A i) m x := by
  have inner (i : ι) : ∃ K ⊆ A i, IsCompact K ∧ ε < μ.real K := by
    have big := (ENNReal.ofReal_lt_iff_lt_toReal ep (measure_ne_top μ (A i))).mpr (many i)
    obtain ⟨K,sub,hk,pk⟩ := (ma i).exists_lt_isCompact_of_ne_top (measure_ne_top μ _) big
    exact ⟨K,sub,hk,(ENNReal.ofReal_lt_iff_lt_toReal ep (measure_ne_top μ K)).mp pk⟩
  choose K inc hk large using inner
  obtain ⟨m,hm,x,hx,good⟩ := visits_compact μ mp hk small L
  refine ⟨m,hm,x,hx,?_⟩
  intro i
  apply le_trans _ (Nat.cast_le.mpr (visits_mono (inc i) m x))
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (large i).le (le_refl δ))
    (Nat.cast_nonneg m)).trans (good i).le

end Erdos197.Limits

end

/-! ## Tie Break -/

noncomputable section
namespace Erdos197.Limits
open Finset

def smaller (N : ℕ) (r : ℕ → ℝ) (a : ℝ) :=
  ((range N).filter fun i ↦ r i < a).card

theorem smaller_mono (N : ℕ) (r : ℕ → ℝ) {a b : ℝ} (h : a ≤ b) :
    smaller N r a ≤ smaller N r b := by
  apply card_le_card
  intro i hi
  obtain ⟨u,v⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨u,v.trans_le h⟩

theorem smaller_lt {N : ℕ} (r : ℕ → ℝ) {x : ℕ} (hx : x < N) {b : ℝ} (h : r x < b) :
    smaller N r (r x) < smaller N r b := by
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨u,v.trans h⟩
  · intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_range.mpr hx,h⟩))).2

/-- Break ties by a binary residue code. The midpoint law permits ties only
when all three ranks coincide. The finite cut is preserved exactly. -/
theorem tie_break (N : ℕ) (r : ℕ → ℝ) (t : ℝ)
    (ord : ∀ x < N, ∀ z < N, ∀ y < N, x+y = 2*z → Extreme (r x) (r z) (r y)) :
    ∃ (p : ℕ → ℕ) (T : ℕ), Segment p N ∧ ∀ x < N, (p x < T ↔ r x < t) := by
  let q := 2^N
  have nq : N ≤ q := (Nat.lt_two_pow_self (n := N)).le
  obtain ⟨c⟩ := Code.exists_pow N
  let R (t : ℝ) := smaller N r t * q
  let p (x : ℕ) := R (r x) + c.idx x
  have up (x : ℕ) (hx : x < N) (b : ℝ) (h : r x < b) : p x < R b := by
    have a := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (smaller_lt r hx h))
    rw [Nat.succ_mul] at a
    exact (Nat.add_lt_add_left (c.bound x) _).trans_le a
  have below (x : ℕ) : R (r x) ≤ p x := Nat.le_add_right _ _
  have cmp (x y : ℕ) (hx : x < N) (h : r x < r y) : p x < p y :=
    (up x hx _ h).trans_le (below y)
  refine ⟨p,R t,⟨?_,?_⟩,?_⟩
  · intro x y hx hy e
    rcases lt_trichotomy (r x) (r y) with l|a|g
    · exact ((cmp x y hx l).ne e).elim
    · unfold p at e
      rw [a] at e
      exact c.inj_residues (hx.trans_le nq) (hy.trans_le nq) (Nat.add_left_cancel e)
    · exact ((cmp y x hy g).ne e.symm).elim
  · intro x z y hx hz hy e
    rcases ord x hx z hz y hy e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · simp only [p,a,b,Nat.add_lt_add_iff_left]
      exact c.flip x z y e
    · exact iff_of_false (cmp z x hz a).not_gt (cmp z y hz b).not_gt
    · exact iff_of_true (cmp x z hx a) (cmp y z hy b)
  intro x hx
  refine ⟨fun h ↦ ?_,up x hx _⟩
  by_contra! bad
  exact h.not_ge ((Nat.mul_le_mul_right q (smaller_mono N r bad)).trans (below x))

end Erdos197.Limits

end

/-! ## Sample Extreme -/

noncomputable section
namespace Erdos197.Limits
open Finset

theorem sample_extreme {s : ℕ} (hs : 0 < s) (r : ℕ → ℝ) (t : ℝ)
    (ord : ∀ x < 2*(s*s), ∀ z < 2*(s*s), ∀ y < 2*(s*s),
      x+y = 2*z → Extreme (r x) (r z) (r y)) :
    ∃ a < 2, ∃ b : Bool,
      ((range (2*(s*s))).filter fun i ↦ i%2 = a ∧ decide (r i < t) = b).card ≤ 5*s+1 := by
  obtain ⟨p,T,seg,cut⟩ := tie_break _ _ t ord
  obtain ⟨a,ha,h⟩ := seg.parity_cut (Nat.mul_pos hs hs)
  rcases h T s hs with all|few
  · refine ⟨a,ha,false,?_⟩
    have e : ((range (2*(s*s))).filter fun i ↦ i%2 = a ∧ decide (r i < t) = false) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hm,hr,hp⟩ := mem_filter.mp hi
      have ix := mem_range.mp hm
      exact (decide_eq_false_iff_not.mp hp) ((cut i ix).mp (all i ix hr))
    rw [e,card_empty]
    exact Nat.zero_le _
  refine ⟨1-a,by omega,true,?_⟩
  rw [Nat.mul_div_cancel _ hs,show 4*s+(s+1) = 5*s+1 by omega] at few
  refine le_trans (card_le_card ?_) few
  intro i hi
  obtain ⟨hm,hr,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hm,hr,(cut i (mem_range.mp hm)).mpr (of_decide_eq_true hp)⟩

end Erdos197.Limits

end

/-! ## Masked Parity -/

noncomputable section
namespace Erdos197.Sampling.Masked
open Finset Limits

/-- The order may fail on arbitrarily placed holes, and ties are permitted. -/
structure Word where
  color : ℕ → Bool
  pos : ℕ → ℝ
  ord : ∀ x z y, color x = true → color z = true → color y = true →
    x+y = 2*z → Extreme (pos x) (pos z) (pos y)

def cell (w : Word) (m : ℕ) (T : ℝ) (r : ℕ) (b : Bool) :=
  (range m).filter fun j ↦ decide (w.pos (2*j + r) < T) = b

def missing (w : Word) (m : ℕ) :=
  (range (2*m)).filter fun x ↦ w.color x ≠ true

theorem clean (w : Word) {H m k P i y : ℕ} {D : ℕ → ℕ}
    (hi : i < H) (hy : y < P) (fit : P + D i * k ≤ m)
    (ok : (i,y) ∉ spoiled H k D (missing w m)) :
    ∀ j < 2*k, w.color (2*y + D i * j) = true := by
  intro j hj
  by_contra ne
  have h := Nat.mul_le_mul_left (D i) hj.le
  rw [Nat.mul_left_comm (D i) 2] at h
  have hm : 2*y + D i*j ∈ missing w m :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), ne⟩
  apply ok
  apply mem_image.mpr
  refine ⟨(i, j, 2*y + D i*j), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr hi, mem_product.mpr ⟨mem_range.mpr hj, hm⟩⟩
  · dsimp
    rw [Nat.add_sub_cancel_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem cell_hits (w : Word) (m : ℕ) (T : ℝ) (y D k r : ℕ) (b : Bool)
    (hr : r < 2) (odd : D % 2 = 1) :
    hits (cell w m T r b) (y + offset r D) D k ≤
      ((range (2*k)).filter fun j ↦ j%2 = r ∧ decide (w.pos (2*y+D*j) < T) = b).card := by
  apply card_le_card_of_injOn (fun i ↦ 2*i+r)
  · intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    have hh := (mem_filter.mp h).2
    rw [parity_index _ _ _ _ hr odd] at hh
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), by dsimp; omega, hh⟩
  · intro i _ j _ e
    dsimp at e
    omega

theorem small_sample_cell (w : Word) (m : ℕ) (T : ℝ) (y D s : ℕ) (hs : 0 < s)
    (odd : D%2 = 1)
    (mono : ∀ j < 2*(s*s), w.color (2*y+D*j) = true) :
    ∃ r < 2, ∃ b, hits (cell w m T r b) (y + offset r D) D (s*s) ≤ 5*s+1 := by
  have h : ∀ x < 2*(s*s), ∀ z < 2*(s*s), ∀ v < 2*(s*s), x+v = 2*z →
      Extreme (w.pos (2*y+D*x)) (w.pos (2*y+D*z)) (w.pos (2*y+D*v)) := by
    intro x hx z hz v hv e
    apply w.ord _ _ _ (mono x hx) (mono z hz) (mono v hv)
    have a := congrArg (fun n ↦ D*n) e
    simp only [Nat.mul_add,Nat.mul_left_comm D 2] at a
    omega
  obtain ⟨r,hr,b,small⟩ := sample_extreme hs (fun i ↦ w.pos (2*y+D*i)) T h
  exact ⟨r,hr,b,(cell_hits _ _ _ _ _ _ _ _ hr odd).trans small⟩

/-- An explicit finite stability estimate. The holes need not be random. -/

theorem near_parity (w : Word) (T : ℝ) {m B s P H : ℕ}
    (D : ℕ → ℕ) (hm : 0 < m) (hb : 0 < B) (hs : 0 < s) (hp : 0 < P) (hh : 0 < H)
    (size : B * (5*s+1) ≤ s*s)
    (scale : m ≤ (B+1)*P)
    (odd : ∀ i < H, D i % 2 = 1)
    (cover : ∀ i < H, m ≤ D i * (s*s) + 4*P)
    (fit : ∀ i < H, P + D i / 2 + D i * (s*s) ≤ m)
    {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ∑ i ∈ range H, ‖multiplier (s*s) (D i) z‖^2 ≤ C)
    (tol : 16 * (B : ℝ)^2 * C * m ≤ (H : ℝ) * P)
    (few : 8 * (s*s) * (missing w m).card ≤ P) :
    ∃ r < 2, ∃ b, (cell w m T r b).card < 8 * P := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  have dk : 0 < s*s := Nat.mul_pos hs hs
  have pos (i : ℕ) (hi : i < H) : 0 < D i := by have := odd i hi; omega
  by_contra! dense
  let bad (r : ℕ) (b : Bool) := ((range H) ×ˢ (range P)).filter fun a ↦
    B * hits (cell w m T r b) (a.2 + offset r (D a.1)) (D a.1) (s*s) ≤ s*s
  have count (r : ℕ) (hr : r < 2) (b : Bool) : 16 * (bad r b).card ≤ H * P := by
    have fit' (i : ℕ) (hi : i < H) : P + offset r (D i) + D i * (s*s) ≤ m := by
      have := fit i hi
      unfold offset
      split <;> omega
    exact bad_count (cell w m T r b) D (fun i ↦ offset r (D i))
      (filter_subset _ _) (dense r hr b) hb dk scale pos cover fit' hc bound tol
  let Z := spoiled H (s*s) D (missing w m)
  have badZ : 4 * Z.card ≤ H * P := by
    have h := spoiled_size H (s*s) D (missing w m)
    have h1 := Nat.mul_le_mul_left H few
    change 4 * (spoiled H (s*s) D (missing w m)).card ≤ _
    apply (Nat.mul_le_mul_left 4 h).trans
    rw [show 4 * (H * (2 * (s*s) * (missing w m).card)) =
      H * (8 * (s*s) * (missing w m).card) by ring]
    exact h1
  obtain ⟨i, hi, y, hy, ok, good⟩ := simultaneous hp hh Z bad badZ count
  have mono := clean w hi hy (by have := fit i hi; omega : P + D i * (s*s) ≤ m) ok
  obtain ⟨r, hr, b, small⟩ := small_sample_cell w m T y (D i) s hs (odd i hi) mono
  apply good r hr b
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hy⟩,
    (Nat.mul_le_mul_left B small).trans size⟩

theorem stable_parity {B : ℕ} (hb : 16 ≤ B) :
    ∃ K : ℕ, 0 < K ∧ ∀ (w : Word) (T : ℝ) (m : ℕ), K ≤ m →
      K * (missing w m).card ≤ m →
      ∃ r < 2, ∃ b, B * (cell w m T r b).card < 8*m := by
  obtain ⟨cfg⟩ := config_exists hb
  let k := cfg.s * cfg.s
  have bp : 0 < B := by omega
  have kp : 0 < k := Nat.mul_pos cfg.posS cfg.posS
  have kB : B ≤ k := (Nat.le_mul_of_pos_right B (by omega : 0 < 5*cfg.s+1)).trans cfg.size
  let K := max (cfg.R * (B * cfg.Q * k)) ((B+1)*(8*k))
  have Kp : 0 < K := lt_of_lt_of_le (by positivity : 0 < (B+1)*(8*k)) (le_max_right _ _)
  refine ⟨K, Kp, ?_⟩
  intro w T m hm few
  obtain ⟨H, P, hR, hp, hP, hl, hu⟩ := window_scale hb cfg.posQ kp m cfg.R cfg.large
    ((le_max_left _ _).trans hm)
  let A := (B-3)*H
  let D := stride cfg.Q A
  have geom := interval_geometry hb cfg.posQ kB hP hl hu
  have odd (i : ℕ) (_hi : i < H) : D i % 2 = 1 := by
    obtain ⟨q, hq⟩ := cfg.even
    unfold D stride
    rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have loss := cfg.error_budget (H := H) hu
  have step (i : ℕ) (hi : i < H) : D i ≤ B * cfg.Q * H := (geom i hi).1
  have bound := multiplier_energy (U := B*cfg.Q) (A := A) cfg.posQ cfg.posR hR le_rfl kp step cfg.coprime
    cfg.hδ cfg.hρ cfg.small cfg.small' cfg.small'' cfg.big
  have small : 8 * k * (missing w m).card ≤ P := by
    have h1 : (B+1)*(8*k) ≤ K := le_max_right _ _
    have h2 := (Nat.mul_le_mul_right (missing w m).card h1).trans (few.trans hu)
    rw [Nat.mul_assoc (B+1)] at h2
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  obtain ⟨r, hr, b, h⟩ := near_parity w T D (Kp.trans_le hm) bp cfg.posS hp
    (cfg.posR.trans_le hR) cfg.size hu odd (fun i hi ↦ (geom i hi).2.1)
    (fun i hi ↦ (geom i hi).2.2) (by positivity) bound loss small
  refine ⟨r, hr, b, ?_⟩
  have h1 := Nat.mul_lt_mul_of_pos_left h bp
  rw [Nat.mul_left_comm B 8] at h1
  exact h1.trans_le (Nat.mul_le_mul_left 8 hl)

end Erdos197.Sampling.Masked

end

/-! ## Residue Word -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Finset
open scoped Classical

theorem walk_ap (p : Residues) {x z y : ℕ} (h : x+y = 2*z) :
    walk p y = 2 • walk p z - walk p x := by
  have a : x • generator + y • generator = 2 • z • generator := by
    rw [← add_smul,h,mul_smul]
  unfold walk
  rw [smul_add,← a]
  abel

def residueWord {P : Set Residues} {r : Residues → ℝ} (ord : ResOrder P r)
    (p : Residues) : Sampling.Masked.Word where
  color i := decide (walk p i ∈ P)
  pos i := r (walk p i)
  ord _ _ _ hx hz hy h := ord _ (of_decide_eq_true hx) _ (of_decide_eq_true hz)
    _ (of_decide_eq_true hy) (walk_ap p h)

def paritySide (r : Residues → ℝ) (t : ℝ) (a : ZMod 2) (b : Bool) :=
  {p | residueMap 2 p = a ∧ decide (r p < t) = b}

theorem paritySide_measurable [MeasurableSpace Residues] [BorelSpace Residues]
    {r : Residues → ℝ} (mr : Measurable r) (t : ℝ) (a : ZMod 2) (b : Bool) :
    MeasurableSet (paritySide r t a b) := by
  have ma : MeasurableSet {p | residueMap 2 p = a} :=
    (residue_continuous 2).measurable (measurableSet_singleton a)
  cases b
  · simp only [paritySide,decide_eq_false_iff_not]
    exact ma.inter (measurableSet_lt mr measurable_const).compl
  simp only [paritySide,decide_eq_true_eq]
  exact ma.inter (measurableSet_lt mr measurable_const)

variable {P : Set Residues} {r : Residues → ℝ} (ord : ResOrder P r)
    (p : Residues) (m : ℕ)

theorem residue_missing :
    (Sampling.Masked.missing (residueWord ord p) m).card = visits Pᶜ (2*m) p := by
  simp [Sampling.Masked.missing,residueWord,visits]

theorem residue_hits (t : ℝ) (a : ℕ) (ha : a < 2) (b : Bool) :
    visits (paritySide r t (residueMap 2 p+a) b) m p ≤
      (Sampling.Masked.cell (residueWord ord p) m t a b).card := by
  let H := (range m).filter fun i ↦ walk p i ∈ paritySide r t (residueMap 2 p+a) b
  have par (i : ℕ) (hi : i ∈ H) : i%2 = a := by
    have e := (mem_filter.mp hi).2.1
    rw [walk_mod,add_right_inj] at e
    have h := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast] at h
  apply card_le_card_of_injOn (fun i ↦ i/2)
  · intro i hi
    have h := par i hi
    obtain ⟨hm,_,hz⟩ := mem_filter.mp hi
    have := mem_range.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩
    change decide (r (walk p (2*(i/2)+a)) < t) = b
    rwa [show 2*(i/2)+a = i by omega]
  intro i hi j hj e
  have := par i hi
  have := par j hj
  dsimp at e
  omega

end Erdos197.Limits

end

/-! ## Profinite Parity -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory

variable [MeasurableSpace Residues] [BorelSpace Residues] (μ : Measure Residues)
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.Regular]

/-- For an order on an almost full set of residues, some parity and side
of any given rank cut have small joint measure. The tolerance on holes
is uniform in the order and the cut. -/
theorem profinite_parity {ε : ℝ} (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {P : Set Residues}, MeasurableSet P → μ.real Pᶜ < η →
      ∀ {r : Residues → ℝ}, Measurable r → ResOrder P r →
        ∀ t : ℝ, ∃ (a : ZMod 2) (b : Bool), μ.real (paritySide r t a b) ≤ ε := by
  obtain ⟨B,big⟩ := exists_nat_gt (max 16 (16/ε))
  have b : 16 ≤ B := by exact_mod_cast (le_max_left _ _).trans big.le
  have bp : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have be : 16 < (B : ℝ)*ε := (div_lt_iff₀ ep).mp ((le_max_right _ _).trans_lt big)
  obtain ⟨K,hk,stable⟩ := Sampling.Masked.stable_parity b
  have kp : 0 < (K : ℝ) := by exact_mod_cast hk
  let δ := min (ε/2) (1/(K : ℝ))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨δ/2,by positivity,?_⟩
  intro P mp small r mr ord t
  by_contra! many
  let A (i : ZMod 2 × Bool) := paritySide r t i.1 i.2
  have ma (i) : MeasurableSet (A i) := paritySide_measurable mr _ _ _
  have h : 2 * μ.real Pᶜ < δ := by linarith
  obtain ⟨m,hm,x,hx,good⟩ := visits_many μ mp ma h ep.le
    (fun i ↦ many i.1 i.2) K
  have few : K * (Sampling.Masked.missing (residueWord ord x) m).card ≤ m := by
    rw [residue_missing]
    have le := (le_div_iff₀ kp).mp (show δ ≤ 1/(K : ℝ) from min_le_right _ _)
    have eq : (K : ℝ) * (visits Pᶜ (2*m) x : ℝ) ≤ m := by
      calc
        _ ≤ (K : ℝ) * ((m : ℝ) * δ) := mul_le_mul_of_nonneg_left hx.le kp.le
        _ = (m : ℝ) * (δ * K) := by ring
        _ ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) le
    exact_mod_cast eq
  obtain ⟨a,ha,b',tiny⟩ := stable _ t m hm few
  have bound := (good (residueMap 2 x + a,b')).trans
    (Nat.cast_le.mpr (residue_hits ord x m t a ha b'))
  have bad : (B : ℝ) * (Sampling.Masked.cell (residueWord ord x) m t a b').card <
      8 * (m : ℝ) := by exact_mod_cast tiny
  have prod : 8 ≤ (B : ℝ) * (ε - δ) := by
    have half : δ ≤ ε/2 := min_le_left _ _
    nlinarith
  apply bad.not_ge
  calc
    _ ≤ (B : ℝ) * (ε - δ) * m := mul_le_mul_of_nonneg_right prod (Nat.cast_nonneg _)
    _ = (B : ℝ) * (m * (ε - δ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound bp.le

end Erdos197.Limits

end

/-! ## Alignment -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem parity_alignment {P : Set Residues} {r : Residues → ℝ} {t : ℝ}
    {A : Set Residues} (ma : MeasurableSet A) (ha : μ.real A = 1/2)
    (cut : ∀ p ∈ P, p ∈ A ↔ r p < t) (a : ZMod 2) (b : Bool) :
    ∃ (d : ZMod 2) (E : Set Residues), MeasurableSet E ∧
      μ.real E ≤ 2 * (μ.real (paritySide r t a b) + μ.real Pᶜ) ∧
      ∀ p ∈ P, p ∉ E → (r p < t ↔ residueMap 2 p = d) := by
  have mass : μ.real (residueSet a) = 1/2 := by simpa using residue_mass μ a
  let H := if b then A else Aᶜ
  have mh : MeasurableSet H := by cases b; exact ma.compl; exact ma
  have hh : μ.real H = 1/2 := by
    cases b
    · change μ.real Aᶜ = 1/2
      rw [measureReal_compl ma,probReal_univ,ha]
      norm_num
    exact ha
  have inc : H ∩ residueSet a ⊆ paritySide r t a b ∪ Pᶜ := by
    rintro p ⟨hp,ep⟩
    by_cases inP : p ∈ P
    · refine .inl ⟨ep,?_⟩
      cases b
      · exact decide_eq_false_iff_not.mpr fun h ↦ hp ((cut p inP).mpr h)
      exact decide_eq_true (show r p < t from (cut p inP).mp hp)
    exact .inr inP
  obtain ⟨E,me,le,ok⟩ := disjoin_half mh (residue_measurable a) hh mass
  refine ⟨if b then 1-a else a,E,me,le.trans (mul_le_mul_of_nonneg_left
    ((measureReal_mono inc).trans (measureReal_union_le _ _)) (by norm_num)),?_⟩
  intro p hp out
  rw [← cut p hp]
  have h := ok p out
  cases b
  · change (p ∉ A ↔ residueMap 2 p ≠ a) at h
    exact not_iff_not.mp h
  change p ∈ A ↔ residueMap 2 p ≠ a at h
  exact h.trans ((show ∀ x y : ZMod 2, x ≠ y ↔ x = 1-y by decide) _ a)

end Erdos197.Limits

end

/-! ## Atomless Cut -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped Classical

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {r : X → ℝ}

def belowCut (r : X → ℝ) (t : ℝ) := {x | r x < t}

def levelMass (r : X → ℝ) (t : ℝ) : ℝ := μ.real (belowCut r t)

theorem level_limit (mr : Measurable r) {l : Filter ℝ} [l.IsCountablyGenerated]
    {A : Set X} (ma : MeasurableSet A) (lim : ∀ᵐ x ∂μ, ∀ᶠ t in l, r x < t ↔ x ∈ A) :
    Tendsto (levelMass μ r) l (𝓝 (μ.real A)) := by
  let F := fun t ↦ (belowCut r t).indicator (fun _ ↦ (1 : ℝ))
  let g := A.indicator (fun _ ↦ (1 : ℝ))
  have m (t) : MeasurableSet (belowCut r t) := measurableSet_lt mr measurable_const
  have lem : Tendsto (fun t ↦ ∫ x, F t x ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · exact Eventually.of_forall fun t ↦ (measurable_const.indicator (m t)).aestronglyMeasurable
    · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ by
        unfold F
        rw [Set.indicator]
        split <;> simp
    · exact integrable_const _
    filter_upwards [lim] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with t ht
    simp only [F,g,Set.indicator,belowCut,Set.mem_ofPred_eq,ht]
  unfold levelMass
  simpa only [F,g,integral_indicator (m _),integral_indicator ma,
    setIntegral_const,smul_eq_mul,mul_one] using lem

theorem continuous_level (mr : Measurable r) (na : ∀ a, ∀ᵐ x ∂μ, r x ≠ a) :
    Continuous (levelMass μ r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply level_limit μ mr (measurableSet_lt mr measurable_const)
  filter_upwards [na t] with x hx
  rcases hx.lt_or_gt with h|h
  · filter_upwards [lt_mem_nhds h] with s hs
    exact iff_of_true hs h
  filter_upwards [gt_mem_nhds h] with s hs
  exact iff_of_false (not_lt.mpr (le_of_lt hs)) h.not_gt

theorem atomless_cut (mr : Measurable r) (na : ∀ a, ∀ᵐ x ∂μ, r x ≠ a)
    {c : ℝ} (pos : 0 < c) (lt : c < μ.real Set.univ) :
    ∃ t : ℝ, μ.real (belowCut r t) = c := by
  have a : Tendsto (levelMass μ r) atBot (𝓝 0) := by
    rw [← measureReal_empty (μ := μ)]
    apply level_limit μ mr MeasurableSet.empty
    exact Eventually.of_forall fun x ↦ (eventually_le_atBot (r x)).mono
      fun _ h ↦ iff_of_false (not_lt.mpr h) (Set.notMem_empty _)
  have b : Tendsto (levelMass μ r) atTop (𝓝 (μ.real Set.univ)) := by
    apply level_limit μ mr MeasurableSet.univ
    exact Eventually.of_forall fun x ↦ (eventually_gt_atTop (r x)).mono
      fun _ h ↦ iff_of_true h (Set.mem_univ _)
  obtain ⟨u,hu⟩ := (a.eventually (gt_mem_nhds pos)).exists
  obtain ⟨v,hv⟩ := (b.eventually (lt_mem_nhds lt)).exists
  exact intermediate_value_univ u v (continuous_level μ mr na)
    (show c ∈ Set.Icc (levelMass μ r u) (levelMass μ r v) from
      ⟨le_of_lt hu,le_of_lt hv⟩)

end Erdos197.Limits

end

/-! ## Diffuse -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] {μ : Measure Residues} {P : Set Residues}
    {r : Residues → ℝ}

structure Diffuse (μ : Measure Residues) (P : Set Residues) (r : Residues → ℝ) : Prop where
  meas : MeasurableSet P
  mr : Measurable r
  ord : ResOrder P r
  na : ∀ a, ∀ᵐ p ∂μ, p ∈ P → r p ≠ a

theorem Diffuse.subset (o : Diffuse μ P r) {Q : Set Residues}
    (mq : MeasurableSet Q) (sub : Q ⊆ P) : Diffuse μ Q r := by
  refine ⟨mq,o.mr,?_,?_⟩
  · exact fun x hx z hz y hy ↦ o.ord x (sub hx) z (sub hz) y (sub hy)
  intro a
  filter_upwards [o.na a] with p hp
  exact fun h ↦ hp (sub h)

variable [BorelSpace Residues]

theorem parity_split (μ : Measure Residues) [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] [μ.Regular] {ε : ℝ} (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {P r}, Diffuse μ P r → μ.real Pᶜ < η →
      ∃ (Q : Set Residues) (a : ZMod 2) (t : ℝ), Q ⊆ P ∧ Diffuse μ Q r ∧
      μ.real Qᶜ < ε ∧ ∀ p ∈ Q, (r p < t ↔ residueMap 2 p = a) := by
  obtain ⟨δ,dp,small⟩ := profinite_parity μ (show 0 < ε/6 by positivity)
  refine ⟨min δ (min (ε/6) (1/2)),by positivity,?_⟩
  intro P r o near
  obtain ⟨h1,h2⟩ := lt_min_iff.mp near
  obtain ⟨hε,half⟩ := lt_min_iff.mp h2
  have big : 1/2 < (μ.restrict P).real Set.univ := by
    rw [measureReal_restrict_apply_univ]
    rw [measureReal_compl o.meas,probReal_univ] at half
    linarith
  have na (a) : ∀ᵐ p ∂μ.restrict P, r p ≠ a :=
    (ae_restrict_iff' o.meas).mpr (o.na a)
  obtain ⟨t,ht⟩ := atomless_cut (μ.restrict P) o.mr na (by norm_num) big
  have mt : MeasurableSet (belowCut r t) := measurableSet_lt o.mr measurable_const
  rw [measureReal_restrict_apply mt] at ht
  obtain ⟨a,b,low⟩ := small o.meas h1 o.mr o.ord t
  obtain ⟨d,E,me,le,eq⟩ := parity_alignment (P := P) (r := r) (t := t)
    (mt.inter o.meas) ht (fun _ hp ↦ ⟨And.left,fun h ↦ ⟨h,hp⟩⟩) a b
  refine ⟨P ∩ Eᶜ,d,t,Set.inter_subset_left,o.subset (o.meas.inter me.compl)
    Set.inter_subset_left,?_,fun p hp ↦ eq p hp.1 hp.2⟩
  rw [Set.compl_inter,compl_compl]
  apply lt_of_le_of_lt (measureReal_union_le _ _)
  linarith

end Erdos197.Limits

end

/-! ## Dense Cell -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues] {μ : Measure Residues}
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.Regular]

/-- A positive set fills at least one residue class to arbitrary relative precision. -/
theorem dense_cell {P : Set Residues} (mp : MeasurableSet P) (pos : 0 < μ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : ℕ) (hd : NeZero d) (r : ZMod d),
      μ.real ({p | @residueMap d hd p = r} ∩ Pᶜ) < δ / d := by
  let F := Pᶜ.indicator (fun _ ↦ (1 : ℝ))
  have mf : Measurable F := measurable_const.indicator mp.compl
  have hf : Integrable F μ := (integrable_const _).indicator mp.compl
  by_contra! bad
  have a : ∀ᵐ p ∂μ, 0 < F p := by
    apply cell_positive mf hf hδ
    intro d inst r
    let B := {p | residueMap d p = r}
    have mb : MeasurableSet B := (residue_continuous d).measurable (measurableSet_singleton r)
    have eq : (fun p ↦ F p * cell r p) = (B ∩ Pᶜ).indicator (fun _ ↦ (1 : ℝ)) := by
      funext p
      by_cases hp : p ∈ P <;> by_cases e : residueMap d p = r <;>
        simp [F,B,cell,hp,e]
    rw [eq,integral_indicator (mb.inter mp.compl),setIntegral_const,smul_eq_mul,mul_one]
    exact bad d inst r
  apply pos.ne'
  apply measure_mono_null _ (ae_iff.mp a)
  intro p hp
  simp [F,hp]

end Erdos197.Limits

end

/-! ## Residue Scale -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory

/-- Reindex the class b modulo d by z. -/
def rescale (d b : ℕ) (z : Residues) := b • generator + d • z

theorem rescale_continuous (d b : ℕ) : Continuous (rescale d b) :=
  continuous_const.add (continuous_const_smul d)

theorem rescale_ap (d b : ℕ) (x z : Residues) :
    rescale d b (2 • z - x) = 2 • rescale d b z - rescale d b x := by
  simp only [rescale,two_smul,smul_sub,smul_add]
  abel

variable (d : ℕ) [NeZero d]

theorem d_read (p : Residues) (x : ℚ) :
    evaluate (x / (d : ℚ)) (d • p) = evaluate x p := by
  rw [map_nsmul]
  change d • readChar p (x / d) = readChar p x
  rw [← map_nsmul,nsmul_eq_mul,mul_comm,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]

theorem d_range (p : Residues) (e : residueMap d p = 0) : ∃ z : Residues, d • z = p := by
  have eq : readChar p (1/(d : ℚ)) = 0 := by
    change evaluate (1/(d : ℚ)) p = 0
    rw [← residue_eval,e,map_zero]
  let z : Residues := ⟨fun x ↦ readChar p (x / d),eq,fun x y ↦ by simp only [add_div,map_add]⟩
  refine ⟨z,characters_ext fun x ↦ ?_⟩
  rw [map_nsmul]
  change d • readChar p (x / d) = readChar p x
  rw [← map_nsmul,nsmul_eq_mul,mul_comm,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]

theorem rescale_injective (b : ℕ) : Function.Injective (rescale d b) := by
  intro p q e
  have a := add_left_cancel (show b • generator + d • p = b • generator + d • q from e)
  apply characters_ext
  intro x
  rw [← d_read d p x,← d_read d q x,a]

theorem rescale_mod (b : ℕ) (z : Residues) : residueMap d (rescale d b z) = b := by
  rw [rescale,map_add,map_nsmul,map_nsmul,residue_generator,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,ZMod.natCast_self,zero_mul,add_zero]

theorem rescale_range (b : ℕ) (x : Residues) :
    residueMap d x = b ↔ ∃ z, rescale d b z = x := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := d_range d (x - b • generator) (by
      rw [map_sub,h,map_nsmul,residue_generator,nsmul_eq_mul,mul_one,sub_self])
    exact ⟨z,by rw [rescale,hz]; abel⟩
  rintro ⟨z,rfl⟩
  exact rescale_mod d b z

end Erdos197.Limits

end

/-! ## Rescale Map -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter
open scoped ENNReal

variable [MeasurableSpace Residues] [BorelSpace Residues]
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (d : ℕ) [NeZero d] (b : ℕ)

theorem rescale_map :
    μ (residueSet (b : ZMod d)) • μ.map (rescale d b) = μ.restrict (residueSet (b : ZMod d)) := by
  let C := residueSet (b : ZMod d)
  have mc : MeasurableSet C := residue_measurable _
  have stay (x y : Residues) : d • x + y ∈ C ↔ y ∈ C := by
    change residueMap d (d • x + y) = b ↔ residueMap d y = b
    rw [map_add,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,zero_add]
  ext B mb
  let V := {p : Residues × Residues | d • p.1 + p.2 ∈ B}
  have mv : MeasurableSet V :=
    (((continuous_const_smul d).comp continuous_fst).add continuous_snd).measurable mb
  have mt := (rescale_continuous d b).measurable
  trans (μ.prod (μ.restrict C)) V
  · rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply mt mb,mul_comm,
      Measure.prod_apply_symm mv,← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem mc] with y hy
    obtain ⟨z,rfl⟩ := (rescale_range d b y).mp hy
    rw [← (measurePreserving_add_left μ z).measure_preimage (mt mb).nullMeasurableSet]
    congr 1
    ext x
    change rescale d b (z+x) ∈ B ↔ d • x + rescale d b z ∈ B
    rw [rescale,rescale,smul_add,← add_assoc,add_comm _ (d • x)]
  rw [Measure.prod_apply mv,Measure.restrict_apply mb]
  trans ∫⁻ _ : Residues, μ (B ∩ C) ∂μ
  · apply lintegral_congr
    intro x
    rw [Measure.restrict_apply (measurable_prodMk_left mv),
      ← (measurePreserving_add_left μ (d • x)).measure_preimage (mb.inter mc).nullMeasurableSet]
    congr 1
    ext y
    change (d • x + y ∈ B ∧ y ∈ C) ↔ (d • x + y ∈ B ∧ d • x + y ∈ C)
    rw [stay]
  simp [C]

theorem rescale_mass {A : Set Residues} (ma : MeasurableSet A) :
    μ.real (rescale d b ⁻¹' A) = d * μ.real (A ∩ residueSet (b : ZMod d)) := by
  have e := congrArg (fun ν : Measure Residues ↦ (ν A).toReal) (rescale_map μ d b)
  change ((μ (residueSet (b : ZMod d)) • μ.map (rescale d b)) A).toReal =
    (μ.restrict (residueSet (b : ZMod d)) A).toReal at e
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (rescale_continuous d b).measurable ma,
    Measure.restrict_apply ma,ENNReal.toReal_mul] at e
  change μ.real (residueSet (b : ZMod d)) * μ.real (rescale d b ⁻¹' A) =
    μ.real (A ∩ residueSet (b : ZMod d)) at e
  rw [residue_mass,one_div] at e
  rw [← e,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)),one_mul]

theorem rescale_le {A : Set Residues} (ma : MeasurableSet A) :
    μ.real (rescale d b ⁻¹' A) ≤ d * μ.real A := by
  rw [rescale_mass μ d b ma]
  exact mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) (Nat.cast_nonneg _)

theorem rescale_embedding : MeasurableEmbedding (rescale d b) :=
  ((rescale_continuous d b).isClosedEmbedding (rescale_injective d b)).measurableEmbedding

theorem rescale_image_mass {A : Set Residues} (ma : MeasurableSet A) :
    μ.real (rescale d b '' A) = μ.real A / d := by
  have e := rescale_mass μ d b ((rescale_embedding d b).measurableSet_image' ma)
  have inc : rescale d b '' A ⊆ residueSet (b : ZMod d) := by
    rintro _ ⟨p,_,rfl⟩
    exact rescale_mod d b p
  rw [Set.preimage_image_eq _ (rescale_injective d b),Set.inter_eq_self_of_subset_left inc] at e
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne d)),mul_comm]
  exact e.symm

end Erdos197.Limits

end

/-! ## Rescale Diffuse -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues] {μ : Measure Residues}
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {P : Set Residues} {r : Residues → ℝ}

theorem rescale_ae (d : ℕ) [NeZero d] (b : ℕ) {H : Residues → Prop} (h : ∀ᵐ x ∂μ, H x) :
    ∀ᵐ z ∂μ, H (rescale d b z) := by
  obtain ⟨N,sub,mn,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have le := rescale_le μ d b mn
  rw [show μ.real N = 0 from (measureReal_eq_zero_iff).mpr zero,mul_zero] at le
  have null := (measureReal_eq_zero_iff).mp (le_antisymm le measureReal_nonneg)
  apply ae_iff.mpr
  apply measure_mono_null _ null
  intro z hz
  exact sub (show ¬ H (rescale d b z) from hz)

theorem Diffuse.zoom (o : Diffuse μ P r) (d : ℕ) [NeZero d] (b : ℕ) :
    Diffuse μ (rescale d b ⁻¹' P) (r ∘ rescale d b) := by
  have m := (rescale_continuous d b).measurable
  refine ⟨m o.meas,o.mr.comp m,?_,fun a ↦ rescale_ae d b (o.na a)⟩
  intro x hx z hz y hy e
  exact o.ord _ hx _ hz _ hy (by rw [e,rescale_ap])

theorem dense_rescale [μ.Regular] (mp : MeasurableSet P) (pos : 0 < μ P)
    {δ : ℝ} (dp : 0 < δ) :
    ∃ (d : ℕ) (b : ℕ), 0 < d ∧ b < d ∧ μ.real (rescale d b ⁻¹' P)ᶜ < δ := by
  obtain ⟨d,hd,a,small⟩ := dense_cell mp pos dp
  refine ⟨d,a.val,NeZero.pos d,a.val_lt,?_⟩
  have hp : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  rw [← Set.preimage_compl,rescale_mass μ d a.val mp.compl,ZMod.natCast_zmod_val,
    Set.inter_comm,mul_comm]
  exact (lt_div_iff₀ hp).mp small

end Erdos197.Limits

end

/-! ## Res Order Join -/

noncomputable section
namespace Erdos197.Limits

theorem rescale_comp (d b q a : ℕ) (x : Residues) :
    rescale d b (rescale q a x) = rescale (d*q) (b+d*a) x := by
  simp only [rescale,smul_add,add_smul,mul_smul,add_assoc]

theorem split_rescale (q i : ℕ) (x : Residues) :
    rescale 2 (i%2) (rescale q (i/2) x) = rescale (2*q) i x := by
  rw [rescale_comp,Nat.mod_add_div]

variable {q : ℕ}

def ResSorted (P : Set Residues) (r : Residues → ℝ) (a : Code q) : Prop :=
  ∀ i x, rescale q i x ∈ P → ∀ j y, rescale q j y ∈ P →
    a.idx i < a.idx j → r (rescale q i x) < r (rescale q j y)

theorem ResSorted.subset {P Q : Set Residues} {r : Residues → ℝ}
    {a : Code q} (h : ResSorted P r a) (le : Q ⊆ P) : ResSorted Q r a :=
  fun i x hx j y hy ↦ h i x (le hx) j y (le hy)

theorem ResSorted.at_mod [NeZero q] {P : Set Residues} {r : Residues → ℝ}
    {a : Code q} (h : ResSorted P r a) {i j : ℕ} {x y : Residues}
    (hx : x ∈ P) (hy : y ∈ P) (xi : residueMap q x = i) (yj : residueMap q y = j)
    (lt : a.idx i < a.idx j) : r x < r y := by
  obtain ⟨u,rfl⟩ := (rescale_range q i x).mp xi
  obtain ⟨v,rfl⟩ := (rescale_range q j y).mp yj
  exact h _ u hx _ v hy lt

theorem res_join {P : Set Residues} {r : Residues → ℝ}
    (b : ℕ) (hb : b < 2) (a : ℕ → Code q)
    (root : ∀ x ∈ P, residueMap 2 x = b → ∀ y ∈ P, residueMap 2 y ≠ b → r x < r y)
    (kids : ∀ i < 2, ResSorted (rescale 2 i ⁻¹' P) (r ∘ rescale 2 i) (a i)) :
    ResSorted P r (Code.join a b hb) := by
  intro i x hx j y hy rel
  have same (d : ℕ) (xi : i%2 = d) (yj : j%2 = d)
      (lt : (a d).idx (i/2) < (a d).idx (j/2)) :
      r (rescale (2*q) i x) < r (rescale (2*q) j y) := by
    have u := split_rescale q i x
    have v := split_rescale q j y
    rw [xi] at u
    rw [yj] at v
    rw [← u] at hx ⊢
    rw [← v] at hy ⊢
    exact kids d (by omega) _ x hx _ y hy lt
  change Code.label a b i < Code.label a b j at rel
  unfold Code.label at rel
  by_cases e : i%2 = b
  · by_cases f : j%2 = b
    · rw [if_pos e,if_pos f] at rel
      exact same b e f rel
    refine root _ hx ?_ _ hy ?_
    · rw [← split_rescale,rescale_mod,e]
    · rw [← split_rescale,rescale_mod]
      intro g
      have v := congrArg ZMod.val g
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide : 0 < 2)),
        ZMod.val_natCast_of_lt hb] at v
      exact f v
  · by_cases f : j%2 = b
    · rw [if_neg e,if_pos f] at rel
      have := (a b).bound (j/2)
      omega
    rw [if_neg e,if_neg f,Nat.add_lt_add_iff_left] at rel
    exact same (1-b) (by omega) (by omega) rel

end Erdos197.Limits

end

/-! ## Profinite Tree -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem trim_children {P : Set Residues} (mp : MeasurableSet P)
    {Q : ℕ → Set Residues} (mq : ∀ i, MeasurableSet (Q i))
    {ε : ℝ} (hp : μ.real Pᶜ < ε) (hq : ∀ i, μ.real (Q i)ᶜ < ε) :
    ∃ R ⊆ P, MeasurableSet R ∧ μ.real Rᶜ < ε+ε ∧
      ∀ i < 2, rescale 2 i ⁻¹' R ⊆ Q i := by
  let E (i : ℕ) := rescale 2 i '' (Q i)ᶜ
  have me (i) : MeasurableSet (E i) :=
    (rescale_embedding 2 i).measurableSet_image' (mq i).compl
  have small (i) : μ.real (E i) < ε/2 := by
    unfold E
    rw [rescale_image_mass μ 2 i (mq i).compl,Nat.cast_ofNat]
    exact div_lt_div_of_pos_right (hq i) (by norm_num)
  refine ⟨P ∩ (E 0 ∪ E 1)ᶜ,Set.inter_subset_left,mp.inter ((me 0).union (me 1)).compl,?_,?_⟩
  · rw [Set.compl_inter,compl_compl]
    have le := (measureReal_union_le (μ := μ) Pᶜ (E 0 ∪ E 1)).trans
      (add_le_add le_rfl (measureReal_union_le _ _))
    exact lt_of_le_of_lt le (by linarith [small 0,small 1])
  intro i hi z hz
  by_contra bad
  apply hz.2
  have hit : rescale 2 i z ∈ E i := ⟨z,bad,rfl⟩
  rcases (show i = 0 ∨ i = 1 by omega) with e|e <;> subst i
  · exact .inl hit
  exact .inr hit

theorem profinite_tree (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    [μ.Regular] (h : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {P r}, Diffuse μ P r → μ.real Pᶜ < η →
      ∃ (Q : Set Residues) (a : Code (2^h)), Q ⊆ P ∧ MeasurableSet Q ∧
        μ.real Qᶜ < ε ∧ ResSorted Q r a := by
  induction h generalizing ε with
  | zero =>
    refine ⟨ε,ep,?_⟩
    intro P r o hp
    refine ⟨P,Code.unit,Set.Subset.refl _,o.meas,hp,?_⟩
    exact fun _ _ _ _ _ _ e ↦ False.elim ((Nat.lt_irrefl 0) e)
  | succ h ih =>
    obtain ⟨α,pa,kid⟩ := ih (ε := ε/2) (by positivity)
    obtain ⟨β,pb,base⟩ := parity_split μ (ε := ε/2) (by positivity)
    rw [pow_succ']
    refine ⟨min (α/2) β,by positivity,?_⟩
    intro P r o hp
    obtain ⟨l,u⟩ := lt_min_iff.mp hp
    obtain ⟨T,b,t,sub,ot,near,eq⟩ := base o u
    have kn (i : ℕ) : μ.real (rescale 2 i ⁻¹' P)ᶜ < α := by
      have a := rescale_le μ 2 i o.meas.compl
      rw [Set.preimage_compl,Nat.cast_ofNat] at a
      linarith
    choose Q a _sub mq hq sq using fun i ↦ kid (o.zoom 2 i) (kn i)
    obtain ⟨R,rt,mr,er,good⟩ := trim_children ot.meas mq near hq
    have hb := b.val_lt
    refine ⟨R,Code.join a b.val hb,rt.trans sub,mr,by linarith,?_⟩
    refine res_join b.val hb a ?_ (fun i hi ↦ (sq i).subset (good i hi))
    intro x hx bx y hy by'
    rw [ZMod.natCast_zmod_val] at bx by'
    exact ((eq x (rt hx)).mpr bx).trans_le
      (not_lt.mp fun h ↦ by' ((eq y (rt hy)).mp h))

end Erdos197.Limits

end

/-! ## Compact Graph -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues] {μ : Measure Residues}
    [IsProbabilityMeasure μ] {P : Set Residues} {r : Residues → ℝ}

theorem compact_graph (mp : MeasurableSet P) (mr : Measurable r)
    {ε : ℝ} (near : μ.real Pᶜ < ε) (eps : ε < 1) :
    ∃ Q ⊆ P, MeasurableSet Q ∧ μ.real Qᶜ < ε ∧
      ∀ F : Set Residues, IsClosed F → IsCompact (r '' (Q ∩ F)) := by
  let G := fun x ↦ (x,r x)
  have mg : Measurable G := measurable_id.prodMk mr
  let A := {z : Residues × ℝ | z.1 ∈ P ∧ r z.1 = z.2}
  have ma : MeasurableSet A := (measurable_fst mp).inter
    (measurableSet_eq_fun (mr.comp measurable_fst) measurable_snd)
  let ν := μ.map G
  let _ : TopologicalSpace.PseudoMetrizableSpace (Residues × ℝ) :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  let _ : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have ea : ν A = μ P := by
    rw [show ν = μ.map G from rfl,Measure.map_apply mg ma]
    simp [G,A,Set.preimage]
  have pos : ENNReal.ofReal (1-ε) < ν A := by
    rw [ea,ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr eps.le) (measure_ne_top μ _)]
    rw [measureReal_compl mp,probReal_univ] at near
    change 1-ε < μ.real P
    linarith
  obtain ⟨K,ka,hk,pk⟩ := ma.exists_lt_isCompact_of_ne_top (measure_ne_top ν _) pos
  let Q := G ⁻¹' K
  have mq : MeasurableSet Q := mg hk.measurableSet
  refine ⟨Q,fun x hx ↦ (ka hx).1,mq,?_,?_⟩
  · change ENNReal.ofReal (1-ε) < μ.map G K at pk
    rw [Measure.map_apply mg hk.measurableSet,ENNReal.ofReal_lt_iff_lt_toReal
      (sub_nonneg.mpr eps.le) (measure_ne_top μ _)] at pk
    change 1-ε < μ.real Q at pk
    rw [measureReal_compl mq,probReal_univ]
    linarith
  intro F hF
  have eq : r '' (Q ∩ F) = Prod.snd '' (K ∩ (Prod.fst ⁻¹' F)) := by
    ext t
    constructor
    · rintro ⟨x,⟨hx,hf⟩,rfl⟩
      exact ⟨G x,⟨hx,hf⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨hx,hf⟩,rfl⟩
    have e : r x = y := (ka hx).2
    refine ⟨x,⟨?_,hf⟩,e⟩
    change (x,r x) ∈ K
    rwa [e]
  rw [eq]
  exact (hk.inter_right (hF.preimage continuous_fst)).image continuous_snd

end Erdos197.Limits

end

/-! ## Rational Bins -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

theorem separate_compacts {A B : Set ℝ} (ca : IsCompact A) (cb : IsCompact B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    ∃ t : ℚ, (∀ x ∈ A, x < t) ∧ ∀ y ∈ B, (t : ℝ) < y := by
  by_cases ha : A.Nonempty
  · obtain ⟨x,hx,mx⟩ := ca.exists_isMaxOn ha continuousOn_id
    by_cases hb : B.Nonempty
    · obtain ⟨y,hy,my⟩ := cb.exists_isMinOn hb continuousOn_id
      obtain ⟨t,l,r⟩ := exists_rat_btwn (sep x hx y hy)
      refine ⟨t,fun z hz ↦ ?_,fun z hz ↦ ?_⟩
      · exact lt_of_le_of_lt (mx hz) l
      exact lt_of_lt_of_le r (my hz)
    obtain ⟨t,ht⟩ := exists_rat_gt x
    exact ⟨t,fun _ hz ↦ lt_of_le_of_lt (mx hz) ht,fun z hz ↦ (hb ⟨z,hz⟩).elim⟩
  obtain ⟨u,hu⟩ := cb.bddBelow
  obtain ⟨t,ht⟩ := exists_rat_lt u
  exact ⟨t,fun z hz ↦ (ha ⟨z,hz⟩).elim,fun _ hz ↦ lt_of_lt_of_le ht (hu hz)⟩

theorem rational_order {ι : Type} [Finite ι] {K : ι → Set ℝ}
    (ck : ∀ i, IsCompact (K i)) (f : ι → ℕ)
    (lt : ∀ i j, f i < f j → ∀ x ∈ K i, ∀ y ∈ K j, x < y) :
    ∃ lo hi : ι → ℚ, (∀ i, ∀ x ∈ K i, (lo i : ℝ) < x ∧ x < hi i) ∧
      ∀ i j, f i < f j → hi i < lo j := by
  let L (j) := ⋃ i : {i // f i < f j}, K i
  have left (j) : ∃ t : ℚ, (∀ x ∈ L j, x < t) ∧ ∀ y ∈ K j, (t : ℝ) < y := by
    refine separate_compacts (isCompact_iUnion fun i ↦ ck i.val) (ck j) ?_
    intro x hx
    obtain ⟨i,hx⟩ := Set.mem_iUnion.mp hx
    exact lt _ _ i.property x hx
  choose lo lower inside using left
  let R (i) := ⋃ j : {j // f i < f j}, ({(lo j : ℝ)} : Set ℝ)
  have right (i) : ∃ t : ℚ, (∀ x ∈ K i, x < t) ∧ ∀ y ∈ R i, (t : ℝ) < y := by
    refine separate_compacts (ck i) (isCompact_iUnion fun _ ↦ isCompact_singleton) ?_
    intro x hx y hy
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    have e : y = (lo j : ℝ) := hj
    rw [e]
    exact lower _ _ (Set.mem_iUnion.mpr ⟨⟨i,j.property⟩,hx⟩)
  choose hi above gap using right
  refine ⟨lo,hi,fun i x hx ↦ ⟨inside i x hx,above i x hx⟩,?_⟩
  intro i j h
  have e := gap i (lo j) (Set.mem_iUnion.mpr ⟨⟨j,h⟩,rfl⟩)
  exact_mod_cast e

variable {q : ℕ} [NeZero q]

structure Bins (a : Code q) where
  lo : ZMod q → ℚ
  hi : ZMod q → ℚ
  gap : ∀ i j : ZMod q, a.idx i.val < a.idx j.val → hi i < lo j

def Bins.fits {a : Code q} (B : Bins a) (i : ZMod q) (s : ℝ) : Prop :=
  (B.lo i : ℝ) < s ∧ s < B.hi i

theorem ResSorted.rational {P : Set Residues} {r : Residues → ℝ} {a : Code q}
    (o : ResSorted P r a)
    (compact : ∀ F : Set Residues, IsClosed F → IsCompact (r '' (P ∩ F))) :
    ∃ B : Bins a, ∀ x ∈ P, B.fits (residueMap q x) (r x) := by
  have ck (i : ZMod q) := compact (residueSet i) (residue_clopen i).isClosed
  obtain ⟨lo,hi,ok,gap⟩ := rational_order ck (fun i ↦ a.idx i.val) (by
    rintro i j h _ ⟨x,⟨hx,bx⟩,rfl⟩ _ ⟨y,⟨hy,by'⟩,rfl⟩
    exact o.at_mod (i := i.val) (j := j.val) hx hy (by rw [ZMod.natCast_zmod_val]; exact bx)
      (by rw [ZMod.natCast_zmod_val]; exact by') h)
  exact ⟨⟨lo,hi,gap⟩,fun x hx ↦ ok (residueMap q x) _ ⟨x,⟨hx,rfl⟩,rfl⟩⟩

end Erdos197.Limits

end

/-! ## Binned -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] [μ.Regular]
    {K : Type} [MeasurableSpace K] {κ : Kernel (ℝ × Residues × K) Label}
    {π : Measure K} {J : Set ℝ}

/-- One progression works for both colours. On a large set of rescaled
coordinates the fixed ranks lie strictly inside disjoint rational bins. -/
structure Binned (patch : Patch κ π μ J) (d b q : ℕ) [NeZero q] (ε : ℝ) where
  Q : Set Residues
  meas : MeasurableSet Q
  near : μ.real Qᶜ < ε
  good : ∀ z ∈ Q, rescale d b z ∈ patch.P
  code : Bool → Code q
  bins : ∀ c, Bins (code c)
  fit : ∀ c z, z ∈ Q → (bins c).fits (residueMap q z) (patch.r c (rescale d b z))

theorem Patch.bin_tolerance (patch : Patch κ π μ J) (h : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d b : ℕ), 0 < d → μ.real (rescale d b ⁻¹' patch.P)ᶜ < δ →
      Nonempty (Binned patch d b (2^h) ε) := by
  let ξ := min (ε/2) (1/2)
  have xp : 0 < ξ := by unfold ξ; positivity
  have xl : ξ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨δ,dp,tree⟩ := profinite_tree μ h xp
  refine ⟨δ,dp,?_⟩
  intro d b hd near
  let _ : NeZero d := ⟨hd.ne'⟩
  let P := rescale d b ⁻¹' patch.P
  let f (c) := patch.r c ∘ rescale d b
  have diffuse (c) : Diffuse μ patch.P (patch.r c) :=
    ⟨patch.meas,patch.mr c,patch.order c,patch.null c⟩
  have one (c) : ∃ (U : Set Residues) (a : Code (2^h)) (B : Bins a),
      U ⊆ P ∧ MeasurableSet U ∧ μ.real Uᶜ < ξ ∧
        ∀ z ∈ U, B.fits (residueMap (2^h) z) (f c z) := by
    have o := (diffuse c).zoom d b
    obtain ⟨T,a,sub,mt,pt,ord⟩ := tree o near
    obtain ⟨U,ut,mu,pu,compact⟩ := compact_graph mt o.mr pt xl
    obtain ⟨B,ok⟩ := (ord.subset ut).rational compact
    exact ⟨U,a,B,ut.trans sub,mu,pu,ok⟩
  choose U a B sub m nearU fits using one
  refine ⟨⟨U true ∩ U false,(m true).inter (m false),?_,
    fun _ hz ↦ sub true hz.1,a,B,?_⟩⟩
  · rw [Set.compl_inter]
    have bound : ξ ≤ ε/2 := min_le_left _ _
    apply lt_of_le_of_lt (measureReal_union_le _ _)
    linarith [nearU true,nearU false]
  intro c z hz
  exact fits c z (by cases c; exact hz.2; exact hz.1)

/-- All prescribed depths work on the same arithmetic progression. -/
theorem Patch.many_bins (patch : Patch κ π μ J) (j : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ d b : ℕ, 0 < d ∧ b < d ∧
      ∀ h ≤ j, Nonempty (Binned patch d b (2^h) ε) := by
  choose δ pos get using fun h ↦ patch.bin_tolerance h ep
  obtain ⟨i,_,best⟩ := (Finset.range (j+1)).exists_min_image δ
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨d,b,hd,hb,near⟩ := dense_rescale patch.meas patch.pos (pos i)
  refine ⟨d,b,hd,hb,?_⟩
  intro h hj
  exact get h d b hd (near.trans_le (best h (Finset.mem_range.mpr (by omega))))

end Erdos197.Limits

end

/-! ## Class Error -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues]
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (d : ℕ) [NeZero d] (b : ℕ) (q : ℕ) [NeZero q] (i : ℕ)

theorem class_error {F : Residues → ℝ} (int : Integrable F μ) {C L : ℝ}
    (bound : ∀ x, |F x - C| ≤ L) (lp : 0 ≤ L)
    {Q : Set Residues} (mq : MeasurableSet Q)
    (same : ∀ᵐ x ∂μ, ∀ z ∈ Q, rescale d b z = x → residueMap q z = i → F x = C) :
    |(∫ x in residueSet ((↑(b+d*i) : ZMod (d*q))), F x ∂μ) - C / (d*q : ℕ)| ≤
      L * μ.real Qᶜ / d := by
  let A := residueSet ((↑(b+d*i) : ZMod (d*q)))
  let E := rescale d b '' Qᶜ
  have ma : MeasurableSet A := residue_measurable _
  have me : MeasurableSet E := (rescale_embedding d b).measurableSet_image' mq.compl
  have eq : C / (d*q : ℕ) = ∫ _ in A, C ∂μ := by
    rw [setIntegral_const,smul_eq_mul]
    unfold A
    rw [residue_mass,one_div,div_eq_mul_inv]
    exact mul_comm _ _
  rw [eq,← integral_sub int.integrableOn (integrable_const _),← Real.norm_eq_abs]
  have cost := ((integrable_const (μ := μ) L).indicator me)
  apply le_trans (norm_integral_le_integral_norm _)
  apply le_trans (integral_mono_ae (int.integrableOn.sub (integrable_const _)).norm
    cost.integrableOn ?_)
  · apply le_trans (setIntegral_le_integral cost
      (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ lp) _))
    rw [integral_indicator me,setIntegral_const,smul_eq_mul]
    unfold E
    rw [rescale_image_mass μ d b mq.compl]
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem ma,ae_restrict_of_ae same] with x hx e
  change ‖F x-C‖ ≤ E.indicator (fun _ ↦ L) x
  rw [Real.norm_eq_abs]
  by_cases bad : x ∈ E
  · rw [Set.indicator_of_mem bad]
    exact bound x
  obtain ⟨u,hu⟩ := (rescale_range (d*q) (b+d*i) x).mp hx
  have he := (rescale_comp d b q i u).trans hu
  have good : rescale q i u ∈ Q := Classical.byContradiction fun h ↦ bad ⟨_,h,he⟩
  rw [e _ good he (rescale_mod q i u),sub_self,abs_zero,Set.indicator_of_notMem bad]

end Erdos197.Limits

end

/-! ## Fixed Area -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

def tripleRange (J : Set ℝ) (a b : ℚ) : Prop :=
  ∀ t ∈ Set.Ioo (a : ℝ) b, t ∈ J ∧ 2*t ∈ J ∧ 4*t ∈ J

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ]
    {π : Measure K} [IsProbabilityMeasure π]
    {J : Set ℝ} {p q : Residues}

theorem SameMean.local_eq (h : SameMean κ π J p q) {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (sub : tripleRange J a b) (c : Bool) :
    localTime κ π a b c p = localTime κ π a b c q := by
  rw [localTime_mix,localTime_mix]
  have inc : Set.Ioo (a : ℝ) (b : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
    fun _ ht ↦ ha.trans_lt ht.1
  apply integral_congr_ae
  unfold SameMean at h
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    h.filter_mono (ae_mono (Measure.restrict_mono inc le_rfl))] with t ht e
  obtain ⟨u,v,w⟩ := sub t ht
  exact e u v w c

variable [AddCommGroup K] {W : Set (ℝ × Residues × K)} {ν : Measure (ℝ × Residues × K)}

theorem Sections.fixed_area (s : Sections κ ν W)
    (good : atResidue π W p) (T : Test) (ha : 0 ≤ (T.start : ℝ))
    (sub : tripleRange J T.start T.stop)
    {r : ℝ} (h : FixedRank κ π T.color p J r)
    (fit : r ∈ Set.Ioo (T.lo : ℝ) T.hi) :
    T.area κ π p = localTime κ π T.start T.stop T.color p := by
  rw [Test.area_on,localTime]
  unfold atResidue at good
  unfold FixedRank at h
  have ae : ∀ᵐ z ∂π.prod positiveTime, (z.2,p,z.1) ∈ W ∧
      (z.2 ∈ J → 0 < share κ T.color (z.2,p,z.1) → rating κ T.color (z.2,p,z.1) = r) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (good.and h)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ae] with k hk
  have inc : Set.Ioo (T.start : ℝ) (T.stop : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
    fun _ ht ↦ ha.trans_lt ht.1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    hk.filter_mono (ae_mono (Measure.restrict_mono inc le_rfl))] with t ht pair
  by_cases pos : 0 < share κ T.color (t,p,k)
  · exact s.test_prob pair.1 T ht ((pair.2 (sub t ht).1 pos).symm ▸ fit)
  apply le_antisymm
  · exact measureReal_mono (fun l hl ↦ hl.2.2.1)
  exact (not_lt.mp pos).trans (T.prob_bounds κ _).1

end Erdos197.Limits

end

/-! ## Bin Area -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {K : Type} [MeasurableSpace K] [AddCommGroup K] [TopologicalSpace K]
    [T2Space K] [SecondCountableTopology K] [CompactSpace K] [BorelSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ]
    {π : Measure K} [IsProbabilityMeasure π] {J : Set ℝ}
    {patch : Patch κ π μ J} {d b q : ℕ} [NeZero d] [NeZero q] {ε : ℝ}

theorem Binned.area_estimate (B : Binned patch d b q ε)
    {W : Set (ℝ × Residues × K)} (s : Sections κ (positiveLaw (μ.prod π)) W)
    (i : ℕ) (T : Test) (start : 0 ≤ (T.start : ℝ)) (ord : (T.start : ℝ) ≤ T.stop)
    (sub : tripleRange J T.start T.stop)
    (fit : T = timeTest T.start T.stop T.color ∨
      ∀ z ∈ B.Q, residueMap q z = i →
        patch.r T.color (rescale d b z) ∈ Set.Ioo (T.lo : ℝ) T.hi) :
    |(∫ p in residueSet ((↑(b+d*i) : ZMod (d*q))), T.area κ π p ∂μ) -
        localTime κ π T.start T.stop T.color patch.ref / (d*q : ℕ)| ≤
      ((T.stop : ℝ) - T.start) * ε / d := by
  let F := timeTest T.start T.stop T.color
  have full (p) : F.area κ π p = localTime κ π T.start T.stop T.color p :=
    (localTime_eq κ π T.start T.stop T.color p).symm
  have span := sub_nonneg.mpr ord
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left B.near.le span) (Nat.cast_nonneg d))
  refine class_error μ d b q i (T.area_integrable κ π μ) ?bound span B.meas ?same
  case same =>
    have h := (ae_restrict_iff' patch.meas).mp patch.same
    filter_upwards [atResidue_full s.meas s.full,h] with p good same
    intro z hz e zi
    subst p
    have hp := B.good z hz
    rw [(same hp).local_eq start sub]
    rcases fit with time|box
    · exact (congrArg (fun U : Test ↦ U.area κ π (rescale d b z)) time).trans (full _)
    exact s.fixed_area good T start sub (patch.fixed _ hp _) (box z hz zi)
  intro p
  have a := T.area_bounds κ π p ord
  have v := F.area_bounds κ π patch.ref (show (F.start : ℝ) ≤ F.stop from ord)
  rw [full] at v
  change 0 ≤ localTime κ π T.start T.stop T.color patch.ref ∧
    localTime κ π T.start T.stop T.color patch.ref ≤ (T.stop : ℝ) - T.start at v
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Erdos197.Limits

end

/-! ## Area Scale -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

theorem area_scale {s D R A C L ε : ℝ} (hp : 0 < s) (hd : 0 < D) (hr : 0 < R)
    (h : |A - C / (D*R)| ≤ s * L * ε / D) :
    |(D*R)/s * A - C/s| ≤ R*L*ε := by
  have p : 0 ≤ D*R/s := by positivity
  rw [show D*R/s*A-C/s = D*R/s*(A-C/(D*R)) by field_simp,
    abs_mul,abs_of_nonneg p]
  apply (mul_le_mul_of_nonneg_left h p).trans
  exact le_of_eq (by field_simp)

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {K : Type} [MeasurableSpace K] [AddCommGroup K] [TopologicalSpace K]
    [T2Space K] [SecondCountableTopology K] [CompactSpace K] [BorelSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ]
    {π : Measure K} [IsProbabilityMeasure π] {J : Set ℝ}
    {patch : Patch κ π μ J} {d b q : ℕ} [NeZero d] [NeZero q] {ε : ℝ}

def profileMass {K : Type} [MeasurableSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} {π : Measure K}
    (p : Patch κ π μ J) (s a u : ℚ) (c : Bool) :=
  localTime κ π (s*a) (s*u) c p.ref / (s : ℝ)

theorem Binned.scaled_estimate (B : Binned patch d b q ε)
    {W : Set (ℝ × Residues × K)} (sec : Sections κ (positiveLaw (μ.prod π)) W)
    (i : ℕ) (T : Test) {s a u : ℚ} (sp : 0 < (s : ℝ)) (ap : 0 < (a : ℝ))
    (au : (a : ℝ) < u) (l : T.start = s*a) (r : T.stop = s*u)
    (sub : tripleRange J (s*a) (s*u))
    (fit : T = timeTest T.start T.stop T.color ∨
      ∀ z ∈ B.Q, residueMap q z = i →
        patch.r T.color (rescale d b z) ∈ Set.Ioo (T.lo : ℝ) T.hi) :
    |((d*q : ℕ) : ℝ) / s *
      (∫ p in residueSet ((↑(b+d*i) : ZMod (d*q))), T.area κ π p ∂μ) -
        profileMass patch s a u T.color| ≤ (q : ℝ) * ((u : ℝ) - a) * ε := by
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h := B.area_estimate sec i T (by rw [l,Rat.cast_mul]; positivity)
    (by rw [l,r,Rat.cast_mul,Rat.cast_mul]; exact mul_le_mul_of_nonneg_left au.le sp.le)
    (by rwa [l,r]) fit
  rw [l,r,Nat.cast_mul,Rat.cast_mul,Rat.cast_mul,← mul_sub] at h
  rw [Nat.cast_mul]
  exact area_scale sp dp qp h

end Erdos197.Limits

end

/-! ## Word Estimate -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {J : Set ℝ} {d b q : ℕ} [NeZero d] [NeZero q] {ε : ℝ}

theorem word_estimate {patch : Patch (S.labels w hu) π μ J}
    (B : Binned patch d b q ε) (bd : b < d)
    (i : ℕ) (T : Test) {s a u : ℚ} (sp : 0 < (s : ℝ)) (ap : 0 < (a : ℝ))
    (au : (a : ℝ) < u) (l : T.start = s*a) (r : T.stop = s*u)
    (sub : tripleRange J (s*a) (s*u))
    (fit : T = timeTest T.start T.stop T.color ∨
      ∀ z ∈ B.Q, residueMap q z = i →
        patch.r T.color (rescale d b z) ∈ Set.Ioo (T.lo : ℝ) T.hi) :
    ∀ᶠ n in U, |wordCount (wordScale s d n) a u q i (T.passes w n d b) -
      profileMass patch s a u T.color| ≤ ((q : ℝ) * ((u : ℝ) - a) + 1) * ε := by
  let _ : Countable S.phase := S.small
  obtain ⟨W,sec⟩ := S.sections hu (μ.prod π)
  have le := B.scaled_estimate sec i T sp ap au l r sub fit
  have cv := S.word_area w hu μ π T sp ap l r (q := q) bd i
  have ep : 0 < ε := measureReal_nonneg.trans_lt B.near
  filter_upwards [Metric.tendsto_nhds.mp cv ε ep] with n hn
  rw [Real.dist_eq] at hn
  rw [add_mul,one_mul,add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add hn.le le)

end Erdos197.Limits.Spectrum

end

/-! ## Word Pair -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology

def inBin {q : ℕ} [NeZero q] {a : Code q} (L : Bins a)
    (w : Avoiding) (N d b : ℕ) (c : Bool) (x : ℕ) : Prop :=
  w.color (b+d*x) = c ∧ L.fits x (score w N (b+d*x))

theorem bin_order {q : ℕ} [NeZero q] {a : Code q} {L : Bins a}
    {w : Avoiding} {N d b : ℕ} {c : Bool} {x y : ℕ} (hn : 0 < N)
    (hx : inBin L w N d b c x) (hy : inBin L w N d b c y)
    (lt : a.idx x < a.idx y) : w.pos (b+d*x) < w.pos (b+d*y) := by
  apply (score_lt w hn (hx.1.trans hy.1.symm)).mp
  have g := L.gap x y (by rw [ZMod.val_natCast,ZMod.val_natCast,a.mod_idx,a.mod_idx]; exact lt)
  exact hx.2.2.trans ((show ((L.hi x : ℚ) : ℝ) < L.lo y by exact_mod_cast g).trans hy.2.1)

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {J : Set ℝ} {d b q : ℕ} [NeZero d] [NeZero q] {ε : ℝ}

theorem word_pair {patch : Patch (S.labels w hu) π μ J}
    (B : Binned patch d b q ε) (bd : b < d)
    (i : ℕ) (c : Bool) {s a u : ℚ} (sp : 0 < (s : ℝ)) (ap : 0 < (a : ℝ))
    (au : (a : ℝ) < u) (sub : tripleRange J (s*a) (s*u)) :
    ∀ᶠ n in U,
      let M := wordScale s d n
      let R := ((q : ℝ) * ((u : ℝ) - a) + 1) * ε
      |wordCount M a u q i (fun x ↦ w.color (b+d*x) = c) - profileMass patch s a u c| ≤ R ∧
      |wordCount M a u q i (inBin (B.bins c) w n d b c) - profileMass patch s a u c| ≤ R := by
  let A := timeTest (s*a) (s*u) c
  let L := B.bins c
  let T : Test := ⟨s*a,s*u,c,L.lo i,L.hi i⟩
  have full := S.word_estimate hu μ π B bd i A sp ap au rfl rfl sub (.inl rfl)
  have fine := S.word_estimate hu μ π B bd i T sp ap au rfl rfl sub
    (.inr (fun z hz zi ↦ by
      have ok := B.fit c z hz
      rw [zi] at ok
      exact ok))
  filter_upwards [hu 0,full,fine] with n pos h k
  have hn : 0 < n := by exact_mod_cast pos
  have f : A.passes w n d b = fun x ↦ w.color (b+d*x) = c := by
    ext x
    obtain ⟨l,r⟩ := score_bounds w hn (b+d*x)
    simp only [Test.passes,A,timeTest,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat]
    exact and_iff_left ⟨by linarith,by linarith⟩
  rw [f] at h
  have g : inClass q i (T.passes w n d b) = inClass q i (inBin L w n d b c) := by
    ext x
    unfold inClass
    apply and_congr_right
    intro e
    have eq : (x : ZMod q) = i := by rwa [ZMod.natCast_eq_natCast_iff]
    unfold inBin
    rw [eq]
    rfl
  unfold wordCount at k
  rw [g] at k
  exact ⟨h,k⟩

end Spectrum
end Erdos197.Limits

end

/-! ## Zooms -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter Topology

/-- At outer index j choose the arithmetic progression and all bins through
depth j. At inner index n the original score still uses scale n. -/
structure Zooms [MeasurableSpace Residues] {K : Type} [MeasurableSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} {π : Measure K} {μ : Measure Residues}
    {J : Set ℝ} (patch : Patch κ π μ J) where
  d : ℕ → ℕ
  b : ℕ → ℕ
  dp : ∀ j, 0 < d j
  bd : ∀ j, b j < d j
  atDepth : ∀ j h, h ≤ j → Binned patch (d j) (b j) (2^h) (tolerance j)

variable [MeasurableSpace Residues] {K : Type} [MeasurableSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} {π : Measure K} {μ : Measure Residues}
    {J : Set ℝ} {patch : Patch κ π μ J}

theorem Patch.zooms [BorelSpace Residues] [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    [μ.Regular] (patch : Patch κ π μ J) : Nonempty (Zooms patch) := by
  choose d b dp bd get using fun j ↦ patch.many_bins j (tolerance_pos j)
  exact ⟨⟨d,b,dp,bd,fun j h hj ↦ Classical.choice (get j h hj)⟩⟩

namespace Zooms
variable (Z : Zooms patch) (w : Avoiding)

def word (j : ℕ) := w.restrict (Z.b j) (Z.d j) (Z.dp j)

def codes (h : ℕ) (c : Bool) (j : ℕ) : Code (2^h) :=
  if hj : h ≤ j then (Z.atDepth j h hj).code c else Classical.choice (Code.exists_pow h)

def clean (h : ℕ) (c : Bool) (z : ℕ × ℕ) (x : ℕ) : Prop :=
  if hj : h ≤ z.1 then inBin ((Z.atDepth z.1 h hj).bins c) w z.2 (Z.d z.1) (Z.b z.1) c x
  else False

theorem clean_color {h : ℕ} {c : Bool} {z : ℕ × ℕ} {x : ℕ} (ok : Z.clean w h c z x) :
    (Z.word w z.1).color x = c := by
  unfold clean at ok
  split at ok
  · exact ok.1
  contradiction

theorem clean_order {U : Ultrafilter ℕ} (hu : Diverges U) (h : ℕ) (c : Bool) :
    ∃ a : Code (2^h), ∀ᶠ z in nested U, ∀ x y,
      Z.clean w h c z x → Z.clean w h c z y → a.idx x < a.idx y →
      (Z.word w z.1).pos x < (Z.word w z.1).pos y := by
  obtain ⟨a,ha⟩ := eventually_code U (Z.codes h c)
  refine ⟨a,nested_eventually.mpr ?_⟩
  filter_upwards [hu.depth h,ha] with j hj eq
  filter_upwards [hu 0] with n hn
  intro x y hx hy lt
  simp only [clean,dif_pos hj] at hx hy
  rw [← eq,codes,dif_pos hj] at lt
  exact bin_order (by exact_mod_cast hn : 0 < n) hx hy lt

end Zooms
end Erdos197.Limits

end

/-! ## Twice Integral -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

theorem twice_integral (a b : ℝ) {f : ℝ → ℝ} (mf : Measurable f) :
    (∫ t in Set.Ioo a b, f (2*t)) = (∫ t in Set.Ioo (2*a) (2*b), f t) / 2 := by
  have e := congrArg (fun ν : Measure ℝ ↦ ν.restrict (Set.Ioo (2*a) (2*b)))
    (Real.map_volume_mul_left (a := 2) (by norm_num))
  rw [Measure.restrict_map (measurable_const_mul _) measurableSet_Ioo,Measure.restrict_smul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at e
  have pre : (fun t : ℝ ↦ 2*t) ⁻¹' Set.Ioo (2*a) (2*b) = Set.Ioo a b := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Ioo,mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  rw [pre] at e
  rw [← integral_map (measurable_const_mul (2 : ℝ)).aemeasurable mf.aestronglyMeasurable,
    e,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
  ring

variable [MeasurableSpace Residues] {K : Type} [MeasurableSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ]
    {π : Measure K} [IsProbabilityMeasure π] {p : Residues} {J : Set ℝ}

theorem AntiMean.integral (h : AntiMean κ π J p) (c : Bool)
    {a b : ℝ} (ap : 0 ≤ a) (ab : a ≤ b)
    (sub : ∀ t ∈ Set.Ioo a b, t ∈ J ∧ 2*t ∈ J) :
    (∫ t in Set.Ioo a b, mix κ π c p t) +
      (∫ t in Set.Ioo (2*a) (2*b), mix κ π c p t)/2 = b-a := by
  have m : Measurable (mix κ π c p) := (mix_measurable κ π c).comp measurable_prodMk_left
  rw [← twice_integral a b m]
  have fin : volume (Set.Ioo a b) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have int := integrableOn_const (C := (1 : ℝ)) fin
  have integr : IntegrableOn (fun t ↦ mix κ π c p (2*t)) (Set.Ioo a b) := by
    apply int.mono' (m.comp (measurable_const_mul _)).aestronglyMeasurable
    filter_upwards with t
    change ‖mix κ π c p (2*t)‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (mix_bounds κ π c p _).1]
    exact (mix_bounds κ π c p _).2
  rw [← integral_add (mix_int κ π c p a b) integr]
  trans ∫ _ in Set.Ioo a b, (1 : ℝ)
  · apply integral_congr_ae
    have inc : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ ap.trans_lt hx.1
    unfold AntiMean at h
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      h.filter_mono (ae_mono (Measure.restrict_mono inc le_rfl))] with t ht eq
    exact eq (sub t ht).1 (sub t ht).2 c
  rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ab)]

end Erdos197.Limits

end

/-! ## Profile Facts -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable [MeasurableSpace Residues] {K : Type} [MeasurableSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ]
    {π : Measure K} [IsProbabilityMeasure π] {μ : Measure Residues} {J : Set ℝ}
    (p : Patch κ π μ J) {s a b : ℚ} (c : Bool)

theorem profile_pos (sp : 0 < (s : ℝ)) (ap : 0 ≤ (a : ℝ)) (ab : (a : ℝ) < b) :
    0 < profileMass p s a b c := by
  rw [profileMass,localTime_mix]
  apply div_pos _ sp
  rw [Rat.cast_mul,Rat.cast_mul]
  exact p.present _ _ _ (mul_nonneg sp.le ap) (mul_lt_mul_of_pos_left ab sp)

theorem profile_add (sp : 0 < (s : ℝ)) (ab : (a : ℝ) ≤ b) :
    profileMass p s a b c + profileMass p s a b (!c) = (b : ℝ) - a := by
  let u : ℝ := (s : ℝ) * a
  let v : ℝ := (s : ℝ) * b
  rw [profileMass,profileMass,localTime_mix,localTime_mix,← add_div,Rat.cast_mul,
    Rat.cast_mul,← integral_add (mix_int κ π c p.ref u v) (mix_int κ π (!c) p.ref u v)]
  simp only [mix_add,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,Real.volume_Ioo]
  rw [← mul_sub,ENNReal.toReal_ofReal (mul_nonneg sp.le (sub_nonneg.mpr ab)),
    mul_div_cancel_left₀ _ sp.ne']

theorem profile_twice (sp : 0 < (s : ℝ)) (ap : 0 ≤ (a : ℝ)) (ab : (a : ℝ) ≤ b)
    (sub : tripleRange J (s*a) (s*b)) :
    profileMass p s a b c + profileMass p s (2*a) (2*b) c / 2 = (b : ℝ) - a := by
  have l : 0 ≤ ((s*a : ℚ) : ℝ) := by rw [Rat.cast_mul]; exact mul_nonneg sp.le ap
  have h : ((s*a : ℚ) : ℝ) ≤ ((s*b : ℚ) : ℝ) := by
    rw [Rat.cast_mul,Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left ab sp.le
  have e := p.anti.integral c l h (fun t ht ↦ ⟨(sub t ht).1,(sub t ht).2.1⟩)
  rw [profileMass,profileMass,localTime_mix,localTime_mix,
    show s*(2*a) = 2*(s*a) by ring,show s*(2*b) = 2*(s*b) by ring,
    Rat.cast_mul (2 : ℚ),Rat.cast_mul (2 : ℚ),Rat.cast_ofNat,div_right_comm _ (s : ℝ) 2,
    ← add_div,e,Rat.cast_mul,Rat.cast_mul]
  rw [← mul_sub,mul_div_cancel_left₀ _ sp.ne']

end Erdos197.Limits

end

/-! ## End Scales -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter Topology

structure EndScales (U : Ultrafilter ℕ) (J : Set ℝ) where
  s : ℕ → ℚ
  pos : ∀ j, 0 < (s j : ℝ)
  covers : ∀ a b : ℚ, 0 < (a : ℝ) → (a : ℝ) < b →
    ∀ᶠ j in U, tripleRange J (s j*a) (s j*b)

variable {U : Ultrafilter ℕ}

theorem near_zero (hu : Diverges U) {B : ℝ} (pb : 0 < B) :
    Nonempty (EndScales U (Set.Ioo 0 B)) := by
  let f := fun j : ℕ ↦ 1/((j : ℚ)+1)
  have p (j : ℕ) : 0 < (f j : ℝ) := by unfold f; push_cast; positivity
  refine ⟨⟨f,p,?_⟩⟩
  intro a b ap _
  filter_upwards [hu (4*(b : ℝ)/B)] with j hj
  have l := (div_lt_iff₀ pb).mp hj
  have h : 4 * (f j : ℝ) * b < B := by
    unfold f
    push_cast
    rw [show 4 * (1/((j : ℝ)+1)) * b = 4*b / ((j : ℝ)+1) by ring]
    exact (div_lt_iff₀ (by positivity : 0 < (j : ℝ)+1)).mpr (by linarith)
  intro t ht
  rw [Rat.cast_mul,Rat.cast_mul] at ht
  have pt := (mul_pos (p j) ap).trans ht.1
  have e := ht.2
  simp only [Set.mem_Ioo]
  exact ⟨⟨pt,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem near_infty (hu : Diverges U) (A : ℝ) :
    Nonempty (EndScales U (Set.Ioi A)) := by
  let f := fun j : ℕ ↦ (j : ℚ)+1
  have p (j : ℕ) : 0 < (f j : ℝ) := by unfold f; push_cast; positivity
  refine ⟨⟨f,p,?_⟩⟩
  intro a b ap _
  filter_upwards [hu (A/a)] with j hj
  intro t ht
  rw [Rat.cast_mul] at ht
  have pt := (mul_pos (p j) ap).trans ht.1
  have lo := ht.1
  unfold f at lo
  push_cast at lo
  have ax := (div_lt_iff₀ ap).mp hj
  simp only [Set.mem_Ioi]
  exact ⟨by linarith,by linarith,by linarith⟩

variable [MeasurableSpace Residues] {K : Type} [MeasurableSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ]
    {π : Measure K} [IsProbabilityMeasure π] {μ : Measure Residues} {J : Set ℝ}
    (p : Patch κ π μ J) (e : EndScales U J)

theorem profile_limit (c : Bool) {a b : ℚ} (ap : 0 < (a : ℝ)) (ab : (a : ℝ) < b) :
    ∃ L : ℝ, Tendsto (fun j ↦ profileMass p (e.s j) a b c) (U : Filter ℕ) (𝓝 L) := by
  apply bounded_limit (C := (b : ℝ) - a)
  filter_upwards with j
  rw [abs_of_pos (profile_pos p c (e.pos j) ap.le ab)]
  exact (le_add_of_nonneg_right (profile_pos p (!c) (e.pos j) ap.le ab).le).trans_eq
    (profile_add p c (e.pos j) ab.le)

end Erdos197.Limits

end

/-! ## Zoom Limits -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter Topology

namespace Zooms
variable [MeasurableSpace Residues] {K : Type} [MeasurableSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} {π : Measure K} {μ : Measure Residues}
    {J : Set ℝ} {patch : Patch κ π μ J}
    (Z : Zooms patch) {U : Ultrafilter ℕ} (e : EndScales U J)

def size (z : ℕ × ℕ) : ℝ := wordScale (e.s z.1) (Z.d z.1) z.2

theorem size_large (hu : Diverges U) (f : ℕ → ℝ) :
    ∀ᶠ z in nested U, f z.1 < Z.size e z := by
  apply nested_eventually.mpr
  apply Eventually.of_forall
  intro j
  have sp := e.pos j
  have dp : 0 < (Z.d j : ℝ) := Nat.cast_pos.mpr (Z.dp j)
  filter_upwards [hu (f j * (Z.d j : ℝ) / (e.s j : ℝ))] with n hn
  exact (lt_div_iff₀ dp).mpr ((div_lt_iff₀' sp).mp hn)

end Zooms

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {J : Set ℝ} {patch : Patch (S.labels w hu) π μ J}
    (Z : Zooms patch) (e : EndScales U J)

theorem zoom_limits (c : Bool) {a u : ℚ} (ap : 0 < (a : ℝ)) (au : (a : ℝ) < u)
    {L : ℝ} (lim : Tendsto (fun j ↦ profileMass patch (e.s j) a u c) (U : Filter ℕ) (𝓝 L))
    (h i : ℕ) :
    Tendsto (fun z ↦ wordCount (Z.size e z) a u (2^h) i
      (fun x ↦ (Z.word w z.1).color x = c)) (nested U : Filter (ℕ × ℕ)) (𝓝 L) ∧
    Tendsto (fun z ↦ wordCount (Z.size e z) a u (2^h) i
      (Z.clean w h c z)) (nested U : Filter (ℕ × ℕ)) (𝓝 L) := by
  let C := ((2^h : ℕ) : ℝ) * ((u : ℝ) - a) + 1
  have both : ∀ᶠ j in U, ∀ᶠ n in U,
      |wordCount (Z.size e (j,n)) a u (2^h) i (fun x ↦ (Z.word w j).color x = c) -
        profileMass patch (e.s j) a u c| ≤ C * tolerance j ∧
      |wordCount (Z.size e (j,n)) a u (2^h) i (Z.clean w h c (j,n)) -
        profileMass patch (e.s j) a u c| ≤ C * tolerance j := by
    filter_upwards [hu.depth h,e.covers a u ap au] with j hj hs
    let _ : NeZero (Z.d j) := ⟨(Z.dp j).ne'⟩
    have pair := S.word_pair hu μ π (Z.atDepth j h hj) (Z.bd j) i c (e.pos j) ap au hs
    filter_upwards [pair] with n hn
    rw [show Z.clean w h c (j,n) = inBin ((Z.atDepth j h hj).bins c) w n (Z.d j) (Z.b j) c by
      funext x; simp only [Zooms.clean,dif_pos hj]]
    exact hn
  exact ⟨nested_approx hu lim (c := C) (both.mono fun _ h' ↦ h'.mono fun _ g ↦ g.1),
    nested_approx hu lim (c := C) (both.mono fun _ h' ↦ h'.mono fun _ g ↦ g.2)⟩

end Spectrum
end Erdos197.Limits

end

/-! ## Mass Limit -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter Topology

variable [MeasurableSpace Residues] {K : Type} [MeasurableSpace K]
    {κ : Kernel (ℝ × Residues × K) Label} {π : Measure K}
    {μ : Measure Residues} {J : Set ℝ} {U : Ultrafilter ℕ}
    (p : Patch κ π μ J) (e : EndScales U J)

def limitMass (c : Bool) (a b : ℚ) : ℝ :=
  limUnder (U : Filter ℕ) (fun j ↦ profileMass p (e.s j) a b c)

variable [IsMarkovKernel κ] [IsProbabilityMeasure π]

theorem limit_mass (c : Bool) {a b : ℚ} (ap : 0 < (a : ℝ)) (ab : (a : ℝ) < b) :
    Tendsto (fun j ↦ profileMass p (e.s j) a b c) (U : Filter ℕ)
      (𝓝 (limitMass p e c a b)) := by
  obtain ⟨_,h⟩ := profile_limit p e c ap ab
  unfold limitMass
  rwa [h.limUnder_eq]

theorem limit_complement (c : Bool) (a b : ℚ) (ap : 0 < (a : ℝ)) (ab : (a : ℝ) < b) :
    limitMass p e c a b + limitMass p e (!c) a b = (b : ℝ) - a := by
  apply tendsto_nhds_unique ((limit_mass p e c ap ab).add (limit_mass p e (!c) ap ab))
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun j ↦
    (profile_add p c (e.pos j) ab.le).symm)

theorem limit_double (c : Bool) (a b : ℚ) (ap : 0 < (a : ℝ)) (ab : (a : ℝ) < b) :
    limitMass p e c a b + limitMass p e c (2*a) (2*b)/2 = (b : ℝ) - a := by
  have lo : 0 < ((2*a : ℚ) : ℝ) := by push_cast; positivity
  have hi : ((2*a : ℚ) : ℝ) < ((2*b : ℚ) : ℝ) := by push_cast; linarith
  apply tendsto_nhds_unique ((limit_mass p e c ap ab).add
    ((limit_mass p e c lo hi).div_const 2))
  apply tendsto_const_nhds.congr'
  filter_upwards [e.covers a b ap ab] with j hj
  exact (profile_twice p c (e.pos j) ap.le ab.le hj).symm

end Erdos197.Limits

end

/-! ## Build Streams -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter Topology

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem streams {J : Set ℝ} (patch : Patch (S.labels w hu) π μ J) (e : EndScales U J) :
    Nonempty (Streams (nested U)) := by
  let _ : Countable S.phase := S.small
  let _ : TopologicalSpace.PseudoMetrizableSpace Residues :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨Z⟩ := patch.zooms
  choose code order using fun h c ↦ Z.clean_order w hu h c
  refine ⟨⟨Z.word w,Z.size e,Z.size_large e hu,limitMass patch e,
    limit_complement patch e,limit_double patch e,?_,Z.clean w,
    fun _ _ _ _ ↦ Z.clean_color w,?_,code,order⟩⟩
  · intro c a b ap ab h i
    exact (S.zoom_limits hu μ π Z e c ap ab (limit_mass patch e c ap ab) h i).1
  · intro c a b ap ab h i
    exact (S.zoom_limits hu μ π Z e c ap ab (limit_mass patch e c ap ab) h i).2

end Spectrum
end Erdos197.Limits

end

/-! ## Both Ends -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

theorem FixedRank.subset {K : Type} [MeasurableSpace K] [MeasurableSpace Residues]
    {κ : Kernel (ℝ × Residues × K) Label} {π : Measure K}
    {c : Bool} {p : Residues} {I J : Set ℝ} {r : ℝ}
    (h : FixedRank κ π c p J r) (sub : I ⊆ J) : FixedRank κ π c p I r := by
  filter_upwards [h] with z hz
  exact fun v ↦ hz (sub v)

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem exclude_patch {J : Set ℝ} (mj : MeasurableSet J) (sc : Nonempty (EndScales U J))
    {u v : ℝ} (up : 0 ≤ u) (uv : u < v) (sub : Set.Ioo u v ⊆ J) :
    ∀ᵐ p ∂μ, ¬ ∀ c, ∃ a, FixedRank (S.labels w hu) π c p J a := by
  by_contra fail
  obtain ⟨patch⟩ := S.patch hu μ π mj up uv sub fail
  obtain ⟨e⟩ := sc
  obtain ⟨streams⟩ := S.streams hu μ π patch e
  exact no_streams streams

/-- Both colours cannot have a fixed rank near the same end of the
positive time axis. The endpoints and ranks may depend on the residue. -/
theorem both_ends :
    ∀ᵐ p ∂μ, (∀ B : ℝ, 0 < B →
      ¬ ∀ c, ∃ a, FixedRank (S.labels w hu) π c p (Set.Ioo 0 B) a) ∧
      (∀ A : ℝ, ¬ ∀ c, ∃ a, FixedRank (S.labels w hu) π c p (Set.Ioi A) a) := by
  have start : ∀ᵐ p ∂μ, ∀ B : ℚ, 0 < (B : ℝ) →
      ¬ ∀ c, ∃ a, FixedRank (S.labels w hu) π c p (Set.Ioo 0 B) a := by
    simp only [ae_all_iff]
    intro B bp
    exact S.exclude_patch hu μ π measurableSet_Ioo (near_zero hu bp)
      le_rfl bp (Set.Subset.refl _)
  have stop : ∀ᵐ p ∂μ, ∀ A : ℕ,
      ¬ ∀ c, ∃ a, FixedRank (S.labels w hu) π c p (Set.Ioi A) a := by
    apply ae_all_iff.mpr
    intro A
    exact S.exclude_patch hu μ π measurableSet_Ioi (near_infty hu A)
      (Nat.cast_nonneg A) (lt_add_one (A : ℝ)) (fun _ h ↦ h.1)
  filter_upwards [start,stop] with p hp gp
  constructor
  · intro B bp both
    obtain ⟨b,pos,lt⟩ := exists_rat_btwn bp
    apply hp b pos
    intro c
    obtain ⟨a,ha⟩ := both c
    exact ⟨a,ha.subset (fun _ h ↦ ⟨h.1,h.2.trans lt⟩)⟩
  intro A both
  obtain ⟨n,hn⟩ := exists_nat_gt A
  apply gp n
  intro c
  obtain ⟨a,ha⟩ := both c
  exact ⟨a,ha.subset (fun _ h ↦ hn.trans h)⟩

end Spectrum
end Erdos197.Limits

end
