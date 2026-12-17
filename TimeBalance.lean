import FixedEnds
import LineGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import PhaseStripes
import RankOrder

/-! ## Mean Fold -/

noncomputable section
namespace Erdos197.Limits.Time

def Halves (F : ℝ → ℝ) (e : ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
    2 * (F ((e+b)/2) - F ((e+a)/2)) ≤ F a - F b

structure Fold (F : ℝ → ℝ) (l u : ℝ) : Prop where
  le : l ≤ u
  left : Halves F l (Set.Icc l u)
  right : Halves F u (Set.Icc l u)

namespace Fold
variable {F : ℝ → ℝ} {l u : ℝ} (h : Fold F l u)
include h

theorem mid :
    2*F ((l+u)/2) ≤ 3*F l-F u ∧
    3*F u-F l ≤ 2*F ((l+u)/2) := by
  have a := h.left l (Set.left_mem_Icc.mpr h.le) u (Set.right_mem_Icc.mpr h.le) h.le
  have b := h.right l (Set.left_mem_Icc.mpr h.le) u (Set.right_mem_Icc.mpr h.le) h.le
  rw [show (l+l)/2 = l by ring] at a
  rw [show (u+u)/2 = u by ring,add_comm u l] at b
  constructor <;> linarith

theorem drop : F u ≤ F l := by linarith [h.mid.1,h.mid.2]

theorem step {x : ℝ} (hx : x ∈ Set.Icc l u) :
    ∃ y ∈ Set.Icc l u, 2*|F x-F l| ≤ |F y-F l| + 4*(F l-F u) := by
  obtain ⟨p,q⟩ := h.mid
  have f (a b : ℝ) (lo : 4*F u-F l ≤ 2*a+b) (hi : 2*a+b ≤ 4*F l-F u) :
      2*|a-F l| ≤ |b-F l| + 4*(F l-F u) := by
    rcases le_total (a-F l) 0 with d|d
    · rw [abs_of_nonpos d]
      linarith [le_abs_self (b-F l)]
    rw [abs_of_nonneg d]
    linarith [neg_le_abs (b-F l),h.drop]
  have L := Set.left_mem_Icc.mpr h.le
  have U := Set.right_mem_Icc.mpr h.le
  rcases le_total (2*x) (l+u) with v|v
  · let y := 2*x-l
    have hy : y ∈ Set.Icc l u := ⟨by unfold y; linarith [hx.1],by unfold y; linarith⟩
    have a := h.left l L y hy hy.1
    have b := h.left y hy u U hy.2
    rw [show (l+y)/2 = x by unfold y; ring,show (l+l)/2 = l by ring] at a
    rw [show (l+y)/2 = x by unfold y; ring] at b
    exact ⟨y,hy,f _ _ (by linarith) (by linarith [h.drop])⟩
  let y := 2*x-u
  have hy : y ∈ Set.Icc l u := ⟨by unfold y; linarith,by unfold y; linarith [hx.2]⟩
  have a := h.right l L y hy hy.1
  have b := h.right y hy u U hy.2
  rw [show (u+y)/2 = x by unfold y; ring,add_comm u l] at a
  rw [show (u+y)/2 = x by unfold y; ring,show (u+u)/2 = u by ring] at b
  exact ⟨y,hy,f _ _ (by linarith [h.drop]) (by linarith)⟩

theorem discrepancy (cf : Continuous F) {x : ℝ} (hx : x ∈ Set.Icc l u) :
    |F x-F l| ≤ 4*(F l-F u) := by
  obtain ⟨m,hm,p⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩
    (cf.sub (continuous_const (y := F l))).abs.continuousOn
  obtain ⟨y,hy,b⟩ := h.step hm
  have a : |F x-F l| ≤ |F m-F l| := p hx
  have c : |F y-F l| ≤ |F m-F l| := p hy
  linarith

end Fold
end Erdos197.Limits.Time

end

/-! ## Time Partition -/

noncomputable section
namespace Erdos197.Limits.Time

structure Partition (F : ℝ → ℝ) (U : Set ℝ) : Prop where
  cont : Continuous F
  start : 0 ∉ U
  zero : F 0 = 0
  down : ∀ a b, 0 ≤ a → a ≤ b → a ∉ U → b ∉ U → F b ≤ F a
  block : ∀ x ∈ U, ∃ l : ℝ, 0 ≤ l ∧ l < x ∧ l ∉ U ∧
    ((Set.Ioi l ⊆ U ∧ Halves F l (Set.Ici l)) ∨
      ∃ u : ℝ, x < u ∧ u ∉ U ∧ Set.Ioo l u ⊆ U ∧ Fold F l u)

namespace Partition
variable {F : ℝ → ℝ} {U : Set ℝ} (h : Partition F U) {s x : ℝ}
include h

theorem exterior (p : 0 ≤ s) (n : s ∉ U) : F s ≤ 0 :=
  (h.down 0 s le_rfl p h.start n).trans_eq h.zero

theorem fork (sp : 0 ≤ s) (ns : s ∉ U) (sx : s ≤ x) (a : x ∈ U) :
    (∃ y, x < y ∧ y ≤ 2*x ∧ 2*F x+F y ≤ 3*F s) ∨
    (∃ u, x < u ∧ u ≤ 2*x ∧ u ∉ U ∧ 2*F x+F u+F (2*x-u) ≤ 4*F s) := by
  obtain ⟨l,lp,lx,nl,d⟩ := h.block x a
  have sl : s ≤ l := by
    by_contra! lt
    rcases d with ⟨v,_⟩|⟨u,xu,_,v,_⟩
    · exact ns (v lt)
    exact ns (v ⟨lt,sx.trans_lt xu⟩)
  have fl := h.down s l sp sl ns nl
  have left (e : 2*(F ((l+(2*x-l))/2)-F ((l+l)/2)) ≤ F l-F (2*x-l)) :
      ∃ y, x < y ∧ y ≤ 2*x ∧ 2*F x+F y ≤ 3*F s := by
    rw [show (l+(2*x-l))/2 = x by ring,show (l+l)/2 = l by ring] at e
    exact ⟨2*x-l,by linarith,by linarith,by linarith⟩
  have ly : l ≤ 2*x-l := by linarith
  rcases d with ⟨_,e⟩|⟨u,xu,nu,_,b⟩
  · exact .inl (left (e l (Set.mem_Ici.mpr le_rfl) (2*x-l) (Set.mem_Ici.mpr ly) ly))
  rcases le_total (2*x-l) u with r|r
  · exact .inl (left (b.left l (Set.left_mem_Icc.mpr b.le) _ ⟨ly,r⟩ ly))
  have lu : l ≤ 2*x-u := by linarith
  have t := b.right l (Set.left_mem_Icc.mpr b.le) (2*x-u) ⟨lu,by linarith⟩ lu
  rw [add_comm u l,show (u+(2*x-u))/2 = x by ring] at t
  exact .inr ⟨u,xu,by linarith,nu,by linarith [b.mid.1]⟩

theorem after (xp : 0 ≤ x) (px : 0 < F x) (xs : x ≤ s) (ns : s ∉ U) :
    4*F s ≤ -F x := by
  have a : x ∈ U := Classical.byContradiction fun n ↦ px.not_ge (h.exterior xp n)
  obtain ⟨l,lp,lx,nl,d⟩ := h.block x a
  rcases d with ⟨v,_⟩|⟨u,xu,nu,v,b⟩
  · exact (ns (v (lx.trans_le xs))).elim
  have us : u ≤ s := le_of_not_gt fun su ↦ ns (v ⟨lx.trans_le xs,su⟩)
  have fs := h.down u s (lp.trans b.le) us nu ns
  have t := (le_abs_self _).trans (b.discrepancy h.cont ⟨lx.le,xu.le⟩)
  linarith [h.exterior lp nl]

end Partition
end Erdos197.Limits.Time

end

/-! ## Time Ratios -/

noncomputable section
namespace Erdos197.Limits.Time

structure Ratios (F : Bool → ℝ → ℝ) (U : Bool → Set ℝ) (M : ℝ) : Prop where
  parts : ∀ c, Partition (F c) (U c)
  opp : ∀ c x, F (!c) x = -F c x
  pos : 0 < M
  bound : ∀ c x, 0 ≤ x → F c x ≤ M*x

namespace Ratios
variable {F : Bool → ℝ → ℝ} {U : Bool → Set ℝ} {M : ℝ} (h : Ratios F U M)
    {c : Bool} {x s : ℝ}
include h

theorem low (c : Bool) (t : ℝ) (p : 0 ≤ t) : -M*t ≤ F c t := by
  have a := h.bound (!c) t p
  rw [h.opp] at a
  linarith

theorem member (p : 0 < x) (q : 0 < F c x) : x ∈ U c :=
  Classical.byContradiction fun n ↦ q.not_ge ((h.parts c).exterior p.le n)

theorem cost (sp : 0 ≤ s) (ns : s ∉ U c) (sx : s ≤ x) (q : 0 < F c x) :
    2*F c x ≤ 2*M*x + 3*F c s := by
  have px : 0 < x := lt_of_le_of_ne (sp.trans sx) fun e ↦ by
    rw [← e,(h.parts c).zero] at q
    exact (lt_irrefl _ q)
  rcases (h.parts c).fork sp ns sx (h.member px q) with ⟨y,a,b,d⟩|⟨u,a,b,_,d⟩
  · linarith [h.low c y (px.trans a).le,mul_le_mul_of_nonneg_left b h.pos.le]
  have e := h.low c (2*x-u) (sub_nonneg.mpr b)
  linarith [h.low c u (px.trans a).le,(h.parts c).exterior sp ns]

theorem weaker (p : 0 < x) (q : 98*M*x < 100*F c x) :
    ∃ y, x < y ∧ y ≤ 2*x ∧ 96*M*y < 100*F (!c) y := by
  have z := mul_pos h.pos p
  have a := h.member (c := c) p (by linarith)
  have t := h.parts c
  rcases t.fork le_rfl t.start p.le a with ⟨y,b,d,e⟩|⟨y,b,d,_,e⟩
  · refine ⟨y,b,d,?_⟩
    rw [h.opp]
    linarith [t.zero,mul_le_mul_of_nonneg_left d h.pos.le]
  refine ⟨y,b,d,?_⟩
  rw [h.opp]
  linarith [t.zero,h.low c (2*x-y) (sub_nonneg.mpr d),mul_lt_mul_of_pos_left b h.pos]

theorem step (p : 0 < x) (q : 99*M*x < 100*F c x) :
    ∃ y, 3*x/2 < y ∧ y ≤ 2*x ∧ 99*M*y < 100*F (!c) y := by
  have z := mul_pos h.pos p
  have a := h.member (c := c) p (by linarith)
  have t := h.parts c
  rcases t.fork le_rfl t.start p.le a with ⟨y,b,d,e⟩|⟨y,b,d,n,e⟩
  · refine ⟨y,?_,d,?_⟩
    · apply lt_of_mul_lt_mul_left _ h.pos.le
      linarith [t.zero,h.low c y (p.trans b).le]
    rw [h.opp]
    linarith [t.zero,mul_le_mul_of_nonneg_left d h.pos.le]
  have l : 98*M*y < 100*F (!c) y := by
    rw [h.opp]
    linarith [t.zero,h.low c (2*x-y) (sub_nonneg.mpr d),mul_lt_mul_of_pos_left b h.pos]
  obtain ⟨v,yv,vy,r⟩ := h.weaker (p.trans b) l
  rw [Bool.not_not] at r
  rw [h.opp] at l
  have cost := h.cost (p.trans b).le n yv.le (by linarith [mul_pos h.pos (p.trans (b.trans yv))])
  exfalso
  linarith [mul_pos h.pos (p.trans b),mul_le_mul_of_nonneg_left vy h.pos.le]

end Ratios
end Erdos197.Limits.Time

end

/-! ## Time Tail -/

noncomputable section
namespace Erdos197.Limits.Time.Ratios

variable {F : Bool → ℝ → ℝ} {U : Bool → Set ℝ} {M : ℝ} (h : Ratios F U M)
    {c : Bool} {x : ℝ}
include h

theorem twice (p : 0 < x) (q : 99*M*x < 100*F c x) :
    ∃ z, 2*x < z ∧ 99*M*z < 100*F c z ∧ Set.Icc x z ⊆ U c := by
  obtain ⟨y,a,b,d⟩ := h.step p q
  obtain ⟨z,e,f,g⟩ := h.step (by linarith : 0 < y) d
  rw [Bool.not_not] at g
  refine ⟨z,by linarith,g,?_⟩
  intro s hs
  by_contra n
  have px : 0 < F c x := by linarith [mul_pos h.pos p]
  have pz : 0 < F c z := by linarith [mul_pos h.pos (show 0 < z by linarith)]
  have dr := (h.parts c).after p.le px hs.1 n
  have co := h.cost (p.le.trans hs.1) n hs.2 pz
  linarith [mul_le_mul_of_nonneg_left (show z ≤ 4*x by linarith) h.pos.le,mul_pos h.pos p]

theorem tail (p : 0 < x) (q : 99*M*x < 100*F c x) : Set.Ioi x ⊆ U c := by
  have go (n : ℕ) : ∃ z, (n:ℝ)*x ≤ z ∧ x ≤ z ∧ 99*M*z < 100*F c z ∧ Set.Icc x z ⊆ U c := by
    induction n with
    | zero =>
      refine ⟨x,by simpa using p.le,le_rfl,q,?_⟩
      rw [Set.Icc_self,Set.singleton_subset_iff]
      exact h.member p (by linarith [mul_pos h.pos p])
    | succ n ih =>
      obtain ⟨z,a,b,d,j⟩ := ih
      obtain ⟨w,e,f,g⟩ := h.twice (p.trans_le b) d
      refine ⟨w,by push_cast; linarith,by linarith,f,?_⟩
      intro t ht
      rcases le_total t z with l|l
      · exact j ⟨ht.1,l⟩
      exact g ⟨l,ht.2⟩
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t/x)
  obtain ⟨z,a,_,_,j⟩ := go n
  exact j ⟨(Set.mem_Ioi.mp ht).le,((div_lt_iff₀ p).mp hn).le.trans a⟩

theorem both (p : 0 < x) (q : 99*M*x < 100*F c x) :
    ∃ A : ℝ, ∀ d, Set.Ioi A ⊆ U d := by
  obtain ⟨y,b,_,r⟩ := h.step p q
  refine ⟨y,?_⟩
  intro d
  have t : d = c ∨ d = (!c) := by cases c <;> cases d <;> simp
  rcases t with a|a <;> rw [a]
  · exact (Set.Ioi_subset_Ioi (by linarith : x ≤ y)).trans (h.tail p q)
  exact h.tail (by linarith) r

end Erdos197.Limits.Time.Ratios

end

/-! ## No Deviation -/

noncomputable section
namespace Erdos197.Limits.Time

theorem no_deviation {F : Bool → ℝ → ℝ} {U : Bool → Set ℝ}
    (parts : ∀ c, Partition (F c) (U c))
    (opp : ∀ c x, F (!c) x = -F c x)
    (bd : ∀ c x, 0 ≤ x → F c x ≤ x)
    (last : ¬ ∃ A : ℝ, ∀ c, Set.Ioi A ⊆ U c) :
    ∀ c x, 0 ≤ x → F c x = 0 := by
  let S := {r : ℝ | ∃ c x, 0 < x ∧ r = F c x/x}
  have ne : S.Nonempty := ⟨F true 1/1,true,1,one_pos,rfl⟩
  have b : BddAbove S := by
    refine ⟨1,?_⟩
    rintro r ⟨c,x,p,rfl⟩
    exact (div_le_iff₀ p).mpr (by simpa using bd c x p.le)
  let M := sSup S
  have bound (c x) (p : 0 ≤ x) : F c x ≤ M*x := by
    rcases p.eq_or_lt with e|q
    · rw [← e,(parts c).zero,mul_zero]
    exact (div_le_iff₀ q).mp (le_csSup b (show F c x/x ∈ S from ⟨c,x,q,rfl⟩))
  have m : M ≤ 0 := by
    by_contra! pos
    have h : Ratios F U M := ⟨parts,opp,pos,bound⟩
    obtain ⟨r,⟨c,x,p,rfl⟩,e⟩ := exists_lt_of_lt_csSup ne (show 99*M/100 < sSup S by
      change _ < M
      linarith)
    exact last (h.both (c := c) p (by linarith [(lt_div_iff₀ p).mp e]))
  intro c x p
  have a := bound c x p
  have d := bound (!c) x p
  rw [opp] at d
  linarith [mul_nonpos_of_nonpos_of_nonneg m p]

end Erdos197.Limits.Time

end

/-! ## Phase Periods -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology
open scoped Pointwise

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] [μ.Regular]
    {A C : Set (Phases H)}

omit [μ.Regular] in
theorem phase_periods (ma : MeasurableSet A) (pos : μ A ≠ 0)
    (mc : MeasurableSet C) (pc : μ C ≠ 0)
    (same : ∀ x ∈ C, ∀ y ∈ C, ∀ᵐ k ∂μ, k+(x-y) ∈ A ↔ k ∈ A) :
    ∀ᵐ k ∂μ, k ∈ A := by
  have nb : C - C ∈ 𝓝 (0 : Phases H) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos μ C mc (pos_iff_ne_zero.mpr pc)
  let F := A.indicator (fun _ ↦ (1:ℂ))
  have i : Integrable F μ := (integrable_const _).indicator ma
  have bd : ∀ᵐ k ∂μ, ‖F k‖ ≤ 1 :=
    Eventually.of_forall fun k ↦ by by_cases h : k ∈ A <;> simp [F,h]
  have inv (v : ℝ) : ∀ᵐ k ∂μ, F (k + flow v) = F k := by
    have lim : Tendsto (fun n : ℕ ↦ flow (H := H) (v/n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,map_zero] using
        ((flow_continuous (H := H)).continuousAt (x := 0)).tendsto.comp
          (tendsto_const_div_atTop_nhds_zero_nat v)
    obtain ⟨n,np,x,hx,y,hy,e⟩ := ((eventually_gt_atTop 0).and (lim.eventually nb)).exists
    change x-y = flow (v/n) at e
    have step := same x hx y hy
    have go (j : ℕ) : ∀ᵐ k ∂μ, k + j • (x-y) ∈ A ↔ k ∈ A := by
      induction j with
      | zero => simp
      | succ j ih =>
        filter_upwards [ih,(measurePreserving_add_right μ (j • (x-y))).quasiMeasurePreserving.ae step]
          with k a b
        rw [succ_nsmul,← add_assoc]
        exact b.trans a
    have eq : n • (x-y) = flow v := by
      rw [e,← map_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
    filter_upwards [go n] with k hk
    rw [eq] at hk
    by_cases a : k ∈ A <;> simp [F,hk,a]
  have constant := flow_invariant i bd zero_lt_one inv
  obtain ⟨x,hx,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (ae_restrict_of_ae constant)
  filter_upwards [constant] with y hy
  by_contra ne
  have g := hy.trans e.symm
  simp [F,hx,ne] at g

end Erdos197.Limits

end

/-! ## Phase Overlap -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A B C : Set (Phases H)}

theorem phase_overlap (ma : MeasurableSet A) (mb : MeasurableSet B) (mc : MeasurableSet C)
    (a : 1/2 ≤ μ.real A) (b : 1/2 ≤ μ.real B)
    (miss : ∀ d ∈ C, ∀ k ∈ B, 2 • k-d ∉ A) : μ C = 0 := by
  let _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  by_contra ne
  let T (d k : Phases H) := 2 • k-d
  have m (d) : Measurable (T d) := by
    simp only [T,two_smul]
    exact (measurable_id.add measurable_id).sub measurable_const
  have p (d) : MeasurePreserving (T d) μ μ := ⟨m d,twice_phase_map μ d⟩
  have eq (d) (hd : d ∈ C) : (T d ⁻¹' A) =ᵐ[μ] Bᶜ := by
    apply ae_eq_of_subset_of_measure_ge (fun k hk h ↦ miss d hd k h hk) _
      ((m d) ma).nullMeasurableSet (measure_ne_top _ _)
    change μ Bᶜ ≤ μ (T d ⁻¹' A)
    rw [(p d).measure_preimage ma.nullMeasurableSet]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change μ.real Bᶜ ≤ μ.real A
    rw [measureReal_compl mb,probReal_univ]
    linarith
  have pos : μ A ≠ 0 := by
    intro e
    rw [measureReal_def,e,ENNReal.toReal_zero] at a
    norm_num at a
  have full : ∀ᵐ k ∂μ, k ∈ A := by
    apply phase_periods ma pos mc ne
    intro x hx y hy
    have s : MeasurableSet {k | k + (x-y) ∈ A ↔ k ∈ A} :=
      MeasurableSet.iff ((measurable_add_const _) ma) ma
    have q := ae_map_iff ((m x).aemeasurable (μ := μ)) s
    rw [(p x).map_eq] at q
    apply q.mpr
    filter_upwards [eq x hx,eq y hy] with k u v
    rw [show T x k + (x-y) = T y k by unfold T; abel]
    exact Iff.of_eq (v.trans u.symm)
  obtain ⟨d,hd⟩ := nonempty_of_measure_ne_zero ne
  have bz : μ B ≠ 0 := by
    intro e
    rw [measureReal_def,e,ENNReal.toReal_zero] at b
    norm_num at b
  obtain ⟨k,hk,f⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae bz
    (ae_restrict_of_ae ((p d).quasiMeasurePreserving.ae full))
  exact miss d hd k hk f

end Erdos197.Limits

end

/-! ## Time Order -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {K : Type} [AddCommGroup K] [MeasurableSpace K]

def row (E : Set (ℝ × K)) (t : ℝ) := {k | (t,k) ∈ E}
def rowRank (R : ℝ × K → ℝ) (t : ℝ) (k : K) := R (t,k)
def column (E : Set (ℝ × K)) (k : K) := {t | (t,k) ∈ E}

structure TimeOrder (E : Set (ℝ × K)) (R : ℝ × K → ℝ) : Prop where
  meas : MeasurableSet E
  rank : Measurable R
  pos : ∀ x ∈ E, 0 < x.1
  extreme : ∀ x ∈ E, ∀ z ∈ E, ∀ y ∈ E, y = 2 • z - x → Extreme (R x) (R z) (R y)

namespace TimeOrder
variable {E : Set (ℝ × K)} {R : ℝ × K → ℝ} (h : TimeOrder E R)

include h in
theorem vertical (k : K) : Line.Ordered (column E k) (fun t ↦ R (t,k)) := by
  refine ⟨measurable_prodMk_right h.meas,h.rank.comp measurable_prodMk_right,?_⟩
  intro x hx z hz y hy eq
  apply h.extreme (x,k) hx (z,k) hz (y,k) hy
  rw [two_smul]
  apply Prod.ext
  · change y = z+z-x
    linarith
  change k = k+k-k
  abel

theorem horizontal {H : Type} [AddCommGroup H] [MeasurableSpace (Phases H)]
    {D : Set (ℝ × Phases H)} {L : ℝ × Phases H → ℝ} (g : TimeOrder D L) (t : ℝ) :
    PhaseOrder (row D t) (rowRank L t) := by
  refine ⟨measurable_prodMk_left g.meas,g.rank.comp measurable_prodMk_left,?_⟩
  intro x hx z hz y hy eq
  apply g.extreme (t,x) hx (t,z) hz (t,y) hy
  rw [two_smul]
  apply Prod.ext
  · change t = t+t-t
    ring
  exact eq.trans (by rw [two_smul]; rfl)

end TimeOrder

end Erdos197.Limits

end

/-! ## Time Atoms -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

theorem Line.Ordered.atom {A : Set ℝ} {f : ℝ → ℝ} (h : Ordered A f) :
    ∀ᵐ t : ℝ, t ∈ A → volume {s | f s = f t} ≠ 0 := by
  apply (ae_restrict_iff' h.meas).mp
  filter_upwards [h.locally,ae_restrict_mem h.meas,ae_restrict_of_ae (core_ae h.meas)] with t m ht d
  obtain ⟨r,p,e⟩ := m
  have tc := (Iff.of_eq d).mpr ht
  have ne := (core_sides h.meas tc p).2
  intro z
  apply ne
  apply measure_mono_null _ z
  exact fun s hs ↦ e s hs.1.1 ⟨by linarith [hs.2.1],hs.2.2⟩

variable {K : Type} [AddCommGroup K] [MeasurableSpace K]
    {E : Set (ℝ × K)} {R : ℝ × K → ℝ} (h : TimeOrder E R)
    (μ : Measure K) [SFinite μ]

include h in
theorem TimeOrder.by_time :
    ∀ᵐ t : ℝ, ∀ᵐ k ∂μ, (t,k) ∈ E → volume {s | R (s,k) = R (t,k)} ≠ 0 := by
  have m : MeasurableSet {z : ℝ × K | z ∈ E → volume {s | R (s,z.2) = R z} ≠ 0} := by
    have a : MeasurableSet {w : (ℝ × K) × ℝ | R (w.2,w.1.2) = R w.1} :=
      measurableSet_eq_fun (h.rank.comp (measurable_snd.prodMk measurable_fst.snd))
        (h.rank.comp measurable_fst)
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact h.meas.compl.union
      (measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) a) measurable_const).compl
  apply (Measure.ae_ae_comm m).mpr
  exact Eventually.of_forall fun k ↦ (h.vertical k).atom

def rowFixed (μ : Measure K) (E : Set (ℝ × K)) (R : ℝ × K → ℝ) (t r : ℝ) :=
  ∀ᵐ k ∂μ, (t,k) ∈ E → R (t,k) = r

include h in
theorem TimeOrder.atoms :
    ∃ S : Set ℝ, S.Countable ∧ ∀ᵐ t : ℝ, μ (row E t) ≠ 0 →
      ∀ r : ℝ, rowFixed μ E R t r → r ∈ S := by
  refine ⟨_,Measure.countable_meas_level_set_pos (μ := volume.prod μ) h.rank,?_⟩
  filter_upwards [h.by_time μ] with t ht
  intro ne r hr
  apply pos_iff_ne_zero.mpr
  intro z
  have a : ∀ᵐ v ∂volume.prod μ, R v ≠ r := by simpa only [ae_iff,not_not] using z
  have b : ∀ᵐ k ∂μ, ∀ᵐ s : ℝ, R (s,k) ≠ r :=
    (Measure.ae_ae_comm (measurableSet_eq_fun h.rank measurable_const).compl).mp
      (Measure.ae_ae_of_ae_prod a)
  obtain ⟨k,hk,u,d,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ne
    (ae_restrict_of_ae (ht.and (hr.and b)))
  apply u hk
  rw [d hk]
  simpa only [ae_iff,not_not] using e

end Erdos197.Limits

end

/-! ## Single Times -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {K : Type} [AddCommGroup K] [MeasurableSpace K]
    {E : Set (ℝ × K)} {R : ℝ × K → ℝ} (h : TimeOrder E R)
    (μ : Measure K) [SFinite μ]

def singleTimes (μ : Measure K) (E : Set (ℝ × K)) (R : ℝ × K → ℝ) (r : ℝ) :=
  {t : ℝ | 1/2 ≤ μ.real (row E t) ∧ rowFixed μ E R t r}

include h

theorem TimeOrder.single_meas (r : ℝ) : MeasurableSet (singleTimes μ E R r) := by
  have m : MeasurableSet {t | 1/2 ≤ μ.real (row E t)} :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left (ν := μ) h.meas).ennreal_toReal
  have n : MeasurableSet {t | rowFixed μ E R t r} := by
    unfold rowFixed
    simp only [ae_iff]
    have s : MeasurableSet {z | z ∈ E → R z = r} :=
      MeasurableSet.imp h.meas (measurableSet_eq_fun h.rank measurable_const)
    exact measurableSet_eq_fun (measurable_measure_prodMk_left s.compl) measurable_const
  exact m.inter n

theorem TimeOrder.single_core :
    ∀ᵐ t : ℝ, 1/2 ≤ μ.real (row E t) → ∀ r, rowFixed μ E R t r →
      t ∈ core (singleTimes μ E R r) := by
  obtain ⟨S,c,f⟩ := h.atoms μ
  let _ : Countable S := c.to_subtype
  have each (r : S) : core (singleTimes μ E R r.val) =ᵐ[volume] singleTimes μ E R r.val :=
    core_ae (h.single_meas μ r.val)
  filter_upwards [f,ae_all_iff.mpr each] with t a b
  intro g r hr
  have ne : μ (row E t) ≠ 0 := by
    intro z
    rw [measureReal_def,z,ENNReal.toReal_zero] at g
    norm_num at g
  exact (Iff.of_eq (b ⟨r,a ne r hr⟩)).mpr ⟨g,hr⟩

end Erdos197.Limits

end

/-! ## Rank Extension -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

theorem Line.core_pair {V : Set ℝ} (m : MeasurableSet V) {t : ℝ} (ht : t ∈ core V) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ band t r, ∃ x ∈ V, (y+x)/2 ∈ V := by
  obtain ⟨r,p,_,d⟩ := small_core ht zero_lt_one
  let B := band t (16*r) \ V
  have mb : MeasurableSet B := measurableSet_Ioo.diff m
  have fb : volume B ≠ ⊤ := measure_ne_top_of_subset Set.sdiff_subset (band_fin _ _)
  have thin : volume.real B ≤ r/2 := by
    have z : volume.real B ≤ r/100000000 := d
    linarith
  have mem {x : ℝ} (u : x ∈ band t r) (b : x ∉ B) : x ∈ V := by
    by_contra ne
    exact b ⟨⟨by linarith [u.1],by linarith [u.2]⟩,ne⟩
  refine ⟨r,p,?_⟩
  intro y hy
  obtain ⟨x,u,b,v,a⟩ := mid_pair mb fb p thin hy
  exact ⟨x,mem u b,mem v a⟩

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ} (h : TimeOrder E R)

include h

theorem TimeOrder.extend_rank {r x z y : ℝ}
    (hx : x ∈ singleTimes μ E R r) (hz : z ∈ singleTimes μ E R r)
    (eq : x+y = 2*z) : rowFixed μ E R y r := by
  let A (t : ℝ) := {k | (t,k) ∈ E ∧ R (t,k) = r}
  have m (t) : MeasurableSet (A t) :=
    (measurable_prodMk_left h.meas).inter
      (measurableSet_eq_fun (h.rank.comp measurable_prodMk_left) measurable_const)
  have g (t) (ht : t ∈ singleTimes μ E R r) : 1/2 ≤ μ.real (A t) := by
    have e : row E t =ᵐ[μ] A t := by
      filter_upwards [ht.2] with k p
      exact propext ⟨fun u ↦ ⟨u,p u⟩,And.left⟩
    exact ht.1.trans_eq (measureReal_congr e)
  apply ae_iff.mpr
  simp only [not_forall,exists_prop]
  refine phase_overlap (m x) (m z) ?_ (g x hx) (g z hz) ?_
  swap
  · intro d hd k hk v
    obtain ⟨u,w⟩ := hd
    have ap : (y,d) = 2 • (z,k) - (x,2 • k-d) := by
      apply Prod.ext
      · rw [two_smul]
        change y = z+z-x
        linarith
      change d = 2 • k-(2 • k-d)
      abel
    have e := h.extreme _ v.1 _ hk.1 _ u ap
    rw [v.2,hk.2] at e
    exact w e.unique
  exact (measurable_prodMk_left h.meas).inter
    (measurableSet_eq_fun (h.rank.comp measurable_prodMk_left) measurable_const).compl

theorem TimeOrder.near_rank {r t : ℝ} (ht : t ∈ core (singleTimes μ E R r)) :
    ∃ b : ℝ, 0 < b ∧ ∀ y ∈ band t b, rowFixed μ E R y r := by
  obtain ⟨b,p,f⟩ := core_pair (h.single_meas μ r) ht
  refine ⟨b,p,?_⟩
  intro y hy
  obtain ⟨x,hx,hz⟩ := f y hy
  exact h.extend_rank hx hz (by ring)

end Erdos197.Limits

end

/-! ## Outside Time -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {K : Type} [MeasurableSpace K]
def oneRank (μ : Measure K) (E : Set (ℝ × K)) (R : ℝ × K → ℝ) : Set ℝ :=
  Set.Ioi 0 ∩ ⋃ r : ℝ, interior {t | rowFixed μ E R t r}

theorem open_oneRank (μ : Measure K) (E : Set (ℝ × K)) (R : ℝ × K → ℝ) :
    IsOpen (oneRank μ E R) :=
  isOpen_Ioi.inter (isOpen_iUnion fun _ ↦ isOpen_interior)

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ} (h : TimeOrder E R)

include h in
theorem TimeOrder.outside :
    ∀ᵐ t : ℝ, 0 < t → t ∉ oneRank μ E R → 1/2 ≤ μ.real (row E t) →
      μ.real (row E t) = 1/2 ∧ ∃ g a, Striped μ (row E t) (rowRank R t) g a := by
  let _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  filter_upwards [h.single_core μ] with t e
  intro p n le
  have non : Varies μ (row E t) (rowRank R t) := by
    rintro ⟨r,hr⟩
    obtain ⟨b,q,v⟩ := h.near_rank (e le r hr)
    exact n ⟨p,Set.mem_iUnion.mpr ⟨r,mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds
        (show t ∈ band t b from ⟨by linarith,by linarith⟩)) fun x hx ↦ v x hx)⟩⟩
  exact ⟨le_antisymm ((h.horizontal t).half_real non) le,(h.horizontal t).stripes non le⟩

end Erdos197.Limits

end

/-! ## Time Clash -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ} (h : TimeOrder E R)

include h in
theorem TimeOrder.clash {s x z r : ℝ} (ap : x+s = 2*z)
    (n : ¬ rowFixed μ E R s r)
    (a : rowFixed μ E R x r) (b : rowFixed μ E R z r) :
    μ.real (row E z) + μ.real (row E x) ≤ 1 := by
  obtain ⟨d,hd,ne⟩ : ∃ d, (s,d) ∈ E ∧ R (s,d) ≠ r := by
    by_contra! none
    exact n (Eventually.of_forall fun k ↦ none k)
  let T (k : Phases H) := 2 • k-d
  have mt : Measurable T := by
    simp only [T,two_smul]
    exact (measurable_id.add measurable_id).sub measurable_const
  have p : MeasurePreserving T μ μ := ⟨mt,twice_phase_map μ d⟩
  have mx := (h.horizontal x).meas
  have le : T ⁻¹' row E x ≤ᵐ[μ] (row E z)ᶜ := by
    filter_upwards [p.quasiMeasurePreserving.ae a,b] with k u v
    intro hx hz
    have eq : (s,d) = 2 • (z,k) - (x,T k) := by
      apply Prod.ext
      · rw [two_smul]
        change s = z+z-x
        linarith
      change d = 2 • k-(2 • k-d)
      abel
    have e := h.extreme (x,T k) hx (z,k) hz _ hd eq
    rw [u hx,v hz] at e
    exact ne e.unique
  have q := measure_mono_ae le
  rw [p.measure_preimage mx.nullMeasurableSet] at q
  have v : μ.real (row E x) ≤ μ.real (row E z)ᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) q
  rw [measureReal_compl (h.horizontal z).meas,probReal_univ] at v
  linarith

end Erdos197.Limits

end

/-! ## Time Components -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter Topology

theorem component {U : Set ℝ} (op : IsOpen U) (start : 0 ∉ U) {x : ℝ} (xp : 0 < x)
    (hx : x ∈ U) : ∃ l : ℝ, 0 ≤ l ∧ l < x ∧ l ∉ U ∧
      (Set.Ioi l ⊆ U ∨ ∃ u, x < u ∧ u ∉ U ∧ Set.Ioo l u ⊆ U) := by
  let L := Set.Iic x ∩ Uᶜ
  let R := Set.Ici x ∩ Uᶜ
  have z : (0:ℝ) ∈ L := ⟨xp.le,start⟩
  have a : L.Nonempty := ⟨0,z⟩
  have b : BddAbove L := ⟨x,fun _ h ↦ h.1⟩
  have d : sSup L ∈ L := (isClosed_Iic.inter op.isClosed_compl).closure_subset
    (csSup_mem_closure a b)
  have f (y) (v : sSup L < y) (w : y ∉ U) : x < y :=
    lt_of_not_ge fun e ↦ v.not_ge (le_csSup b ⟨e,w⟩)
  refine ⟨sSup L,le_csSup b z,lt_of_le_of_ne d.1 (fun e ↦ d.2 (e.symm ▸ hx)),d.2,?_⟩
  by_cases g : R.Nonempty
  · have m : BddBelow R := ⟨x,fun _ h ↦ h.1⟩
    have t : sInf R ∈ R := (isClosed_Ici.inter op.isClosed_compl).closure_subset
      (csInf_mem_closure g m)
    refine .inr ⟨sInf R,lt_of_le_of_ne t.1 (fun e ↦ t.2 (e ▸ hx)),t.2,?_⟩
    intro y hy
    by_contra n
    exact hy.2.not_ge (csInf_le m ⟨(f y hy.1 n).le,n⟩)
  left
  intro y hy
  by_contra n
  exact g ⟨y,(f y hy n).le,n⟩

variable {K : Type} [MeasurableSpace K]
    {μ : Measure K} {E : Set (ℝ × K)} {R : ℝ × K → ℝ}

def Visible (μ : Measure K) (E : Set (ℝ × K)) :=
  ∀ a b : ℝ, 0 ≤ a → a < b → ∃ t ∈ Set.Ioo a b, μ (row E t) ≠ 0

theorem Visible.unique (v : Visible μ E) {x r s : ℝ} (p : 0 < x)
    (a : x ∈ interior {t | rowFixed μ E R t r})
    (b : x ∈ interior {t | rowFixed μ E R t s}) : r = s := by
  have m := (isOpen_interior.inter isOpen_interior).mem_nhds (Set.mem_inter a b)
  obtain ⟨u,w,⟨ux,xw⟩,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨t,ht,d⟩ := v x w p.le xw
  obtain ⟨f,h⟩ := g (show t ∈ Set.Ioo u w from ⟨ux.trans ht.1,ht.2⟩)
  have i : rowFixed μ E R t r := interior_subset (s := {t | rowFixed μ E R t r}) f
  have j : rowFixed μ E R t s := interior_subset (s := {t | rowFixed μ E R t s}) h
  obtain ⟨k,hk,c,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae d (ae_restrict_of_ae (i.and j))
  exact (c hk).symm.trans (e hk)

theorem Visible.fixed (v : Visible μ E) {I : Set ℝ} (ci : IsPreconnected I)
    (ne : I.Nonempty) (sub : I ⊆ oneRank μ E R) :
    ∃ r : ℝ, ∀ t ∈ I, rowFixed μ E R t r := by
  let D (r : ℝ) := interior {t | rowFixed μ E R t r}
  let P (x y : ℝ) := ∃ r, x ∈ D r ∧ y ∈ D r
  have near : ∀ x ∈ I, ∀ᶠ y in 𝓝[I] x, P x y := by
    intro x hx
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (sub hx).2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hr)] with y hy
    exact ⟨r,hr,hy⟩
  have tr : ∀ x y z, x ∈ I → y ∈ I → z ∈ I → P x y → P y z → P x z := by
    rintro x y z _ hy _ ⟨r,a,b⟩ ⟨s,c,d⟩
    have e : r = s := v.unique (sub hy).1 b c
    exact ⟨r,a,e.symm ▸ d⟩
  have sy : ∀ x y, x ∈ I → y ∈ I → P x y → P y x := by
    rintro x y _ _ ⟨r,a,b⟩
    exact ⟨r,b,a⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (sub hx).2
  refine ⟨r,?_⟩
  intro t ht
  obtain ⟨s,b,d⟩ := ci.induction₂ P near tr sy hx ht
  rw [v.unique (sub hx).1 hr b]
  exact interior_subset (s := {t | rowFixed μ E R t s}) d

end Erdos197.Limits.Time

end

/-! ## Time Sum -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter Function

def Blocks (F : ℝ → ℝ) (U : Set ℝ) :=
  ∀ x ∈ U, ∃ l : ℝ, 0 ≤ l ∧ l < x ∧ l ∉ U ∧
    ((Set.Ioi l ⊆ U ∧ Halves F l (Set.Ici l)) ∨
      ∃ u : ℝ, x < u ∧ u ∉ U ∧ Set.Ioo l u ⊆ U ∧ Fold F l u)

def pieces (U : Set ℝ) (a b : ℝ) :=
  {I : Set ℝ | ∃ l u, l < u ∧ l ∉ U ∧ u ∉ U ∧ I = Set.Ioo l u ∧ I ⊆ U ∩ Set.Ioo a b}

variable {F f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}

theorem pieces_disjoint :
    Pairwise (Disjoint on fun i : pieces U a b ↦ i.val) := by
  intro i j ne
  obtain ⟨l,u,_,p,q,e,m⟩ := i.property
  obtain ⟨L,V,_,r,s,d,n⟩ := j.property
  rw [e] at m
  rw [d] at n
  apply Set.disjoint_left.mpr
  intro t hi hj
  change t ∈ i.val at hi
  change t ∈ j.val at hj
  rw [e] at hi
  rw [d] at hj
  have x : l = L := le_antisymm
    (le_of_not_gt fun z ↦ p (n ⟨z,hi.1.trans hj.2⟩).1)
    (le_of_not_gt fun z ↦ r (m ⟨z,hj.1.trans hi.2⟩).1)
  have y : u = V := le_antisymm
    (le_of_not_gt fun z ↦ s (m ⟨hi.1.trans hj.2,z⟩).1)
    (le_of_not_gt fun z ↦ q (n ⟨hj.1.trans hi.2,z⟩).1)
  exact ne (Subtype.ext (by rw [e,d,x,y]))

theorem Blocks.finite (h : Blocks F U) {x : ℝ} (n : a ∉ U) (m : b ∉ U)
    (hx : x ∈ U ∩ Set.Ioo a b) :
    ∃ i : pieces U a b, x ∈ i.val ∧ ∃ l u, i.val = Set.Ioo l u ∧ Fold F l u := by
  obtain ⟨l,_,p,q,d⟩ := h x hx.1
  rcases d with ⟨g,_⟩|⟨u,r,s,g,f⟩
  · exact (m (g (p.trans hx.2.2))).elim
  have al : a ≤ l := le_of_not_gt fun v ↦ n (g ⟨v,hx.2.1.trans r⟩)
  have ub : u ≤ b := le_of_not_gt fun v ↦ m (g ⟨p.trans hx.2.2,v⟩)
  exact ⟨⟨Set.Ioo l u,l,u,p.trans r,q,s,rfl,
    Set.subset_inter g (Set.Ioo_subset_Ioo al ub)⟩,⟨p,r⟩,l,u,rfl,f⟩

theorem Blocks.sum (h : Blocks F U) (na : a ∉ U) (nb : b ∉ U)
    (int : IntegrableOn f (Set.Ioo a b))
    (prim : ∀ l u, l ≤ u → (∫ t in Set.Ioo l u, f t) = F u - F l) :
    (∫ t in U ∩ Set.Ioo a b, f t) ≤ 0 := by
  let ι := ↥(pieces U a b)
  let J (i : ι) := i.val
  have op (i : ι) : IsOpen (J i) ∧ (J i).Nonempty := by
    obtain ⟨l,u,p,_,_,e,_⟩ := i.property
    unfold J
    rw [e]
    exact ⟨isOpen_Ioo,Set.nonempty_Ioo.mpr p⟩
  have mj (i : ι) := (op i).1.measurableSet
  have dj : Pairwise (Disjoint on J) := pieces_disjoint
  have all : Set.univ ⊆ {i : ι | 0 < volume (J i)} :=
    fun i _ ↦ (op i).1.measure_pos volume (op i).2
  let _ : Countable ι := Set.countable_univ_iff.mp
    ((Measure.countable_meas_pos_of_disjoint_iUnion mj dj).mono all)
  have sub (i : ι) : J i ⊆ U ∩ Set.Ioo a b := by
    obtain ⟨_,_,_,_,_,_,s⟩ := i.property
    exact s
  have union : U ∩ Set.Ioo a b = ⋃ i, J i := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset sub)
    intro x hx
    obtain ⟨i,hi,_⟩ := h.finite na nb hx
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  rw [union,integral_iUnion mj dj (int.mono_set (union ▸ Set.inter_subset_right))]
  apply tsum_nonpos
  intro i
  obtain ⟨x,hx⟩ := (op i).2
  obtain ⟨j,hj,l,u,e,b'⟩ := h.finite na nb (sub i hx)
  have eq : i = j := Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (dj ne) hx hj
  rw [eq,show J j = _ from e,prim _ _ b'.le]
  exact sub_nonpos.mpr b'.drop

end Erdos197.Limits.Time

end

/-! ## Time Down -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter

theorem Blocks.partition {F f : ℝ → ℝ} {U : Set ℝ} (h : Blocks F U)
    (cf : Continuous F) (zero : F 0 = 0) (op : IsOpen U) (start : 0 ∉ U)
    (int : ∀ a b, IntegrableOn f (Set.Ioo a b))
    (prim : ∀ l u, l ≤ u → (∫ t in Set.Ioo l u, f t) = F u - F l)
    (outside : ∀ᵐ t : ℝ, 0 < t → t ∉ U → f t ≤ 0) : Partition F U := by
  refine ⟨cf,start,zero,?_,h⟩
  intro a b ap ab na nb
  have e := h.sum na nb (int a b) prim
  have d : (∫ t in Set.Ioo a b \ (U ∩ Set.Ioo a b), f t) ≤ 0 := by
    apply setIntegral_nonpos_ae (measurableSet_Ioo.diff (op.measurableSet.inter measurableSet_Ioo))
    filter_upwards [outside] with t ht
    exact fun y ↦ ht (ap.trans_lt y.1.1) (fun v ↦ y.2 ⟨v,y.1⟩)
  rw [setIntegral_sdiff (op.measurableSet.inter measurableSet_Ioo) (int a b)
    Set.inter_subset_right,prim a b ab] at d
  linarith

end Erdos197.Limits.Time

end

/-! ## Time Primitive -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter

def total (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

structure Deviation (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ t, |f t| ≤ 1

namespace Deviation
variable {f : ℝ → ℝ} (h : Deviation f)
include h

theorem integrable (a b : ℝ) : IntegrableOn f (Set.Ioo a b) := by
  have fin : volume (Set.Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  apply (integrableOn_const (C := (1:ℝ)) fin).mono' h.meas.aestronglyMeasurable
  exact Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le (h.bound _)

theorem interval (a b : ℝ) : IntervalIntegrable f volume a b := by
  rcases le_total a b with p|p
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le p).mpr (h.integrable _ _)
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le p).mpr (h.integrable _ _)).symm

theorem continuous : Continuous (total f) := intervalIntegral.continuous_primitive h.interval 0

theorem diff (a b : ℝ) : (∫ t in a..b, f t) = total f b - total f a :=
  eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (h.interval 0 a) (h.interval a b))

theorem diff_open (a b : ℝ) (ab : a ≤ b) :
    (∫ t in Set.Ioo a b, f t) = total f b - total f a := by
  rw [← h.diff,intervalIntegral.integral_of_le ab,integral_Ioc_eq_integral_Ioo]

theorem bound_total (x : ℝ) (p : 0 ≤ x) : total f x ≤ x := by
  have g := intervalIntegral.integral_mono_on p (h.interval 0 x)
    (intervalIntegrable_const (c := (1:ℝ))) fun t _ ↦ (le_abs_self _).trans (h.bound t)
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero] at g

theorem recover (z : ∀ x, 0 ≤ x → total f x = 0) : ∀ᵐ t : ℝ, 0 < t → f t = 0 := by
  have i : LocallyIntegrable f volume := by
    intro x
    exact ⟨Set.Ioo (x-1) (x+1),isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩,h.integrable _ _⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral i] with t ht
  intro p
  have e : total f =ᶠ[nhds t] fun _ ↦ (0:ℝ) :=
    Eventually.mono (eventually_gt_nhds p) fun x hx ↦ z x hx.le
  exact (ht 0).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq e)

end Deviation
end Erdos197.Limits.Time

end

/-! ## Half Integral -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter

theorem Deviation.integrate {f : ℝ → ℝ} (h : Deviation f) {a b e : ℝ} (ab : a ≤ b)
    (g : ∀ᵐ t : ℝ, t ∈ Set.Ioo a b → f ((e+t)/2)+f t ≤ 0) :
    2*(total f ((e+b)/2)-total f ((e+a)/2)) ≤ total f a-total f b := by
  have d : Deviation (fun t ↦ f ((e+t)/2)) :=
    ⟨h.meas.comp (by fun_prop),fun _ ↦ h.bound _⟩
  have le : (∫ t in a..b, f ((e+t)/2)) ≤ ∫ t in a..b, -f t := by
    apply intervalIntegral.integral_mono_ae_restrict ab (d.interval a b) (h.interval a b).neg
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    have n (x : ℝ) : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
    filter_upwards [g,n a,n b] with t ht na nb
    intro v
    change f ((e+t)/2) ≤ -f t
    linarith [ht ⟨lt_of_le_of_ne v.1 na.symm,lt_of_le_of_ne v.2 nb⟩]
  rw [intervalIntegral.integral_comp_add_left (fun t ↦ f (t/2)) e,
    intervalIntegral.integral_comp_div f (by norm_num : (2:ℝ) ≠ 0),smul_eq_mul,
    intervalIntegral.integral_neg,h.diff,h.diff] at le
  linarith

theorem Halves.close {F : ℝ → ℝ} (cf : Continuous F) {e : ℝ} {I : Set ℝ}
    (h : Halves F e I) : Halves F e (closure I) := by
  intro a ha b hb ab
  rcases ab.eq_or_lt with rfl|lt
  · simp
  by_contra! bad
  have n : (a,b) ∈ closure (I ×ˢ I) := by rw [closure_prod_eq]; exact ⟨ha,hb⟩
  have op : IsOpen {z : ℝ × ℝ | z.1 < z.2 ∧ F z.1 - F z.2 <
      2*(F ((e+z.2)/2)-F ((e+z.1)/2))} :=
    (isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt
      (show Continuous (fun z : ℝ × ℝ ↦ F z.1 - F z.2) by fun_prop)
      (show Continuous (fun z : ℝ × ℝ ↦ 2*(F ((e+z.2)/2)-F ((e+z.1)/2))) by fun_prop))
  obtain ⟨⟨x,y⟩,⟨xy,t⟩,p,q⟩ := mem_closure_iff_nhds.mp n _ (op.mem_nhds ⟨lt,bad⟩)
  exact t.not_ge (h x p y q xy.le)

end Erdos197.Limits.Time

end

/-! ## Profile Time -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ} {f : ℝ → ℝ}

structure Profile (μ : Measure (Phases H)) (E : Set (ℝ × Phases H))
    (R : ℝ × Phases H → ℝ) (f : ℝ → ℝ) : Prop where
  order : TimeOrder E R
  visible : Visible μ E
  dev : Deviation f
  cap : ∀ᵐ t : ℝ, 0 < t → f t + 1/2 ≤ μ.real (row E t)
  initial : ∀ᵐ z : ℝ, 0 < z → ∀ b r : ℝ, 2*z < b →
    (∀ t ∈ Set.Ioo (0:ℝ) b, rowFixed μ E R t r) → f z + f (2*z) ≤ 0

namespace Profile
variable (h : Profile μ E R f)
include h

theorem outside : ∀ᵐ t : ℝ, 0 < t → t ∉ oneRank μ E R → f t ≤ 0 := by
  filter_upwards [h.order.outside (μ := μ),h.cap] with t a b
  intro p n
  by_contra! pos
  have v := b p
  linarith [(a p n (by linarith)).1]

theorem endpoint {a b s r : ℝ} (ab : a ≤ b) (n : ¬ rowFixed μ E R s r)
    {I : Set ℝ} (fixed : ∀ t ∈ I, rowFixed μ E R t r) (sub : I ⊆ Set.Ioi 0)
    (cover : ∀ t ∈ Set.Ioo a b, t ∈ I ∧ (s+t)/2 ∈ I) :
    2*(total f ((s+b)/2)-total f ((s+a)/2)) ≤ total f a-total f b := by
  apply h.dev.integrate ab
  filter_upwards [h.cap,at_mid h.cap s] with t u v
  intro ht
  obtain ⟨i,j⟩ := cover t ht
  have e := h.order.clash (x := t) (z := (s+t)/2) (by ring) n (fixed _ i) (fixed _ j)
  linarith [u (sub i),v (sub j)]

omit [Module ℚ H] [Countable H] [BorelSpace (Phases H)] [IsProbabilityMeasure μ]
  [μ.IsAddHaarMeasure] in
theorem origin {b r : ℝ} (fixed : ∀ t ∈ Set.Ioo (0:ℝ) b, rowFixed μ E R t r)
    {a d : ℝ} (ap : 0 < a) (ab : a ≤ d) (db : d < b) :
    2*(total f ((0+d)/2)-total f ((0+a)/2)) ≤ total f a-total f d := by
  apply h.dev.integrate ab
  filter_upwards [at_mid h.initial 0] with t ht
  intro g
  have e := ht (by linarith [g.1]) b r (by linarith [g.2]) fixed
  rwa [show 2*((0+t)/2) = t by ring] at e

end Profile
end Erdos197.Limits.Time

end

/-! ## Edge Halves -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter Topology

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ} {f : ℝ → ℝ}
    (h : Profile μ E R f)

include h

theorem Profile.positive_edge {I : Set ℝ} (op : IsOpen I) (ci : IsPreconnected I)
    (sub : I ⊆ oneRank μ E R) {e : ℝ} (p : 0 < e) (n : e ∉ oneRank μ E R)
    (mid : ∀ t ∈ I, (e+t)/2 ∈ I) : Halves (total f) e I := by
  intro a ha b hb ab
  obtain ⟨r,g⟩ := h.visible.fixed ci ⟨a,ha⟩ sub
  by_contra! bad
  have cf := h.dev.continuous
  have less : ∀ᶠ s in 𝓝 e, total f a - total f b <
      2*(total f ((s+b)/2) - total f ((s+a)/2)) :=
    (isOpen_lt continuous_const (by fun_prop :
      Continuous (fun s : ℝ ↦ 2*(total f ((s+b)/2)-total f ((s+a)/2))))).mem_nhds bad
  have move (x) (hx : x ∈ I) : ∀ᶠ s in 𝓝 e, (s+x)/2 ∈ I :=
    (op.preimage (by fun_prop : Continuous (fun s : ℝ ↦ (s+x)/2))).mem_nhds (mid x hx)
  apply n
  refine ⟨p,Set.mem_iUnion.mpr ⟨r,mem_interior_iff_mem_nhds.mpr ?_⟩⟩
  change ∀ᶠ s in 𝓝 e, rowFixed μ E R s r
  filter_upwards [less,move a ha,move b hb] with s lt u v
  by_contra fail
  apply lt.not_ge
  apply h.endpoint ab fail g (sub.trans Set.inter_subset_left)
  intro t ht
  exact ⟨ci.ordConnected.out ha hb ⟨ht.1.le,ht.2.le⟩,
    ci.ordConnected.out u v ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

omit [Module ℚ H] [Countable H] [BorelSpace (Phases H)] [IsProbabilityMeasure μ]
  [μ.IsAddHaarMeasure] in
theorem Profile.zero_edge {I : Set ℝ} (ci : IsPreconnected I)
    (sub : I ⊆ oneRank μ E R)
    (up : ∀ t ∈ I, ∃ y, t < y ∧ Set.Ioo 0 y ⊆ I) : Halves (total f) 0 I := by
  intro a ha b hb ab
  obtain ⟨r,g⟩ := h.visible.fixed ci ⟨a,ha⟩ sub
  obtain ⟨y,by',inc⟩ := up b hb
  exact h.origin (fun t ht ↦ g t (inc ht)) (sub ha).1 ab by'

end Erdos197.Limits.Time

end

/-! ## Time Blocks -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ} {f : ℝ → ℝ}
    (h : Profile μ E R f)

namespace Profile
include h

theorem blocks : Blocks (total f) (oneRank μ E R) := by
  intro x hx
  obtain ⟨l,lp,lx,nl,g⟩ := component (open_oneRank μ E R)
    (fun z ↦ lt_irrefl (0:ℝ) z.1) hx.1 hx
  refine ⟨l,lp,lx,nl,?_⟩
  have cf := h.dev.continuous
  rcases g with sub|⟨u,xu,nu,sub⟩
  · refine .inl ⟨sub,?_⟩
    rw [← closure_Ioi]
    apply Halves.close cf
    rcases lp.eq_or_lt with e|p
    · subst l
      apply h.zero_edge isPreconnected_Ioi sub
      exact fun t _ ↦ ⟨t+1,by linarith,fun _ ht ↦ ht.1⟩
    apply h.positive_edge isOpen_Ioi isPreconnected_Ioi sub p nl
    intro t ht
    exact Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp ht])
  have lu := lx.trans xu
  refine .inr ⟨u,xu,nu,sub,lu.le,?_,?_⟩
  · rw [← closure_Ioo lu.ne]
    apply Halves.close cf
    rcases lp.eq_or_lt with e|p
    · subst l
      exact h.zero_edge isPreconnected_Ioo sub fun t ht ↦ ⟨u,ht.2,Set.Subset.refl _⟩
    apply h.positive_edge isOpen_Ioo isPreconnected_Ioo sub p nl
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [← closure_Ioo lu.ne]
  apply Halves.close cf
  apply h.positive_edge isOpen_Ioo isPreconnected_Ioo sub (lp.trans_lt lu) nu
  intro t ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem partition : Partition (total f) (oneRank μ E R) :=
  h.blocks.partition h.dev.continuous (by simp [total]) (open_oneRank μ E R)
    (fun z ↦ lt_irrefl (0:ℝ) z.1) h.dev.integrable h.dev.diff_open h.outside

end Profile
end Erdos197.Limits.Time

end

/-! ## Time Equal -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Bool → Set (ℝ × Phases H)} {R : Bool → ℝ × Phases H → ℝ} {f : Bool → ℝ → ℝ}

theorem equal (h : ∀ c, Profile μ (E c) (R c) (f c))
    (opp : ∀ c x, f (!c) x = - f c x)
    (last : ∀ a, ¬ ∀ c, Set.Ioi a ⊆ oneRank μ (E c) (R c)) :
    ∀ᵐ t : ℝ, 0 < t → ∀ c, f c t = 0 := by
  have u (c x) : total (f (!c)) x = -total (f c) x := by
    unfold total
    simp only [opp,intervalIntegral.integral_neg]
  have z := no_deviation (F := fun c ↦ total (f c)) (fun c ↦ (h c).partition)
    u (fun c ↦ (h c).dev.bound_total) (fun ⟨a,p⟩ ↦ last a p)
  filter_upwards [ae_all_iff.mpr (fun c ↦ (h c).dev.recover (z c))] with t ht
  exact fun p c ↦ ht c p

end Erdos197.Limits.Time

end

/-! ## Colour Rows -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableSpace Residues]
    {κ : Kernel (ℝ × Residues × K) Label} {W : Set (ℝ × Residues × K)}
    {ν : Measure (ℝ × Residues × K)} {π : Measure K} {p : Residues}

def colourSet (κ : Kernel (ℝ × Residues × K) Label) (W : Set (ℝ × Residues × K))
    (c : Bool) (p : Residues) := {z : ℝ × K | (z.1,p,z.2) ∈ W ∧ 0 < share κ c (z.1,p,z.2)}

def colourRank (κ : Kernel (ℝ × Residues × K) Label) (c : Bool) (p : Residues)
    (z : ℝ × K) := rating κ c (z.1,p,z.2)

theorem Sections.time_order (h : Sections κ ν W) (c : Bool) (p : Residues) :
    TimeOrder (colourSet κ W c p) (colourRank κ c p) := by
  have m : Measurable (fun z : ℝ × K ↦ (z.1,p,z.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  refine ⟨(m h.meas).inter (measurableSet_lt measurable_const ((measurable_share κ c).comp m)),
    (measurable_rating κ c).comp m,fun z hz ↦ h.pos _ hz.1,?_⟩
  intro x hx z hz y hy ap
  refine h.strong _ hx.1 _ hz.1 _ hy.1 ?_ c hx.2 hz.2 hy.2
  rw [ap,two_smul,two_smul]
  exact Prod.ext rfl (Prod.ext (show p = p+p-p by abel) rfl)

omit [AddCommGroup K] in
theorem atResidue.fixed [SFinite π] (h : atResidue π W p)
    {c : Bool} {I : Set ℝ} {r : ℝ} (m : MeasurableSet I)
    (f : ∀ t ∈ I, rowFixed π (colourSet κ W c p) (colourRank κ c p) t r)
    (mw : MeasurableSet W) : FixedRank κ π c p I r := by
  have a : ∀ᵐ z ∂positiveLaw π, z.1 ∈ I → z ∈ colourSet κ W c p → colourRank κ c p z = r := by
    have g : Measurable (fun z : ℝ × K ↦ (z.1,p,z.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have e : MeasurableSet (colourSet κ W c p) :=
      (g mw).inter (measurableSet_lt measurable_const ((measurable_share κ c).comp g))
    have d : Measurable (colourRank κ c p) := (measurable_rating κ c).comp g
    apply (Measure.ae_prod_iff_ae_ae (MeasurableSet.imp (measurable_fst m)
      (MeasurableSet.imp e (measurableSet_eq_fun d measurable_const)))).mpr
    refine Eventually.of_forall fun t ↦ ?_
    by_cases b : t ∈ I
    · exact (f t b).mono fun _ j _ ↦ j
    exact Eventually.of_forall fun _ k ↦ (b k).elim
  filter_upwards [h,a] with z hz az
  exact fun b u ↦ az b ⟨hz,u⟩

end Erdos197.Limits

end

/-! ## Row Mass -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableSpace Residues]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ] {W : Set (ℝ × Residues × K)}
    {ν : Measure (ℝ × Residues × K)} {π : Measure K} [IsProbabilityMeasure π] {p : Residues}

theorem Sections.row_mass (h : Sections κ ν W) (d : atResidue π W p) (c : Bool) :
    ∀ᵐ t : ℝ, 0 < t →
      mix κ π c p t ≤ π.real (row (colourSet κ W c p) t) ∧
      (π.real (row (colourSet κ W c p) t) ≤ mix κ π c p t →
        ∀ᵐ k ∂π, share κ c (t,p,k) = (row (colourSet κ W c p) t).indicator (fun _ ↦ (1:ℝ)) k) := by
  have g := h.time_order c p
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (Measure.ae_ae_of_ae_prod d)] with t b
  intro tp
  let A := row (colourSet κ W c p) t
  let f (k) := share κ c (t,p,k)
  let u := A.indicator (fun _ ↦ (1:ℝ))
  have ma : MeasurableSet A := measurable_prodMk_left g.meas
  have ii : Integrable u π := (integrable_const _).indicator ma
  have ig : Integrable f π := share_int κ π c p t
  have e : (∫ k, u k ∂π) = π.real A := integral_indicator_one ma
  have le : ∀ᵐ k ∂π, f k ≤ u k := by
    filter_upwards [b tp] with k hk
    by_cases a : k ∈ A
    · rw [show u k = 1 from Set.indicator_of_mem a _]
      exact (share_bounds κ c _).2
    rw [show u k = 0 from Set.indicator_of_notMem a _]
    exact not_lt.mp fun z ↦ a ⟨hk,z⟩
  have eq : mix κ π c p t ≤ π.real A := (integral_mono_ae ig ii le).trans_eq e
  refine ⟨eq,?_⟩
  intro hl
  have z : (∫ k, u k - f k ∂π) = 0 := by
    rw [integral_sub ii ig,e]
    exact sub_eq_zero.mpr (le_antisymm hl eq)
  have same := (integral_eq_zero_iff_of_nonneg_ae (le.mono fun _ hk ↦ sub_nonneg.mpr hk)
    (ii.sub ig)).mp z
  filter_upwards [same] with k hk
  exact (sub_eq_zero.mp (show u k - f k = 0 from hk)).symm

end Erdos197.Limits

end

/-! ## Row Positive -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter ProbabilityTheory

variable {K : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableSpace Residues]
    {κ : Kernel (ℝ × Residues × K) Label} [IsMarkovKernel κ] {W : Set (ℝ × Residues × K)}
    {ν : Measure (ℝ × Residues × K)} {π : Measure K} [IsProbabilityMeasure π] {p : Residues}

theorem Sections.visible (h : Sections κ ν W) (d : atResidue π W p) (c : Bool)
    (pos : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < ∫ t in Set.Ioo a b, mix κ π c p t) :
    Time.Visible π (colourSet κ W c p) := by
  intro a b ap ab
  by_contra! none
  apply (pos a b ap ab).ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (h.row_mass d c)]
    with t ht e
  have l := (e (ap.trans_lt ht.1)).1
  rw [measureReal_def,none t ht,ENNReal.toReal_zero] at l
  exact le_antisymm l (mix_bounds κ π c p t).1

omit [AddCommGroup K] [IsMarkovKernel κ] in
theorem atResidue.fixed_tail (d : atResidue π W p) (m : MeasurableSet W)
    (c : Bool) (v : Time.Visible π (colourSet κ W c p))
    {a : ℝ} (h : Set.Ioi a ⊆ oneRank π (colourSet κ W c p) (colourRank κ c p)) :
    ∃ r, FixedRank κ π c p (Set.Ioi a) r := by
  obtain ⟨r,f⟩ := v.fixed isPreconnected_Ioi Set.nonempty_Ioi h
  exact ⟨r,d.fixed measurableSet_Ioi f m⟩

end Erdos197.Limits

end

/-! ## Profile Mix -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π]
    {κ : Kernel (ℝ × Residues × Phases H) Label} [IsMarkovKernel κ]
    {W : Set (ℝ × Residues × Phases H)} {ν : Measure (ℝ × Residues × Phases H)}
    {p : Residues}

theorem Sections.profile (h : Sections κ ν W) (d : atResidue π W p) (c : Bool)
    (pos : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < ∫ t in Set.Ioo a b, mix κ π c p t)
    (init : ∀ᵐ t : ℝ, 0 < t → ∀ b r : ℝ, 2*t < b →
      FixedRank κ π c p (Set.Ioo 0 b) r → mix κ π c p t + mix κ π c p (2*t) ≤ 1) :
    Time.Profile π (colourSet κ W c p) (colourRank κ c p) (fun t ↦ mix κ π c p t-1/2) := by
  refine ⟨h.time_order c p,h.visible d c pos,⟨?_,?_⟩,?_,?_⟩
  · exact ((mix_measurable κ π c).comp measurable_prodMk_left).sub measurable_const
  · intro t
    obtain ⟨a,b⟩ := mix_bounds κ π c p t
    rw [abs_le]
    constructor <;> linarith
  · filter_upwards [h.row_mass d c] with t ht
    intro tp
    rw [sub_add_cancel]
    exact (ht tp).1
  filter_upwards [init] with z hz
  intro zp b r zb g
  have a := hz zp b r zb (d.fixed measurableSet_Ioo g h.meas)
  linarith

end Erdos197.Limits

end

/-! ## Zero Branch -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem initial_diagonal (c : Bool) {v : ℝ} (vp : 0 < v) :
    ∀ᵐ p ∂μ, ∀ r, FixedRank (S.labels w hu) π c p (Set.Ioo 0 v) r →
      PairMean (S.labels w hu) π c (Set.Ioo 0 v) p p := by
  let κ := S.labels w hu
  let J := Set.Ioo (0:ℝ) v
  let f := canonicalRank κ π c 0 v
  let P := {p | FixedRank κ π c p J (f p)}
  have m : MeasurableSet P :=
    fixedRank_measurable κ π c measurableSet_Ioo (canonicalRank_measurable κ π c 0 v)
  have g : ∀ᵐ p ∂μ.restrict P, FixedRank κ π c p J (f p) := ae_restrict_mem m
  have b := (S.vertical_average hu μ π measurableSet_Ioo le_rfl vp (Set.Subset.refl _) g).1
  filter_upwards [(ae_restrict_iff' m).mp b,S.full_time w hu μ π] with p a pos
  intro r fr
  apply a
  have e : f p = r := fr.canonical le_rfl (Set.Subset.refl _) (pos c 0 v le_rfl vp)
  change FixedRank κ π c p J (f p)
  rw [e]
  exact fr

theorem zero_branch :
    ∀ᵐ p ∂μ, ∀ c : Bool, ∀ᵐ t : ℝ, 0 < t → ∀ b r : ℝ, 2*t < b →
      FixedRank (S.labels w hu) π c p (Set.Ioo 0 b) r →
      mix (S.labels w hu) π c p t + mix (S.labels w hu) π c p (2*t) ≤ 1 := by
  let κ := S.labels w hu
  apply ae_all_iff.mpr
  intro c
  have each (v : ℚ) : ∀ᵐ p ∂μ, ∀ᵐ t : ℝ, 0 < t → 2*t < v →
      (∃ r, FixedRank κ π c p (Set.Ioo (0:ℝ) v) r) →
      mix κ π c p t + mix κ π c p (2*t) ≤ 1 := by
    by_cases vp : 0 < (v:ℝ)
    · filter_upwards [S.initial_diagonal hu μ π c vp] with p hp
      by_cases h : ∃ r, FixedRank κ π c p (Set.Ioo (0:ℝ) v) r
      · obtain ⟨r,hr⟩ := h
        have a := (ae_restrict_iff' (doubles_measurable measurableSet_Ioo)).mp (hp r hr)
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp a] with t ht
        exact fun pt tv _ ↦ ht pt ⟨⟨pt,by linarith⟩,by linarith,tv⟩
      exact Eventually.of_forall fun _ _ _ e ↦ (h e).elim
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun t pt tv _ ↦ by linarith
  filter_upwards [ae_all_iff.mpr each] with p hp
  filter_upwards [ae_all_iff.mpr hp] with t ht
  intro pt b r tb fr
  obtain ⟨v,tv,vb⟩ := exists_rat_btwn tb
  exact ht v pt tv ⟨r,fr.subset (Set.Ioo_subset_Ioo le_rfl vb.le)⟩

end Erdos197.Limits.Spectrum

end

/-! ## Mix Equal -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem mix_half {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W) :
    ∀ᵐ p ∂μ, ∀ᵐ t : ℝ, 0 < t → ∀ c, mix (S.labels w hu) π c p t = 1/2 := by
  let _ : Countable S.phase := S.small
  let κ := S.labels w hu
  filter_upwards [atResidue_full h.meas h.full,S.full_time w hu μ π,
    S.zero_branch hu μ π,S.both_ends hu μ π] with p d pos init no
  let E := fun c ↦ colourSet κ W c p
  let R := fun c ↦ colourRank κ c p
  let f := fun c t ↦ mix κ π c p t - 1/2
  have g (c) : Time.Profile π (E c) (R c) (f c) := h.profile d c (pos c) (init c)
  have opp (c x) : f (!c) x = -f c x := by
    unfold f
    linarith [mix_add κ π c p x]
  have last (a) : ¬ ∀ c, Set.Ioi a ⊆ oneRank π (E c) (R c) := by
    intro both
    exact no.2 a (fun c ↦ d.fixed_tail h.meas c (g c).visible (both c))
  filter_upwards [Time.equal g opp last] with t ht
  exact fun p' c ↦ sub_eq_zero.mp (ht p' c)

end Erdos197.Limits.Spectrum

end

/-! ## Full Rank Time -/

noncomputable section
namespace Erdos197.Limits.Time
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {E : Set (ℝ × Phases H)} {R : ℝ × Phases H → ℝ}
    (h : TimeOrder E R)
    (ge : ∀ᵐ t : ℝ, 0 < t → 1/2 ≤ μ.real (row E t))

include h ge

theorem interior_rank {I : Set ℝ} (op : IsOpen I) (p : I ⊆ Set.Ioi 0) {r : ℝ}
    (g : ∀ t ∈ I, rowFixed μ E R t r)
    {x y : ℝ} (a : x ∈ I) (m : (y+x)/2 ∈ I) :
    y ∈ interior {t | rowFixed μ E R t r} := by
  have o := op.preimage (show Continuous (fun z : ℝ ↦ (z+x)/2) by fun_prop)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (o.mem_nhds (x := y) m)
  intro z hz
  let D := I ∩ (fun v : ℝ ↦ (z+v)/2) ⁻¹' I
  have od : IsOpen D := op.inter (op.preimage (by fun_prop))
  have q : 0 < volume D := od.measure_pos volume ⟨x,a,hz⟩
  obtain ⟨v,⟨i,j⟩,u,w⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae q.ne'
    (ae_restrict_of_ae (ge.and (at_mid ge z)))
  exact h.extend_rank (r := r) (x := v) (z := (z+v)/2)
    ⟨u (p i),g _ i⟩ ⟨w (p j),g _ j⟩ (by ring)

theorem all_rank (v : Visible μ E) (ne : (oneRank μ E R).Nonempty) :
    ∃ r, ∀ t ∈ Set.Ioi (0:ℝ), rowFixed μ E R t r := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨l,lp,lx,_,d⟩ := component (open_oneRank μ E R)
    (fun k ↦ lt_irrefl (0:ℝ) k.1) hx.1 hx
  rcases d with sub|⟨u,xu,n,sub⟩
  · obtain ⟨r,g⟩ := v.fixed isPreconnected_Ioi Set.nonempty_Ioi sub
    refine ⟨r,?_⟩
    intro t ht
    have a : 2*l+1 ∈ Set.Ioi l := Set.mem_Ioi.mpr (by linarith)
    have m : (t+(2*l+1))/2 ∈ Set.Ioi l := Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp ht])
    have y := interior_rank h ge isOpen_Ioi (sub.trans Set.inter_subset_left) g a m
    exact interior_subset (s := {z | rowFixed μ E R z r}) y
  obtain ⟨r,g⟩ := v.fixed isPreconnected_Ioo ⟨x,lx,xu⟩ sub
  have b : (u+x)/2 ∈ Set.Ioo l u := ⟨by linarith,by linarith⟩
  have y := interior_rank h ge isOpen_Ioo (sub.trans Set.inter_subset_left) g ⟨lx,xu⟩ b
  exact (n ⟨lp.trans_lt (lx.trans xu),Set.mem_iUnion.mpr ⟨r,y⟩⟩).elim

end Erdos197.Limits.Time

end

/-! ## Rank Alternatives -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Residues × Phases H) Label} [IsMarkovKernel κ]
    {W : Set (ℝ × Residues × Phases H)} {ν : Measure (ℝ × Residues × Phases H)}
    {p : Residues}

def StripeRows (κ : Kernel (ℝ × Residues × Phases H) Label) (π : Measure (Phases H))
    (W : Set (ℝ × Residues × Phases H)) (c : Bool) (p : Residues) : Prop :=
  ∀ᵐ t : ℝ, 0 < t →
    (∃ g a, Striped π (row (colourSet κ W c p) t) (rowRank (colourRank κ c p) t) g a) ∧
    ∀ᵐ k ∂π, share κ c (t,p,k) = (row (colourSet κ W c p) t).indicator (fun _ ↦ (1:ℝ)) k

theorem Sections.alternatives (h : Sections κ ν W) (d : atResidue π W p) (c : Bool)
    (v : Time.Visible π (colourSet κ W c p))
    (half : ∀ᵐ t : ℝ, 0 < t → mix κ π c p t = 1/2) :
    (∃ r, FixedRank κ π c p (Set.Ioi 0) r) ∨ StripeRows κ π W c p := by
  let E := colourSet κ W c p
  let R := colourRank κ c p
  have g : TimeOrder E R := h.time_order c p
  have ge : ∀ᵐ t : ℝ, 0 < t → 1/2 ≤ π.real (row E t) := by
    filter_upwards [h.row_mass d c,half] with t a b
    exact fun tp ↦ (b tp).symm.trans_le (a tp).1
  by_cases ne : (oneRank π E R).Nonempty
  · obtain ⟨r,fixr⟩ := Time.all_rank g ge v ne
    exact .inl ⟨r,d.fixed measurableSet_Ioi fixr h.meas⟩
  right
  filter_upwards [g.outside (μ := π),ge,h.row_mass d c,half] with t a b m e
  intro p'
  obtain ⟨mass,s⟩ := a p' (fun u ↦ ne ⟨t,u⟩) (b p')
  exact ⟨s,(m p').2 (mass.trans (e p').symm).le⟩

end Erdos197.Limits

end

/-! ## Time Stripes -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem time_stripes {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W) :
    let _ : Countable S.phase := S.small
    ∀ᵐ p ∂μ, (∃ c, StripeRows (S.labels w hu) π W c p) ∧
      ∀ c, (∃ r, FixedRank (S.labels w hu) π c p (Set.Ioi 0) r) ∨
        StripeRows (S.labels w hu) π W c p := by
  intro small
  filter_upwards [atResidue_full h.meas h.full,S.full_time w hu μ π,
    S.mix_half hu μ π h,S.both_ends hu μ π] with p d pos half no
  have a (c : Bool) :=
    h.alternatives d c (h.visible d c (pos c)) (half.mono fun _ g t ↦ g t c)
  refine ⟨?_,a⟩
  by_contra! fail
  exact no.2 0 fun c ↦ (a c).resolve_right (fail c)

end Erdos197.Limits.Spectrum

end
