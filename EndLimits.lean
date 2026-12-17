import Density
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import RankOrder
import Statement
import WordEstimates

/-! ## End Bounds -/

noncomputable section
namespace Erdos197.EndWord

def precision : ℝ := 1 / 10^20
def scaleBound : ℕ := 10^40

theorem precision_pos : 0 < precision := by unfold precision; norm_num
theorem scaleBound_large : 32768 ≤ scaleBound := by unfold scaleBound; norm_num

variable {N : ℕ} {v : Word}

theorem Ready.allowed_error (r : Ready v N scaleBound) (b : ℕ)
    (nb : N ≤ b) (bu : b < 8*N) (ch : Change v b) :
    (10:ℝ)^40 * (errors v N b : ℝ) ≤ N := by
  have h := r.periodic b ((Nat.div_le_self _ _).trans nb) bu ch
  have e : scaleBound*errors v N b ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by
      have := scaleBound_large; omega : 0 < scaleBound))).trans h
  unfold scaleBound at e
  exact_mod_cast e

theorem unit_bound {z : ℂ} (hz : ‖z‖ = 1) (v : Word) (N : ℕ) :
    ‖peak v N z‖ * gap z 1 ≤ 2+2*(errors v N 1 : ℝ) := by
  have comp := norm_sub_le_norm_sub_add_norm_sub
    (peak v N z*z^1) (oscSum v N z 1) (peak v N z)
  have c := peak_error hz v N 1
  rw [norm_sub_rev] at c
  have d : ‖oscSum v N z 1 - peak v N z‖ ≤ 2 := by
    simpa only [peak,Nat.cast_one,mul_one] using
      osc_between v N hz (by decide : 1 ≤ 0+1) (by decide : 0 ≤ 1+1)
  rw [gap,← norm_mul,mul_sub,mul_one]
  linarith

theorem Ready.strong_peak (r : Ready v N scaleBound) :
    ∃ (z : ℂ) (h : ℕ), ‖z‖ = 1 ∧ 0 < ‖peak v N z‖ ∧
      (N : ℝ) ≤ 10000000*‖peak v N z‖ ∧ h ≤ N ∧
      10000000000*(h : ℝ) ≤ precision*‖peak v N z‖ ∧
      8*1000000000*precision ≤ gap z h ∧ gap z 1 ≤ precision := by
  obtain ⟨h,z,short,hz,large⟩ := burst_peak r scaleBound_large
  have k := scaleBound_large
  have kn := r.big
  have u : scaleBound*errors v N 1 ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega : 0 < scaleBound))).trans r.unit
  have hn : h ≤ N := by
    have := Nat.mul_le_mul_right h k
    omega
  unfold scaleBound at short kn u
  have sr : (10:ℝ)^40*h ≤ 8*N := by exact_mod_cast short
  have nr : (10:ℝ)^40 ≤ N := by exact_mod_cast kn
  have ur : (10:ℝ)^40*(errors v N 1 : ℝ) ≤ N := by exact_mod_cast u
  have np : 0 < (N : ℝ) := by linarith
  have A := (abs_le.mp (peak_gap hz v N h)).2
  have B := mul_le_mul_of_nonneg_left (gap_two hz h) (norm_nonneg (peak v N z))
  have vp : (N : ℝ) ≤ 10000000*‖peak v N z‖ := by linarith
  have pp : 0 < ‖peak v N z‖ := by linarith
  refine ⟨z,h,hz,pp,vp,hn,?_,?_,?_⟩
  · unfold precision
    linarith
  · by_contra! no
    have e := mul_lt_mul_of_pos_left no pp
    have b : ‖peak v N z‖ ≤ 3*(N : ℝ) := osc_bound v N hz 0
    unfold precision at e
    linarith
  · apply (mul_le_mul_iff_right₀ pp).mp
    unfold precision
    linarith [unit_bound hz v N]

end Erdos197.EndWord

end

/-! ## Balance -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory

theorem balanced_inter {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A B : Set X} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ha : μ.real A = 1/2) (hb : μ.real B = 1/2) :
    μ.real (Aᶜ ∩ Bᶜ) = μ.real (A ∩ B) := by
  rw [← Set.compl_union,measureReal_compl (ma.union mb),probReal_univ]
  linarith [measureReal_union_add_inter (μ := μ) (s := A) mb]

theorem disjoin_half {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A B : Set X} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ha : μ.real A = 1/2) (hb : μ.real B = 1/2) :
    ∃ E, MeasurableSet E ∧ μ.real E ≤ 2 * μ.real (A ∩ B) ∧
      ∀ p ∉ E, (p ∈ A ↔ p ∉ B) := by
  refine ⟨(A ∩ B) ∪ (Aᶜ ∩ Bᶜ),(ma.inter mb).union (ma.compl.inter mb.compl),?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [balanced_inter ma mb ha hb,two_mul]
  intro p hp
  exact ⟨fun a b ↦ hp (.inl ⟨a,b⟩),fun b ↦
    Classical.byContradiction fun a ↦ hp (.inr ⟨a,b⟩)⟩

variable {d : ℕ} [NeZero d]

def residueSet (a : ZMod d) := {p | residueMap d p = a}

theorem residue_clopen (a : ZMod d) : IsClopen (residueSet a) :=
  (isClopen_discrete ({a} : Set (ZMod d))).preimage (residue_continuous d)

variable [MeasurableSpace Residues] [BorelSpace Residues]

theorem residue_measurable (a : ZMod d) : MeasurableSet (residueSet a) :=
  (residue_clopen a).isClosed.measurableSet

theorem residue_mass (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (a : ZMod d) : μ.real (residueSet a) = 1/(d : ℝ) := by
  have e : cell a = (residueSet a).indicator (fun _ ↦ (1 : ℝ)) := by
    funext p
    by_cases h : residueMap d p = a <;> simp [cell,residueSet,h]
  rw [← cell_mean μ a,e,integral_indicator (residue_measurable a),setIntegral_const,
    smul_eq_mul,mul_one]

end Erdos197.Limits

end

/-! ## Test Area -/

noncomputable section
namespace Erdos197.Limits.Test
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] [MeasurableSpace Residues] (T : Test)
    (κ : Kernel (ℝ × Residues × K) Label) (π : Measure K)

def area (p : Residues) : ℝ :=
  ∫ k, ∫ t, T.prob κ (t,p,k) ∂volume ∂π

theorem area_on (p : Residues) :
    T.area κ π p =
      ∫ k, ∫ t in Set.Ioo (T.start : ℝ) T.stop, T.prob κ (t,p,k) ∂volume ∂π := by
  unfold area
  apply integral_congr_ae
  filter_upwards with k
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ ht ↦ T.prob_off κ ht).symm

variable [IsProbabilityMeasure π] [IsMarkovKernel κ]

theorem area_bounds (p : Residues) (ord : (T.start : ℝ) ≤ T.stop) :
    0 ≤ T.area κ π p ∧ T.area κ π p ≤ (T.stop : ℝ) - T.start := by
  let I := Set.Ioo (T.start : ℝ) (T.stop : ℝ)
  have fin : volume I ≠ ⊤ := by unfold I; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have le (k : K) : (∫ t in I, T.prob κ (t,p,k)) ≤ (T.stop : ℝ) - T.start := by
    apply le_trans (integral_mono_of_nonneg
      (Eventually.of_forall fun t ↦ (T.prob_bounds κ (t,p,k)).1)
      (integrableOn_const (C := (1 : ℝ)) fin)
      (Eventually.of_forall fun t ↦ (T.prob_bounds κ (t,p,k)).2))
    unfold I
    rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ord)]
  rw [area_on]
  have nn (k : K) : 0 ≤ ∫ t in I, T.prob κ (t,p,k) :=
    integral_nonneg fun t ↦ (T.prob_bounds κ _).1
  refine ⟨integral_nonneg nn,?_⟩
  apply le_trans (integral_mono_of_nonneg (Eventually.of_forall nn)
    (integrable_const ((T.stop : ℝ) - T.start)) (Eventually.of_forall le))
  simp

variable [TopologicalSpace K] [T2Space K] [SecondCountableTopology K] [CompactSpace K]
    [BorelSpace K] [BorelSpace Residues] (μ : Measure Residues) [IsProbabilityMeasure μ]

theorem area_integrable : Integrable (T.area κ π) μ := by
  have h := T.prob_integrable κ ((volume : Measure ℝ).prod (μ.prod π))
  exact h.integral_prod_right.integral_prod_left

theorem area_cell {d : ℕ} [NeZero d] (r : ZMod d) :
    (∫ x, T.prob κ x * cell r x.2.1 ∂(volume.prod (μ.prod π))) =
      ∫ p in residueSet r, T.area κ π p ∂μ := by
  let ν := (volume : Measure ℝ).prod (μ.prod π)
  have h := T.prob_integrable κ ν
  have i : Integrable (fun x ↦ T.prob κ x * cell r x.2.1) ν := by
    apply h.norm.mono' (h.aestronglyMeasurable.mul
      ((cell_continuous r).comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable)
    filter_upwards with x
    change ‖T.prob κ x * cell r x.2.1‖ ≤ ‖T.prob κ x‖
    rw [norm_mul,Real.norm_eq_abs (cell r _),abs_of_nonneg (cell_bounds r _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (cell_bounds r _).2
  rw [integral_prod_symm _ i,integral_prod _ i.integral_prod_right,
    ← integral_indicator (residue_measurable r)]
  simp only [integral_mul_const]
  apply integral_congr_ae
  filter_upwards with p
  by_cases e : residueMap d p = r <;> simp [area,residueSet,cell,e]

end Erdos197.Limits.Test

end

/-! ## Lane Area -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology Finset
open scoped Classical

namespace Test

variable (T : Test) (w : Avoiding) (N : ℕ) {d : ℕ} (r : ZMod d)

def selected : Finset ℕ :=
  (range ((exists_nat_gt (T.stop : ℝ)).choose * N)).filter fun j ↦
    T.holds w N j ∧ (j : ZMod d) = r

theorem mem_selected {j : ℕ} :
    j ∈ T.selected w N r ↔ T.holds w N j ∧ (j : ZMod d) = r := by
  rw [selected,mem_filter,mem_range]
  refine ⟨And.right,fun h ↦ ⟨?_,h⟩⟩
  have bd := h.1.2.1.trans_le
    (mul_le_mul_of_nonneg_right (exists_nat_gt (T.stop : ℝ)).choose_spec.le (Nat.cast_nonneg N))
  exact_mod_cast bd

end Test

namespace Spectrum

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (w : Avoiding) (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddLeftInvariant]

theorem lane_area (T : Test) (ha : 0 ≤ (T.start : ℝ)) {d : ℕ} [NeZero d] (r : ZMod d) :
    Tendsto (fun n : ℕ ↦ ((T.selected w n r).card : ℝ) / n) (U : Filter ℕ)
      (𝓝 (∫ p in residueSet r, T.area (S.labels w hu) π p ∂μ)) := by
  let _ : Countable S.phase := S.small
  rw [← T.area_cell]
  have cv := S.test_real w T hu (μ.prod π) ha (exists_nat_gt (T.stop : ℝ)).choose_spec.le
    (fun x ↦ cell r x.2.1) ((cell_continuous r).comp (continuous_fst.comp continuous_snd))
    (fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (cell_bounds r _).1]
      exact (cell_bounds r _).2)
  apply cv.congr'
  filter_upwards with n
  simp only [cell,S.residue_location d,Int.cast_natCast,Test.selected,← ite_and,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]

end Spectrum
end Erdos197.Limits

end

/-! ## Portion -/

noncomputable section
namespace Erdos197.Limits
open Finset
open scoped Classical

def portion (F : ℕ → Prop) (l u : ℝ) : Finset ℕ :=
  (range ⌈u⌉₊).filter fun i ↦ l < (i : ℝ) ∧ F i

theorem mem_portion {F : ℕ → Prop} {l u : ℝ} {i : ℕ} :
    i ∈ portion F l u ↔ l < (i : ℝ) ∧ (i : ℝ) < u ∧ F i := by
  rw [portion,mem_filter,mem_range,Nat.lt_ceil]
  exact ⟨fun h ↦ ⟨h.2.1,h.1,h.2.2⟩,fun h ↦ ⟨h.2.1,h.1,h.2.2⟩⟩

theorem portion_le_one (l : ℝ) (S : Finset ℕ)
    (thin : ∀ i ∈ S, l < (i : ℝ) ∧ (i : ℝ) ≤ l+1) : S.card ≤ 1 := by
  have le (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) : i ≤ j := by
    by_contra! bad
    have b : (j : ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith [(thin i hi).2,(thin j hj).1]
  exact card_le_one.mpr fun _ hi _ hj ↦ le_antisymm (le _ _ hi hj) (le _ _ hj hi)

theorem portion_shift (F : ℕ → Prop) (l u : ℝ) {a : ℝ} (p : 0 ≤ a) (b : a < 1) :
    |((portion F (l-a) (u-a)).card : ℝ) - (portion F l u).card| ≤ 1 := by
  let S := portion F (l-a) (u-a)
  let T := portion F l u
  have ls : (S \ T).card ≤ 1 := by
    apply portion_le_one (l-a)
    intro i hi
    obtain ⟨x,y⟩ := mem_sdiff.mp hi
    obtain ⟨lo,up,f⟩ := mem_portion.mp x
    have c : (i : ℝ) ≤ l := not_lt.mp fun h ↦
      y (mem_portion.mpr ⟨h,by linarith,f⟩)
    exact ⟨lo,by linarith⟩
  have lt : (T \ S).card ≤ 1 := by
    apply portion_le_one (u-1)
    intro i hi
    obtain ⟨x,y⟩ := mem_sdiff.mp hi
    obtain ⟨lo,up,f⟩ := mem_portion.mp x
    have c : u-a ≤ (i : ℝ) := not_lt.mp fun h ↦
      y (mem_portion.mpr ⟨by linarith,h,f⟩)
    exact ⟨by linarith,by linarith⟩
  have st : S.card ≤ T.card+1 := by
    have h := card_le_card (show S ⊆ T ∪ (S \ T) by grind)
    exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left ls _))
  have ts : T.card ≤ S.card+1 := by
    have h := card_le_card (show T ⊆ S ∪ (T \ S) by grind)
    exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left lt _))
  change |(S.card : ℝ) - T.card| ≤ 1
  have u₁ : (S.card : ℝ) ≤ T.card + 1 := by exact_mod_cast st
  have u₂ : (T.card : ℝ) ≤ S.card + 1 := by exact_mod_cast ts
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Erdos197.Limits

end

/-! ## Reindex Test -/

noncomputable section
namespace Erdos197.Limits
open Finset
open scoped Classical

def inClass (q i : ℕ) (F : ℕ → Prop) (x : ℕ) : Prop := x ≡ i [MOD q] ∧ F x

namespace Test
variable (T : Test) (w : Avoiding) (N : ℕ) (d b q i : ℕ)

def passes (x : ℕ) : Prop :=
  w.color (b+d*x) = T.color ∧ (T.lo : ℝ) < score w N (b+d*x) ∧
    score w N (b+d*x) < T.hi

theorem selected_iff [NeZero d] [NeZero q] (x : ℕ) :
    b+d*x ∈ T.selected w N (↑(b+d*i) : ZMod (d*q)) ↔
      x ∈ portion (inClass q i (T.passes w N d b))
        ((T.start : ℝ)*N/d - b/d) ((T.stop : ℝ)*N/d - b/d) := by
  rw [mem_selected,mem_portion,ZMod.natCast_eq_natCast_iff]
  have eq : b+d*x ≡ b+d*i [MOD d*q] ↔ x ≡ i [MOD q] :=
    ⟨fun e ↦ Nat.ModEq.mul_left_cancel' (NeZero.ne d) (Nat.ModEq.add_left_cancel' b e),
      fun e ↦ (e.mul_left' d).add_left b⟩
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [eq,← sub_div,← sub_div,div_lt_iff₀ dp,lt_div_iff₀ dp]
  unfold holds inClass passes
  push_cast
  rw [mul_comm (x : ℝ) d]
  constructor
  · rintro ⟨⟨l,u,h⟩,e⟩
    exact ⟨by linarith,by linarith,e,h⟩
  rintro ⟨l,u,e,h⟩
  exact ⟨⟨by linarith,by linarith,h⟩,e⟩

theorem reindex [NeZero d] [NeZero q] (bd : b < d) :
    |((T.selected w N (↑(b+d*i) : ZMod (d*q))).card : ℝ) -
      (portion (inClass q i (T.passes w N d b))
        ((T.start : ℝ)*N/d) ((T.stop : ℝ)*N/d)).card| ≤ 1 := by
  let S := portion (inClass q i (T.passes w N d b))
    ((T.start : ℝ)*N/d - b/d) ((T.stop : ℝ)*N/d - b/d)
  have eq : S.image (fun x ↦ b+d*x) =
      T.selected w N (↑(b+d*i) : ZMod (d*q)) := by
    ext j
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (T.selected_iff w N d b q i x).mpr hx
    intro h
    have e := ((T.mem_selected w N _).mp h).2
    rw [ZMod.natCast_eq_natCast_iff] at e
    have a : j%d = b := by
      have he : j%d = (b+d*i)%d := e.of_dvd (dvd_mul_right d q)
      rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bd] at he
    have g : b+d*(j/d) = j := by
      have t := Nat.mod_add_div j d
      rwa [a] at t
    refine ⟨j/d,(T.selected_iff w N d b q i _).mp ?_,g⟩
    rwa [g]
  have inj : Function.Injective (fun x : ℕ ↦ b+d*x) :=
    fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left (NeZero.pos d) (Nat.add_left_cancel e)
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← eq,card_image_of_injective _ inj]
  exact portion_shift _ _ _ (div_nonneg (Nat.cast_nonneg _) dp.le)
    ((div_lt_one dp).mpr (Nat.cast_lt.mpr bd))

end Test
end Erdos197.Limits

end

/-! ## Reindex Area -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology

def wordScale (s : ℚ) (d n : ℕ) : ℝ := (s : ℝ) * n / d

def wordCount (M : ℝ) (a b : ℚ) (q i : ℕ) (F : ℕ → Prop) : ℝ :=
  (q : ℝ) * (portion (inClass q i F) ((a : ℝ)*M) ((b : ℝ)*M)).card / M

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (w : Avoiding) (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddLeftInvariant]

theorem reindex_area (T : Test) (ha : 0 ≤ (T.start : ℝ))
    {d b q : ℕ} [NeZero d] [NeZero q] (bd : b < d) (i : ℕ) :
    Tendsto (fun n : ℕ ↦
      ((portion (inClass q i (T.passes w n d b)) ((T.start : ℝ)*n/d)
        ((T.stop : ℝ)*n/d)).card : ℝ) / n)
      (U : Filter ℕ) (𝓝 (∫ p in residueSet ((↑(b+d*i) : ZMod (d*q))),
        T.area (S.labels w hu) π p ∂μ)) := by
  have cv := S.lane_area w hu μ π T ha ((↑(b+d*i) : ZMod (d*q)))
  have inf : Tendsto (fun n : ℕ ↦ (n : ℝ)) (U : Filter ℕ) atTop :=
    tendsto_atTop.mpr fun x ↦ (hu x).mono fun _ h ↦ h.le
  have v : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) (U : Filter ℕ) (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp inf
  have down := cv.sub v
  have up := cv.add v
  rw [sub_zero] at down
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le down up
  · intro n
    have le := (abs_le.mp (T.reindex w n d b q i bd)).2
    simp only [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  intro n
  have le := (abs_le.mp (T.reindex w n d b q i bd)).1
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem word_area (T : Test) {s a u : ℚ} (sp : 0 < (s : ℝ)) (ap : 0 < (a : ℝ))
    (l : T.start = s*a) (r : T.stop = s*u)
    {d b q : ℕ} [NeZero d] [NeZero q] (bd : b < d) (i : ℕ) :
    Tendsto (fun n : ℕ ↦ wordCount (wordScale s d n) a u q i (T.passes w n d b))
      (U : Filter ℕ) (𝓝 (((d*q : ℕ) : ℝ) / s *
        ∫ p in residueSet ((↑(b+d*i) : ZMod (d*q))), T.area (S.labels w hu) π p ∂μ)) := by
  have ha : 0 ≤ (T.start : ℝ) := by rw [l,Rat.cast_mul]; positivity
  have e := (S.reindex_area w hu μ π T ha (q := q) bd i).const_mul (((d*q : ℕ) : ℝ) / s)
  apply e.congr'
  filter_upwards [hu 0] with n hn
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [wordCount,wordScale,l,r,Rat.cast_mul,Rat.cast_mul,Nat.cast_mul,
    show (s : ℝ) * a * n / d = (a : ℝ) * ((s : ℝ)*n/d) by ring,
    show (s : ℝ) * u * n / d = (u : ℝ) * ((s : ℝ)*n/d) by ring]
  field_simp

end Spectrum
end Erdos197.Limits

end

/-! ## Streams -/

noncomputable section
namespace Erdos197.Limits
open Filter Topology

/-- A family of integer words on increasing real scales. The first index
specifies the word and the second specifies how far along that word to look. -/
structure Streams (F : Ultrafilter (ℕ × ℕ)) where
  w : ℕ → Avoiding
  M : ℕ × ℕ → ℝ
  large : ∀ R : ℕ → ℝ, ∀ᶠ z in F, R z.1 < M z
  mass : Bool → ℚ → ℚ → ℝ
  complement : ∀ c (a b : ℚ), 0 < (a : ℝ) → (a : ℝ) < b →
    mass c a b + mass (!c) a b = (b : ℝ) - a
  double : ∀ c (a b : ℚ), 0 < (a : ℝ) → (a : ℝ) < b →
    mass c a b + mass c (2*a) (2*b)/2 = (b : ℝ) - a
  counts : ∀ c (a b : ℚ), 0 < (a : ℝ) → (a : ℝ) < b → ∀ h i : ℕ,
    Tendsto (fun z ↦ wordCount (M z) a b (2^h) i (fun x ↦ (w z.1).color x = c))
      (F : Filter (ℕ × ℕ)) (𝓝 (mass c a b))
  clean : ℕ → Bool → ℕ × ℕ → ℕ → Prop
  colored : ∀ h c z x, clean h c z x → (w z.1).color x = c
  good_counts : ∀ c (a b : ℚ), 0 < (a : ℝ) → (a : ℝ) < b → ∀ h i : ℕ,
    Tendsto (fun z ↦ wordCount (M z) a b (2^h) i (clean h c z))
      (F : Filter (ℕ × ℕ)) (𝓝 (mass c a b))
  code : ∀ h : ℕ, Bool → Code (2^h)
  order : ∀ h c, ∀ᶠ z in F, ∀ x y, clean h c z x → clean h c z y →
    (code h c).idx x < (code h c).idx y → (w z.1).pos x < (w z.1).pos y

namespace Streams
variable {F : Ultrafilter (ℕ × ℕ)} (S : Streams F)

theorem grows : Tendsto S.M (F : Filter (ℕ × ℕ)) atTop :=
  tendsto_atTop.mpr fun r ↦ (S.large (fun _ ↦ r)).mono fun _ h ↦ h.le

theorem early_small (r : ℕ → ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ z in F, r z.1 < ε * S.M z := by
  filter_upwards [S.large (fun j ↦ r j/ε)] with z h
  exact (div_lt_iff₀' ep).mp h

theorem early_before (k : ℕ → ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ z in F, ∀ f ≤ k z.1, ∀ x : ℕ, ε * S.M z < x →
      (S.w z.1).color x = (S.w z.1).color f → (S.w z.1).pos f < (S.w z.1).pos x := by
  let B (j f : ℕ) := ((S.w j).early f).choose
  let R (j) := (Finset.range (k j+1)).sup (B j)
  filter_upwards [S.early_small (fun j ↦ R j) ep] with z hz
  intro f hf x hx
  have le : B z.1 f ≤ R z.1 :=
    Finset.le_sup (f := B z.1) (Finset.mem_range.mpr (by omega))
  have g : R z.1 < x := by exact_mod_cast hz.trans hx
  exact ((S.w z.1).early f).choose_spec x (le.trans g.le)

end Streams
end Erdos197.Limits

end

/-! ## Real Profile -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology

variable {F : Ultrafilter (ℕ × ℕ)} (S : Streams F)

/-- The inner and outer rational tests that fix the mass of a real interval. -/
structure Fits (c : Bool) (a b L : ℝ) : Prop where
  lower : ∀ s t : ℚ, a < (s : ℝ) → (s : ℝ) < t → (t : ℝ) < b → S.mass c s t ≤ L
  upper : ∀ s t : ℚ, 0 < (s : ℝ) → (s : ℝ) < a → b < (t : ℝ) → L ≤ S.mass c s t

variable {S} {a b L R : ℝ} {c : Bool}

theorem Fits.sum (h : S.Fits c a b L) (g : S.Fits (!c) a b R)
    (ap : 0 < a) (ab : a < b) : L + R = b - a := by
  apply le_antisymm
  · by_contra! ne
    obtain ⟨s,x,y⟩ := exists_rat_btwn (show max 0 (b-(L+R)) < a by
      rw [max_lt_iff]; exact ⟨ap,by linarith⟩)
    obtain ⟨sx,sy⟩ := max_lt_iff.mp x
    obtain ⟨t,u,v⟩ := exists_rat_btwn (show b < (s : ℝ)+(L+R) by linarith)
    linarith [h.upper s t sx y u,g.upper s t sx y u,
      S.complement c s t sx (y.trans (ab.trans u))]
  by_contra! ne
  obtain ⟨s,x,y⟩ := exists_rat_btwn (show a < min b (b-(L+R)) by
    rw [lt_min_iff]; exact ⟨ab,by linarith⟩)
  obtain ⟨sx,sy⟩ := lt_min_iff.mp y
  obtain ⟨t,u,v⟩ := exists_rat_btwn (show max (s : ℝ) (s+(L+R) : ℝ) < b by
    rw [max_lt_iff]; exact ⟨sx,by linarith⟩)
  obtain ⟨st,j⟩ := max_lt_iff.mp u
  linarith [h.lower s t x st v,g.lower s t x st v,S.complement c s t (ap.trans x) st]

theorem Fits.half (h : S.Fits c (2*a) (2*b) L) (ap : 0 < a) (ab : a < b) :
    S.Fits (!c) a b (L/2) := by
  have eq (s t : ℚ) (sp : 0 < (s : ℝ)) (st : (s : ℝ) < t) :
      S.mass (!c) s t = S.mass c (2*s) (2*t) / 2 := by
    linarith [S.double c s t sp st,S.complement c s t sp st]
  constructor
  · intro s t as' st tb
    rw [eq s t (ap.trans as') st]
    exact div_le_div_of_nonneg_right (h.lower (2*s) (2*t) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)) (by norm_num)
  intro s t sp sa bt
  rw [eq s t sp (sa.trans (ab.trans bt))]
  exact div_le_div_of_nonneg_right (h.upper (2*s) (2*t) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)) (by norm_num)

end Erdos197.Limits.Streams

end

/-! ## Calibration -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset

abbrev Stage := ℕ × ℕ

variable {F : Ultrafilter Stage} (S : Streams F)

def weight (E : Stage → Finset ℕ) (z : Stage) : ℝ := ((E z).card : ℝ) / S.M z

def edge (a : ℝ) (z : Stage) := a * S.M z

def band (P : Stage → ℕ → Prop) (l u : Stage → ℝ) (z : Stage) : Finset ℕ :=
  portion (P z) (l z) (u z)

def Cut (l : Stage → ℝ) (a : ℝ) :=
  Tendsto (fun z ↦ l z / S.M z) (F : Filter Stage) (𝓝 a)

theorem positive : ∀ᶠ z in F, 0 < S.M z := S.large (fun _ ↦ 0)

theorem fixed (a : ℝ) : S.Cut (S.edge a) a := by
  apply tendsto_const_nhds.congr'
  filter_upwards [S.positive] with z hz
  exact (mul_div_cancel_right₀ a hz.ne').symm

def Calibrated (P : Stage → ℕ → Prop) (q : ℕ) (c : Bool) :=
  ∀ r s : ℚ, 0 < (r : ℝ) → (r : ℝ) < s →
    Tendsto (fun z ↦ (q : ℝ) * S.weight (band P (S.edge r) (S.edge s)) z)
      (F : Filter Stage) (𝓝 (S.mass c r s))

variable {S} {P : Stage → ℕ → Prop} {q : ℕ} {c : Bool} {l u : Stage → ℝ} {a b : ℝ}

theorem Cut.lt (h : S.Cut l a) (g : S.Cut u b) (ab : a < b) :
    ∀ᶠ z in F, l z < u z := by
  obtain ⟨m,am,mb⟩ := exists_between ab
  filter_upwards [S.positive,Tendsto.eventually h (gt_mem_nhds am),
    Tendsto.eventually g (lt_mem_nhds mb)] with z hz le ge
  exact (div_lt_div_iff_of_pos_right hz).mp (lt_trans le ge)

theorem weight_mono {E D : Stage → Finset ℕ} (h : ∀ᶠ z in F, E z ⊆ D z) :
    ∀ᶠ z in F, S.weight E z ≤ S.weight D z := by
  filter_upwards [h,S.positive] with z hz p
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hz)) p.le

theorem band_mono {r s : Stage → ℝ} (P : Stage → ℕ → Prop) (q : ℕ)
    (h : ∀ᶠ z in F, l z < r z) (g : ∀ᶠ z in F, s z < u z) :
    ∀ᶠ z in F, (q : ℝ) * S.weight (band P r s) z ≤ (q : ℝ) * S.weight (band P l u) z := by
  apply Eventually.mono (weight_mono (S := S) (E := band P r s) (D := band P l u) ?_)
    (fun _ hv ↦ mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  filter_upwards [h,g] with z hz gz
  intro x hx
  obtain ⟨v,w,e⟩ := mem_portion.mp hx
  exact mem_portion.mpr ⟨hz.trans v,w.trans gz,e⟩

theorem Calibrated.real (hc : S.Calibrated P q c) (hl : S.Cut l a) (hu : S.Cut u b)
    (ap : 0 < a) (ab : a < b) :
    ∃ L : ℝ, Tendsto (fun z ↦ (q : ℝ) * S.weight (band P l u) z)
      (F : Filter Stage) (𝓝 L) ∧ S.Fits c a b L := by
  let v (z : Stage) := (q : ℝ) * S.weight (band P l u) z
  have outside (r s : ℚ) (ra : (r : ℝ) < a) (bs : b < (s : ℝ)) :=
    band_mono (S := S) P q ((S.fixed r).lt hl ra) (hu.lt (S.fixed s) bs)
  obtain ⟨r,rp,ra⟩ := exists_rat_btwn ap
  obtain ⟨s,bs,_⟩ := exists_rat_btwn (show b < b + 1 by linarith)
  let C := S.mass c r s + 1
  have top : ∀ᶠ z in F, (q : ℝ) * S.weight (band P (S.edge r) (S.edge s)) z < C :=
    (hc r s rp (ra.trans (ab.trans bs))).eventually (gt_mem_nhds (by unfold C; linarith))
  have mem : Set.Icc 0 C ∈ F.map v := by
    change ∀ᶠ z in F, v z ∈ Set.Icc 0 C
    filter_upwards [outside r s ra bs,top,S.positive] with z h g p
    exact ⟨by unfold v weight; positivity,h.trans g.le⟩
  obtain ⟨L,_,lim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ mem
  have t : Tendsto v (F : Filter Stage) (𝓝 L) := lim
  refine ⟨L,t,⟨?_,?_⟩⟩
  · intro i j ai ij jb
    exact le_of_tendsto_of_tendsto (hc i j (ap.trans ai) ij) t
      (band_mono (S := S) P q (hl.lt (S.fixed i) ai) ((S.fixed j).lt hu jb))
  intro i j ip ia bj
  exact le_of_tendsto_of_tendsto t (hc i j ip (ia.trans (ab.trans bj))) (outside i j ia bj)

end Erdos197.Limits.Streams

end

/-! ## Sparse -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset
open scoped Classical

variable {F : Ultrafilter Stage} (S : Streams F)

def Sparse (E : Stage → Finset ℕ) :=
  Tendsto (S.weight E) (F : Filter Stage) (𝓝 0)

theorem weight_nonneg (E : Stage → Finset ℕ) :
    ∀ᶠ z in F, 0 ≤ S.weight E z := by
  filter_upwards [S.positive] with z hz
  unfold weight
  positivity

variable {S} {E D : Stage → Finset ℕ}

theorem Sparse.of_card (h : S.Sparse D) (le : ∀ᶠ z in F, (E z).card ≤ (D z).card) :
    S.Sparse E := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (S.weight_nonneg E)
  filter_upwards [le,S.positive] with z hz hp
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hz) hp.le

theorem Sparse.mono (h : S.Sparse D) (le : ∀ᶠ z in F, E z ⊆ D z) : S.Sparse E :=
  h.of_card (le.mono fun _ he ↦ card_le_card he)

theorem Sparse.union (h : S.Sparse E) (g : S.Sparse D) :
    S.Sparse (fun z ↦ E z ∪ D z) := by
  have up := Tendsto.add h g
  rw [zero_add] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up (S.weight_nonneg _)
  filter_upwards [S.positive] with z hp
  unfold weight
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le (E z) (D z)) hp.le

theorem sparse_sdiff {L : ℝ}
    (h : Tendsto (S.weight E) (F : Filter Stage) (𝓝 L))
    (g : Tendsto (S.weight D) (F : Filter Stage) (𝓝 L))
    (sub : ∀ᶠ z in F, D z ⊆ E z) : S.Sparse (fun z ↦ E z \ D z) := by
  have t := h.sub g
  rw [sub_self] at t
  apply t.congr'
  filter_upwards [sub] with z hz
  unfold weight
  rw [card_sdiff_of_subset hz,Nat.cast_sub (card_le_card hz),sub_div]

theorem Sparse.inject (h : S.Sparse D) (f : Stage → ℕ → ℕ)
    (maps : ∀ᶠ z in F, ∀ x ∈ E z, f z x ∈ D z)
    (inj : ∀ᶠ z in F, ∀ x ∈ E z, ∀ y ∈ E z, f z x = f z y → x = y) :
    S.Sparse E := by
  apply h.of_card
  filter_upwards [maps,inj] with z hz hi
  exact card_le_card_of_injOn (f z) (fun x hx ↦ hz x hx)
    (fun x hx y hy he ↦ hi x hx y hy he)

def failures (P : Stage → ℕ → Prop) (l u : Stage → ℝ) :=
  band (fun z x ↦ ¬P z x) l u

def Usually (S : Streams F) (P : Stage → ℕ → Prop) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → S.Sparse (failures P (S.edge a) (S.edge b))

variable {P Q : Stage → ℕ → Prop}

theorem mem_failures {l u : Stage → ℝ} {z : Stage} {x : ℕ} :
    x ∈ failures P l u z ↔ l z < x ∧ (x : ℝ) < u z ∧ ¬ P z x :=
  mem_portion

theorem Usually.mono (h : S.Usually P) (imp : ∀ᶠ z in F, ∀ x, P z x → Q z x) :
    S.Usually Q := by
  intro a b ap ab
  apply (h a b ap ab).mono
  filter_upwards [imp] with z hz
  intro x hx
  obtain ⟨l,u,n⟩ := mem_failures.mp hx
  exact mem_failures.mpr ⟨l,u,fun p ↦ n (hz x p)⟩

theorem Usually.and (h : S.Usually P) (g : S.Usually Q) :
    S.Usually (fun z x ↦ P z x ∧ Q z x) := by
  intro a b ap ab
  apply ((h a b ap ab).union (g a b ap ab)).mono
  filter_upwards with z
  intro x hx
  obtain ⟨l,u,n⟩ := mem_failures.mp hx
  by_cases e : P z x
  · exact mem_union_right _ (mem_failures.mpr ⟨l,u,fun q ↦ n ⟨e,q⟩⟩)
  · exact mem_union_left _ (mem_failures.mpr ⟨l,u,e⟩)

end Erdos197.Limits.Streams

end

/-! ## Bulk -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset

variable {F : Ultrafilter Stage} (S : Streams F)

abbrev Sample := Stage × ℕ

theorem usually_full {P : Stage → ℕ → Prop}
    (h : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ z in F,
      ∀ x : ℕ, S.edge a z < x → (x : ℝ) < S.edge b z → P z x) :
    S.Usually P := by
  intro a b ap ab
  apply tendsto_const_nhds.congr'
  filter_upwards [h a b ap ab] with z hz
  have e : failures P (S.edge a) (S.edge b) z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨v,w,n⟩ := mem_failures.mp hx
    exact n (hz x v w)
  simp [weight,e]

/-- A statement on scaled words holds in this filter exactly when its
exceptions on each compact positive interval have negligible count. -/
def bulk : Filter Sample where
  sets := {U | S.Usually (fun z x ↦ (z,x) ∈ U)}
  univ_sets := S.usually_full (by intros; exact Eventually.of_forall fun _ _ _ _ ↦ Set.mem_univ _)
  sets_of_superset := by
    intro U V h le
    exact Usually.mono h (Eventually.of_forall fun _ _ hu ↦ le hu)
  inter_sets := by
    intro U V h g
    exact Usually.and h g

theorem bulk_iff {P : Stage → ℕ → Prop} :
    (∀ᶠ p in S.bulk, P p.1 p.2) ↔ S.Usually P := Iff.rfl

theorem base {P : Stage → Prop} (h : ∀ᶠ z in F, P z) :
    ∀ᶠ p in S.bulk, P p.1 := by
  apply S.usually_full (P := fun z _ ↦ P z)
  intro a b _ _
  exact h.mono fun _ hz _ _ _ ↦ hz

theorem above (R : ℕ → ℕ) : ∀ᶠ p in S.bulk, R p.1.1 < p.2 := by
  apply S.usually_full (P := fun z x ↦ R z.1 < x)
  intro a b ap _
  filter_upwards [S.early_small (fun j ↦ R j) ap] with z hz
  intro x hx _
  exact_mod_cast hz.trans hx

def Inside (a b : ℝ) (z : Stage) (x : ℕ) :=
  S.edge a z < x ∧ (x : ℝ) < S.edge b z

theorem transfer {P : Sample → Prop} (h : ∀ᶠ p in S.bulk, P p)
    (T : Stage → ℕ → ℕ) (G : Stage → ℕ → Prop)
    (maps : ∀ a b : ℝ, 0 < a → a < b → ∃ d e : ℝ, 0 < d ∧ d < e ∧
      ∀ᶠ z in F, ∀ x, S.Inside a b z x → G z x → S.Inside d e z (T z x))
    (inj : ∀ᶠ p in S.bulk, G p.1 p.2 → ∀ y, G p.1 y → T p.1 p.2 = T p.1 y → p.2 = y) :
    ∀ᶠ p in S.bulk, G p.1 p.2 → P (p.1,T p.1 p.2) := by
  change S.Usually (fun z x ↦ P (z,x)) at h
  change S.Usually (fun z x ↦ G z x → ∀ y, G z y → T z x = T z y → x = y) at inj
  change S.Usually (fun z x ↦ G z x → P (z,T z x))
  intro a b ap ab
  obtain ⟨d,e,dp,de,me⟩ := maps a b ap ab
  let A := failures (fun z x ↦ G z x → P (z,T z x)) (S.edge a) (S.edge b)
  let B := failures (fun z x ↦ G z x → ∀ y, G z y → T z x = T z y → x = y)
    (S.edge a) (S.edge b)
  have small : S.Sparse (fun z ↦ A z \ B z) := by
    apply (h d e dp de).inject T
    · filter_upwards [me] with z hz
      intro x hx
      obtain ⟨l,u,n⟩ := mem_failures.mp (mem_sdiff.mp hx).1
      obtain ⟨g,no⟩ := Classical.not_imp.mp n
      exact mem_failures.mpr ⟨(hz x ⟨l,u⟩ g).1,(hz x ⟨l,u⟩ g).2,no⟩
    filter_upwards with z
    intro x hx y hy eq
    obtain ⟨l,u,n⟩ := mem_failures.mp (mem_sdiff.mp hx).1
    have gx := (Classical.not_imp.mp n).1
    have gy := (Classical.not_imp.mp (mem_failures.mp (mem_sdiff.mp hy).1).2.2).1
    by_contra ne
    exact (mem_sdiff.mp hx).2 (mem_failures.mpr ⟨l,u,fun g ↦ ne (g gx y gy eq)⟩)
  apply (small.union (inj a b ap ab)).mono
  filter_upwards with z
  change A z ⊆ A z \ B z ∪ B z
  grind

end Erdos197.Limits.Streams

end

/-! ## Moving -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology

variable {F : Ultrafilter Stage} (S : Streams F)

def hue (c : Bool) (z : Stage) := fun x : ℕ ↦ (S.w z.1).color x = c
def lane (q i : ℕ) (P : Stage → ℕ → Prop) (z : Stage) := inClass q i (P z)

theorem calibrated (h i : ℕ) (c : Bool) :
    S.Calibrated (lane (2^h) i (S.hue c)) (2^h) c := by
  intro r s rp rs
  have hh := S.counts c r s rp rs h i
  simp only [wordCount,mul_div_assoc] at hh
  exact hh

theorem clean_calibrated (h i : ℕ) (c : Bool) :
    S.Calibrated (lane (2^h) i (S.clean h c)) (2^h) c := by
  intro r s rp rs
  simpa only [wordCount,weight,band,lane,edge,mul_div_assoc] using S.good_counts c r s rp rs h i

def profile (c : Bool) (a b : ℝ) :=
  limUnder (F : Filter Stage) (S.weight (band (S.hue c) (S.edge a) (S.edge b)))

variable {a b : ℝ}
theorem fits (c : Bool) (ap : 0 < a) (ab : a < b) :
    S.Fits c a b (S.profile c a b) := by
  obtain ⟨L,h,g⟩ := (S.calibrated 0 0 c).real (S.fixed a) (S.fixed b) ap ab
  have e : lane (2^0) 0 (S.hue c) = S.hue c := by
    ext z x
    simp only [lane,inClass,Nat.ModEq,pow_zero,Nat.mod_one,eq_self,true_and]
  rw [e] at h
  simp only [pow_zero,Nat.cast_one,one_mul] at h
  rwa [profile,h.limUnder_eq]

theorem profile_add (c : Bool) (ap : 0 < a) (ab : a < b) :
    S.profile c a b + S.profile (!c) a b = b-a :=
  (S.fits c ap ab).sum (S.fits (!c) ap ab) ap ab

theorem profile_double (c : Bool) (ap : 0 < a) (ab : a < b) :
    S.profile c a b + S.profile c (2*a) (2*b)/2 = b-a :=
  (S.fits c ap ab).sum ((S.fits c (by linarith : 0 < 2*a)
    (by linarith : 2*a < 2*b)).half ap ab) ap ab

variable {S}
theorem Calibrated.limit {P : Stage → ℕ → Prop} {q : ℕ} {c : Bool}
    {l u : Stage → ℝ} (hc : S.Calibrated P q c) (qp : 0 < q)
    (hl : S.Cut l a) (hu : S.Cut u b) (ap : 0 < a) (ab : a < b) :
    Tendsto (S.weight (band P l u)) (F : Filter Stage) (𝓝 (S.profile c a b / q)) := by
  obtain ⟨L,h,g⟩ := hc.real hl hu ap ab
  have e : L = S.profile c a b :=
    add_right_cancel ((g.sum (S.fits (!c) ap ab) ap ab).trans (S.profile_add c ap ab).symm)
  rw [e] at h
  have qr : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr qp).ne'
  simpa only [mul_div_cancel_left₀ _ qr] using h.div_const (q : ℝ)

end Erdos197.Limits.Streams

end

/-! ## Mirror -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset

variable {F : Ultrafilter Stage} {S : Streams F}

def offset (f : Stage → ℕ) (l : Stage → ℝ) (z : Stage) : ℝ := 2*l z - f z
def point (f : Stage → ℕ) (z : Stage) (x : ℕ) : ℕ := 2*x - f z
def pulled (f : Stage → ℕ) (P : Stage → ℕ → Prop) (z : Stage) (x : ℕ) : Prop :=
  P z (point f z x)

variable {l u : Stage → ℝ} {a b t : ℝ} {f : Stage → ℕ} {i j q : ℕ}

theorem Cut.offset_limit (hl : S.Cut l a) (hf : S.Cut (fun z ↦ f z) t) :
    S.Cut (offset f l) (2*a-t) := by
  have h := (Tendsto.const_mul 2 hl).sub hf
  simpa only [Cut,offset,sub_div,mul_div_assoc] using h

theorem offset_positive (hl : S.Cut l a) (hf : S.Cut (fun z ↦ f z) t)
    (lo : 0 < 2*a-t) : ∀ᶠ z in F, 0 < offset f l z := by
  filter_upwards [(S.fixed 0).lt (hl.offset_limit hf) lo] with z hz
  simpa only [edge,zero_mul] using hz

theorem point_eq {z : Stage} (lo : 0 < offset f l z) {x : ℕ} (hx : l z < x) :
    f z + point f z x = 2*x := by
  unfold offset at lo
  have h : f z ≤ 2*x := by exact_mod_cast (show (f z : ℝ) ≤ 2*(x : ℝ) by linarith)
  exact Nat.add_sub_of_le h

theorem point_maps {z : Stage} (lo : 0 < offset f l z) (e : f z+j ≡ 2*i [MOD 2*q])
    {x : ℕ} (hx : l z < x) (ux : (x : ℝ) < u z) (ix : x ≡ i [MOD q]) :
    offset f l z < point f z x ∧ (point f z x : ℝ) < offset f u z ∧
      point f z x ≡ j [MOD 2*q] := by
  have eq := point_eq lo hx
  have r : (f z : ℝ) + point f z x = 2*(x : ℝ) := by exact_mod_cast eq
  refine ⟨by unfold offset; linarith,by unfold offset; linarith,?_⟩
  apply Nat.ModEq.add_left_cancel' (f z)
  rw [eq]
  exact (ix.mul_left' 2).trans e.symm

theorem mirror_card (P : Stage → ℕ → Prop) {z : Stage} (lo : 0 < offset f l z)
    (e : f z+j ≡ 2*i [MOD 2*q]) :
    (band (lane q i (pulled f P)) l u z).card =
    (band (lane (2*q) j P) (offset f l) (offset f u) z).card := by
  apply le_antisymm
  · apply card_le_card_of_injOn (point f z)
    · intro x hx
      obtain ⟨v,w,ix,hx⟩ := mem_portion.mp hx
      obtain ⟨l',u',m⟩ := point_maps lo e v w ix
      exact mem_portion.mpr ⟨l',u',m,hx⟩
    intro x hx y hy eq
    have ex := point_eq lo (mem_portion.mp hx).1
    have ey := point_eq lo (mem_portion.mp hy).1
    omega
  have back (y : ℕ) (hy : y ≡ j [MOD 2*q]) :
      f z + y = 2*((f z+y)/2) ∧ (f z+y)/2 ≡ i [MOD q] := by
    have m := (hy.add_left (f z)).trans e
    have d : (f z+y)%2 = (2*i)%2 := m.of_dvd (dvd_mul_right _ _)
    have eq : f z+y = 2*((f z+y)/2) := by omega
    refine ⟨eq,Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) ?_⟩
    rwa [← eq]
  apply card_le_card_of_injOn (fun y ↦ (f z+y)/2)
  · intro y hy
    obtain ⟨v,w,m,hp⟩ := mem_portion.mp hy
    obtain ⟨eq,ix⟩ := back y m
    have r : (f z : ℝ) + y = 2*(((f z+y)/2 : ℕ) : ℝ) := by exact_mod_cast eq
    unfold offset at v w
    refine mem_portion.mpr ⟨by linarith,by linarith,ix,?_⟩
    unfold pulled point
    rwa [show 2*((f z + y)/2)-f z = y by omega]
  intro x hx y hy eq
  have ex := (back x (mem_portion.mp hx).2.2.1).1
  have ey := (back y (mem_portion.mp hy).2.2.1).1
  dsimp at eq
  omega

end Erdos197.Limits.Streams

end

/-! ## Sparse Compare -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset

variable {F : Ultrafilter Stage} {S : Streams F} {E D : Stage → Finset ℕ} {A B : ℝ}

theorem Sparse.le (h : S.Sparse (fun z ↦ E z \ D z))
    (he : Tendsto (S.weight E) (F : Filter Stage) (𝓝 A))
    (hd : Tendsto (S.weight D) (F : Filter Stage) (𝓝 B)) : A ≤ B := by
  have t := hd.add h
  rw [add_zero] at t
  apply le_of_tendsto_of_tendsto he t
  filter_upwards [S.positive] with z p
  have b := (card_le_card (show E z ⊆ D z ∪ (E z \ D z) by grind)).trans
    (card_union_le _ _)
  unfold weight
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast b) p.le

theorem Sparse.reverse (h : S.Sparse (fun z ↦ E z \ D z))
    (he : Tendsto (S.weight E) (F : Filter Stage) (𝓝 A))
    (hd : Tendsto (S.weight D) (F : Filter Stage) (𝓝 A)) :
    S.Sparse (fun z ↦ D z \ E z) := by
  have t := (hd.sub he).add h
  rw [sub_self,zero_add] at t
  apply t.congr'
  filter_upwards with z
  have eq : (D z \ E z).card + (E z).card = (E z \ D z).card + (D z).card := by
    rw [card_sdiff_add_card,card_sdiff_add_card,union_comm]
  have b : ((D z \ E z).card : ℝ) + (E z).card =
      ((E z \ D z).card : ℝ) + (D z).card := by exact_mod_cast eq
  unfold weight
  rw [← sub_div,← add_div]
  exact congrArg (fun v ↦ v / S.M z) (by linarith)

variable (S)
theorem sparse_dirty {l u : Stage → ℝ} {a b : ℝ}
    (hl : S.Cut l a) (hu : S.Cut u b) (ap : 0 < a) (ab : a < b) (h i : ℕ) (c : Bool) :
    S.Sparse (fun z ↦ band (lane (2^h) i (S.hue c)) l u z \
      band (lane (2^h) i (S.clean h c)) l u z) := by
  apply sparse_sdiff ((S.calibrated h i c).limit (by positivity) hl hu ap ab)
    ((S.clean_calibrated h i c).limit (by positivity) hl hu ap ab)
  filter_upwards with z
  intro x hx
  obtain ⟨lo,up,hx,hc⟩ := mem_portion.mp hx
  exact mem_portion.mpr ⟨lo,up,hx,S.colored h c z x hc⟩

end Erdos197.Limits.Streams

end

/-! ## Mirror Count -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset

variable {F : Ultrafilter Stage} {S : Streams F}
    {a b t : ℝ} {f : Stage → ℕ} {i j h : ℕ} {c : Bool}

def source (S : Streams F) (a b : ℝ) (h i : ℕ) (c : Bool) :=
  band (lane (2^h) i (S.hue (!c))) (S.edge a) (S.edge b)

def target (S : Streams F) (a b : ℝ) (h i : ℕ) (c : Bool) (f : Stage → ℕ) :=
  band (lane (2^h) i (pulled f (S.hue c))) (S.edge a) (S.edge b)

def Compatible (S : Streams F) (a b : ℝ) (h i : ℕ) (c : Bool) (f : Stage → ℕ) :=
  ∀ᶠ z in F, ∀ x : ℕ, S.edge a z < x → (x : ℝ) < S.edge b z →
    x ≡ i [MOD 2^h] → S.clean h c z x → S.clean h c z (point f z x) → False

theorem source_count (S : Streams F) (ap : 0 < a) (ab : a < b) (h i : ℕ) (c : Bool) :
    Tendsto (S.weight (S.source a b h i c)) (F : Filter Stage)
      (𝓝 (S.profile (!c) a b / ((2^h : ℕ) : ℝ))) :=
  (S.calibrated h i (!c)).limit (by positivity) (S.fixed a) (S.fixed b) ap ab

theorem target_count (hf : S.Cut (fun z ↦ f z) t) (lo : 0 < 2*a-t) (ab : a < b)
    (m : ∀ᶠ z in F, f z+j ≡ 2*i [MOD 2*2^h]) (c : Bool) :
    Tendsto (S.weight (S.target a b h i c f)) (F : Filter Stage)
      (𝓝 (S.profile c (2*a-t) (2*b-t) / ((2*2^h : ℕ) : ℝ))) := by
  have v := (S.calibrated (h+1) j c).limit (by positivity)
    ((S.fixed a).offset_limit hf) ((S.fixed b).offset_limit hf) lo (by linarith)
  rw [pow_succ'] at v
  apply v.congr'
  filter_upwards [offset_positive (S.fixed a) hf lo,m] with z p e
  unfold weight target
  rw [mirror_card (S.hue c) p e]

theorem Compatible.loss (k : S.Compatible a b h i c f)
    (hf : S.Cut (fun z ↦ f z) t) (ap : 0 < a) (lo : 0 < 2*a-t) (ab : a < b)
    (m : ∀ᶠ z in F, f z+j ≡ 2*i [MOD 2*2^h]) :
    S.Sparse (fun z ↦ S.target a b h i c f z \ S.source a b h i c z) := by
  let T := S.target a b h i c f
  let G := band (lane (2^h) i (S.clean h c)) (S.edge a) (S.edge b)
  have pos := offset_positive (S.fixed a) hf lo
  have bad := S.sparse_dirty ((S.fixed a).offset_limit hf) ((S.fixed b).offset_limit hf)
    lo (by linarith) h j c
  have small : S.Sparse (fun z ↦ T z ∩ G z) := by
    apply bad.inject (point f)
    · filter_upwards [pos,m,k] with z p e no
      intro x hx
      obtain ⟨hx,hg⟩ := mem_inter.mp hx
      obtain ⟨v,w,r,col⟩ := mem_portion.mp hx
      obtain ⟨v',w',r'⟩ := point_maps p e v w r
      refine mem_sdiff.mpr ⟨mem_portion.mpr ⟨v',w',r'.of_dvd (dvd_mul_left _ _),col⟩,?_⟩
      intro he
      exact no x v w r (mem_portion.mp hg).2.2.2 (mem_portion.mp he).2.2.2
    filter_upwards [pos] with z p
    intro x hx y hy eq
    have ex := point_eq p (mem_portion.mp (mem_inter.mp hx).1).1
    have ey := point_eq p (mem_portion.mp (mem_inter.mp hy).1).1
    omega
  apply (small.union (S.sparse_dirty (S.fixed a) (S.fixed b) ap ab h i c)).mono
  filter_upwards with z
  intro x hx
  obtain ⟨hx,nh⟩ := mem_sdiff.mp hx
  obtain ⟨v,w,r,_⟩ := mem_portion.mp hx
  by_cases good : x ∈ G z
  · exact mem_union_left _ (mem_inter.mpr ⟨hx,good⟩)
  have n : (S.w z.1).color x ≠ (!c) := fun e ↦ nh (mem_portion.mpr ⟨v,w,r,e⟩)
  have e : (S.w z.1).color x = c := by cases c <;> simpa using n
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_portion.mpr ⟨v,w,r,e⟩,good⟩)

end Erdos197.Limits.Streams

end

/-! ## Balance Shift -/

noncomputable section
namespace Erdos197.Limits.Streams

variable {F : Ultrafilter Stage} (S : Streams F)

/-- A one-sided reflected exclusion is automatically sharp. Apply it on
two consecutive translated intervals at twice the scale. -/
theorem balance_shift (c : Bool) {t : ℝ} (nt : 0 ≤ t)
    (ineq : ∀ u v : ℝ, 0 < 2*u-t → u < v →
      S.profile c (2*u-t) (2*v-t) ≤ 2*S.profile (!c) u v)
    {a b : ℝ} (pa : 0 < 2*a-t) (ab : a < b) :
    S.profile c (2*a-t) (2*b-t) = 2*S.profile (!c) a b := by
  have mono (x y : ℝ) (p : 0 < 2*x-t) (l : x < y) :
      S.profile c x y ≤ S.profile c (x-t/2) (y-t/2) := by
    have e := S.profile_double c (by linarith : 0 < x-t/2) (by linarith : x-t/2 < y-t/2)
    rw [show 2*(x-t/2) = 2*x-t by ring,show 2*(y-t/2) = 2*y-t by ring] at e
    linarith [ineq x y p l,S.profile_add c (by linarith : 0 < x) l]
  have v := mono (2*a-t/2) (2*b-t/2) (by linarith) (by linarith)
  rw [show 2*a-t/2-t/2 = 2*a-t by ring,show 2*b-t/2-t/2 = 2*b-t by ring] at v
  have u := mono (2*a) (2*b) (by linarith) (by linarith)
  have ap : 0 < a := by linarith
  linarith [ineq a b pa ab,S.profile_double c ap ab,S.profile_add c ap ab]

end Erdos197.Limits.Streams

end

/-! ## Sharp Reflection -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset

variable {F : Ultrafilter Stage} {S : Streams F}
    {a b t : ℝ} {f : Stage → ℕ} {i j h : ℕ} {c : Bool}

def Opposes (S : Streams F) (f : Stage → ℕ) (h i : ℕ) (z : Stage) (x : ℕ) :=
  x ≡ i [MOD 2^h] → (S.w z.1).color (point f z x) ≠ (S.w z.1).color x

theorem reflection_sharp (hf : S.Cut (fun z ↦ f z) t) (nt : 0 ≤ t)
    (m : ∀ᶠ z in F, f z+j ≡ 2*i [MOD 2*2^h])
    (k : ∀ u v : ℝ, 0 < 2*u-t → u < v → S.Compatible u v h i c f)
    (lo : 0 < 2*a-t) (ab : a < b) :
    S.profile c (2*a-t) (2*b-t) = 2*S.profile (!c) a b := by
  refine S.balance_shift c nt ?_ lo ab
  intro x y px xy
  have xp : 0 < x := by linarith
  have le := ((k x y px xy).loss hf xp px xy m).le (target_count hf px xy m c)
    (S.source_count xp xy h i c)
  rw [Nat.cast_mul,Nat.cast_ofNat] at le
  have p : 0 < ((2^h : ℕ) : ℝ) := by positivity
  field_simp at le
  linarith

theorem reflection_sparse (hf : S.Cut (fun z ↦ f z) t) (nt : 0 ≤ t)
    (m : ∀ᶠ z in F, f z+j ≡ 2*i [MOD 2*2^h])
    (k : ∀ u v : ℝ, 0 < 2*u-t → u < v → S.Compatible u v h i c f)
    (lo : 0 < 2*a-t) (ab : a < b) :
    S.Sparse (failures (S.Opposes f h i) (S.edge a) (S.edge b)) := by
  have ap : 0 < a := by linarith
  have l := (k a b lo ab).loss hf ap lo ab m
  have e := reflection_sharp hf nt m k lo ab
  have ct := target_count hf lo ab m c
  rw [e,Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at ct
  have r := l.reverse ct (S.source_count ap ab h i c)
  apply (l.union r).mono
  filter_upwards with z
  intro x hx
  obtain ⟨v,w,n⟩ := mem_failures.mp hx
  unfold Opposes at n
  push Not at n
  obtain ⟨res,col⟩ := n
  by_cases hc : (S.w z.1).color x = c
  · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_portion.mpr ⟨v,w,res,col.trans hc⟩,?_⟩)
    intro he
    have eq : (S.w z.1).color x = (!c) := (mem_portion.mp he).2.2.2
    rw [hc] at eq
    cases c <;> contradiction
  have hn : (S.w z.1).color x = (!c) := by cases c <;> simpa using hc
  refine mem_union_right _ (mem_sdiff.mpr ⟨mem_portion.mpr ⟨v,w,res,hn⟩,?_⟩)
  intro he
  exact hc (col.symm.trans (mem_portion.mp he).2.2.2)

end Erdos197.Limits.Streams

end

/-! ## Early Pair -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology

variable {F : Ultrafilter Stage} {S : Streams F}
    {f : Stage → ℕ} {i j h : ℕ} {c : Bool}

def Early (F : Ultrafilter Stage) (f : Stage → ℕ) :=
  ∃ R : ℕ → ℕ, ∀ᶠ z in F, f z ≤ R z.1

theorem Early.cut (hf : Early F f) (S : Streams F) : S.Cut (fun z ↦ f z) 0 := by
  obtain ⟨R,hR⟩ := hf
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [S.positive] with z p
    exact ha.trans_le (div_nonneg (Nat.cast_nonneg _) p.le)
  intro b hb
  filter_upwards [S.early_small (fun k ↦ R k) hb,hR,S.positive] with z hz le p
  exact (div_lt_iff₀ p).mpr ((Nat.cast_le.mpr le).trans_lt hz)

theorem early_pair (hf : Early F f) (color : ∀ᶠ z in F, S.hue c z (f z))
    (m : ∀ᶠ z in F, f z+j ≡ 2*i [MOD 2*2^h])
    (up : (S.code h c).idx i < (S.code h c).idx j) : S.Usually (S.Opposes f h i) := by
  intro a b ap ab
  refine reflection_sparse (c := c) (hf.cut S) le_rfl m ?_ (by linarith) ab
  intro u v lo _
  have hcut := hf.cut S
  obtain ⟨R,hR⟩ := hf
  have pu : 0 < u := by linarith
  have pos := offset_positive (S.fixed u) hcut lo
  filter_upwards [S.order h c,S.early_before R pu,hR,color,pos,m] with z ord first small cf p modf
  intro x hx hv xi cl cr
  have yj := (point_maps p modf hx hv xi).2.2.of_dvd (dvd_mul_left (2^h) 2)
  have lt : (S.code h c).idx x < (S.code h c).idx (point f z x) := by
    rw [(S.code h c).congr xi,(S.code h c).congr yj]
    exact up
  have cx := S.colored h c z x cl
  have cy := S.colored h c z _ cr
  exact (S.w z.1).avoid (Eq.trans cf cx.symm) (cy.trans cx.symm) (point_eq p hx)
    (first (f z) small x hx (cx.trans (Eq.symm cf))) (ord x _ cl cr lt)

end Erdos197.Limits.Streams

end

/-! ## Slide -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset

variable {F : Ultrafilter Stage} {S : Streams F}

def Small (F : Ultrafilter Stage) (d : Stage → ℤ) := Early F (fun z ↦ (d z).natAbs)
def slide (d : Stage → ℤ) (z : Stage) (x : ℕ) := ((x : ℤ) + d z).toNat

variable {d e : Stage → ℤ}

theorem Small.exact_cast (hd : Small F d) (S : Streams F) :
    ∀ᶠ p in S.bulk, (slide d p.1 p.2 : ℤ) = (p.2 : ℤ) + d p.1 := by
  obtain ⟨R,hR⟩ := hd
  filter_upwards [S.base hR,S.above R] with p le lt
  unfold slide
  omega

theorem Small.add (hd : Small F d) (he : Small F e) : Small F (fun z ↦ d z + e z) := by
  obtain ⟨R,hR⟩ := hd
  obtain ⟨T,hT⟩ := he
  refine ⟨fun j ↦ R j + T j,?_⟩
  filter_upwards [hR,hT] with z u v
  omega

theorem Small.shift (hd : Small F d) {P : Sample → Prop} (h : ∀ᶠ p in S.bulk, P p) :
    ∀ᶠ p in S.bulk, P (p.1,slide d p.1 p.2) := by
  have he := hd.exact_cast S
  obtain ⟨R,hR⟩ := hd
  suffices hb : ∀ᶠ p in S.bulk, True → P (p.1,slide d p.1 p.2) from
    hb.mono fun _ t ↦ t trivial
  apply S.transfer h (slide d) (fun _ _ ↦ True)
  · intro a b ap ab
    refine ⟨a/2,b+a,by linarith,by linarith,?_⟩
    filter_upwards [hR,S.positive,S.early_small (fun j ↦ R j) (show 0 < a/2 by linarith)]
      with z le pos eps
    intro x hx _
    obtain ⟨l,u⟩ := hx
    unfold edge at l u
    have aM := mul_pos ap pos
    have gt : R z.1 < x := by exact_mod_cast (show (R z.1 : ℝ) < x by linarith)
    have eq : (slide d z x : ℤ) = (x : ℤ)+d z := by unfold slide; omega
    have el : (x : ℝ) ≤ slide d z x + (R z.1 : ℝ) :=
      by exact_mod_cast (show x ≤ slide d z x + R z.1 by omega)
    have er : (slide d z x : ℝ) ≤ x + (R z.1 : ℝ) :=
      by exact_mod_cast (show slide d z x ≤ x + R z.1 by omega)
    unfold Inside edge
    constructor <;> linarith
  filter_upwards [he,S.base hR,S.above R] with p e' hR' p'
  intro _ y _ eq
  unfold slide at eq e'
  omega

end Erdos197.Limits.Streams

end

/-! ## Bulk Add -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} {S : Streams F} {f : Stage → ℕ} {t : ℝ}

theorem Cut.nonneg (hf : S.Cut (fun z ↦ f z) t) : 0 ≤ t := by
  apply ge_of_tendsto hf
  filter_upwards [S.positive] with z p
  exact div_nonneg (Nat.cast_nonneg _) p.le

theorem Cut.bulk_add (hf : S.Cut (fun z ↦ f z) t) {P : Sample → Prop}
    (h : ∀ᶠ p in S.bulk, P p) : ∀ᶠ p in S.bulk, P (p.1,p.2 + f p.1) := by
  suffices hb : ∀ᶠ p in S.bulk, True → P (p.1,p.2 + f p.1) from hb.mono fun _ v ↦ v trivial
  apply S.transfer h (fun z x ↦ x + f z) (fun _ _ ↦ True)
  · intro a b ap ab
    refine ⟨a,b+(t+1),ap,by linarith [hf.nonneg],?_⟩
    filter_upwards [hf.lt (S.fixed (t+1)) (by linarith)] with z fz
    intro x hx _
    obtain ⟨l,u⟩ := hx
    unfold edge at fz l u
    unfold Inside edge
    push_cast
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (f z)],by linarith⟩
  filter_upwards with p
  intro _ y _ e
  omega

def Per (S : Streams F) (f : Stage → ℕ) :=
  ∀ᶠ p in S.bulk, (S.w p.1.1).color (p.2 + f p.1) = (S.w p.1.1).color p.2

def PerClass (S : Streams F) (f : Stage → ℕ) (q j : ℕ) :=
  ∀ᶠ p in S.bulk, p.2 ≡ j [MOD q] →
    (S.w p.1.1).color (p.2 + f p.1) = (S.w p.1.1).color p.2

theorem Per.add {g : Stage → ℕ} (pf : S.Per f) (pg : S.Per g)
    (hf : S.Cut (fun z ↦ f z) t) : S.Per (fun z ↦ f z + g z) := by
  have lt := hf.bulk_add (P := fun p ↦ (S.w p.1.1).color (p.2 + g p.1) =
    (S.w p.1.1).color p.2) pg
  filter_upwards [pf,lt] with p a b
  rw [← Nat.add_assoc]
  exact b.trans a

end Erdos197.Limits.Streams

end

/-! ## Near Scale -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology

variable {F : Ultrafilter Stage} {S : Streams F} {f g : Stage → ℕ} {t : ℝ}

theorem Cut.twice (h : S.Cut (fun z ↦ f z) t) :
    S.Cut (fun z ↦ ((2*f z : ℕ) : ℝ)) (2*t) := by
  simpa only [Cut,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using Tendsto.const_mul 2 h

theorem Cut.small_change (h : S.Cut (fun z ↦ f z) t)
    (b : Small F (fun z ↦ (g z : ℤ)-f z)) :
    S.Cut (fun z ↦ g z) t := by
  let k (z) := ((g z : ℤ) - f z).natAbs
  have e : S.Cut (fun z ↦ k z) 0 := Early.cut b S
  have lower := Tendsto.sub h e
  have upper := Tendsto.add h e
  rw [sub_zero] at lower
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [S.positive] with z p
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ p.le
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show f z ≤ g z + k z by unfold k; omega)
  filter_upwards [S.positive] with z p
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (show g z ≤ f z + k z by unfold k; omega)) p.le

theorem Cut.above (h : S.Cut (fun z ↦ f z) t) (tp : 0 < t) (R : ℕ → ℕ) :
    ∀ᶠ z in F, R z.1 < f z := by
  have early : Early F (fun z ↦ R z.1) := ⟨R,Eventually.of_forall fun _ ↦ le_rfl⟩
  filter_upwards [(early.cut S).lt h tp] with z hz
  exact_mod_cast hz

theorem split_finite {α : Type} [Finite α] {P : Stage → α → Prop}
    (h : ∀ᶠ z in F, ∃ i, P z i) : ∃ i, ∀ᶠ z in F, P z i := by
  by_contra! no
  obtain ⟨z,⟨i,p⟩,none⟩ := (h.and (eventually_all.mpr no)).exists
  exact none i p

end Erdos197.Limits.Streams

end

/-! ## Off Bin -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} (S : Streams F)

/-- A whole bin on the wrong side of the specified point in the actual order. -/
def OffBin (h i : ℕ) (c : Bool) (z : Stage) (w : ℕ) : Prop :=
  S.hue c z w ∧ ∀ x, x ≡ i [MOD 2^h] → S.clean h c z x →
    ((S.code h c).idx w < (S.code h c).idx x ∧ (S.w z.1).pos x < (S.w z.1).pos w) ∨
    ((S.code h c).idx x < (S.code h c).idx w ∧ (S.w z.1).pos w < (S.w z.1).pos x)

variable {S} {f : Stage → ℕ} {h i : ℕ} {c : Bool} {t : ℝ}

theorem off_bin_reflect (hf : S.Cut (fun z ↦ f z) t)
    (bad : ∀ᶠ z in F, S.OffBin h i c z (f z)) (a b : ℝ) (pa : 0 < 2*a-t) (_ab : a < b) :
    S.Compatible a b h i c f := by
  filter_upwards [bad,offset_positive (S.fixed a) hf pa,S.order h c] with z hz pos ord
  intro x v _ xi cl cr
  let y := point f z x
  have eq : f z + y = 2*x := point_eq pos v
  have cx := S.colored h c z x cl
  have left := Eq.trans hz.1 cx.symm
  have right := (S.colored h c z y cr).trans cx.symm
  rcases hz.2 x xi cl with ⟨lo,r⟩ | ⟨hi,r⟩
  · have e := (S.code h c).flip _ _ _ eq |>.mp lo
    exact (S.w z.1).avoid right left (show y + f z = 2*x by omega) (ord y x cr cl e) r
  · have e := ((S.code h c).turn eq).mp hi
    exact (S.w z.1).avoid left right eq r (ord x y cl cr e)

end Erdos197.Limits.Streams

end

/-! ## Hop -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} (S : Streams F)
def Route (q j k : ℕ) (d : Stage → ℤ) :=
  ∀ᶠ p in S.bulk, p.2 ≡ j [MOD q] →
    slide d p.1 p.2 ≡ k [MOD q] ∧
    (S.w p.1.1).color (slide d p.1 p.2) = (S.w p.1.1).color p.2

variable {S} {q h i j k r : ℕ} {d e : Stage → ℤ} {f g : Stage → ℕ}

theorem Route.add (p : S.Route q j k d) (v : S.Route q k r e)
    (hd : Small F d) : S.Route q j r (fun z ↦ d z + e z) := by
  have later := hd.shift (S := S) (P := fun a ↦ a.2 ≡ k [MOD q] →
    slide e a.1 a.2 ≡ r [MOD q] ∧
    (S.w a.1.1).color (slide e a.1 a.2) = (S.w a.1.1).color a.2) v
  filter_upwards [p,later,hd.exact_cast S] with a first next eq
  intro aj
  obtain ⟨u,h1⟩ := first aj
  obtain ⟨l,h2⟩ := next u
  have e' : slide (fun z ↦ d z + e z) a.1 a.2 = slide e a.1 (slide d a.1 a.2) := by
    unfold slide at eq ⊢
    rw [eq,add_assoc]
  rw [e']
  exact ⟨l,h2.trans h1⟩

def mid (f : Stage → ℕ) (z : Stage) (x : ℕ) := (f z+x)/2

theorem mid_info {z : Stage} (m : f z+j ≡ 2*i [MOD 2*q]) {x : ℕ}
    (xj : x ≡ j [MOD 2*q]) : f z+x = 2*mid f z x ∧ mid f z x ≡ i [MOD q] := by
  have c := (xj.add_left (f z)).trans m
  have d : (f z+x)%2 = (2*i)%2 := c.of_dvd (dvd_mul_right _ _)
  have eq : f z+x = 2*mid f z x := by unfold mid; omega
  refine ⟨eq,Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) ?_⟩
  rwa [← eq]

theorem mid_bulk {P : Sample → Prop} (p : ∀ᶠ a in S.bulk, P a)
    (hf : Early F f) (m : ∀ᶠ z in F, f z+j ≡ 2*i [MOD 2*q]) :
    ∀ᶠ a in S.bulk, a.2 ≡ j [MOD 2*q] → P (a.1,mid f a.1 a.2) := by
  apply S.transfer p (mid f) (fun _ x ↦ x ≡ j [MOD 2*q])
  · intro a b ap ab
    refine ⟨a/2,b+1,by linarith,by linarith,?_⟩
    filter_upwards [m,(hf.cut S).lt (S.fixed 1) zero_lt_one,S.positive] with z md bound pos
    intro x hx xj
    have eq : (f z : ℝ)+x = 2*(mid f z x : ℝ) := by exact_mod_cast (mid_info md xj).1
    have nn : 0 ≤ (f z : ℝ) := Nat.cast_nonneg _
    obtain ⟨l,u⟩ := hx
    unfold edge at bound l u
    have bm := mul_pos (ap.trans ab) pos
    unfold Inside edge
    constructor <;> linarith
  filter_upwards [S.base m] with p md
  intro pj y yj eq
  have := (mid_info md pj).1
  have := (mid_info md yj).1
  omega

theorem early_hop {c : Bool} (hf : Early F f) (hg : Early F g)
    (fc : ∀ᶠ z in F, S.hue c z (f z)) (gc : ∀ᶠ z in F, S.hue c z (g z))
    (fm : ∀ᶠ z in F, f z+j ≡ 2*i [MOD 2*2^h])
    (gm : ∀ᶠ z in F, g z+k ≡ 2*i [MOD 2*2^h])
    (up : (S.code h c).idx i < (S.code h c).idx j)
    (up' : (S.code h c).idx i < (S.code h c).idx k) :
    S.Route (2*2^h) j k (fun z ↦ (f z : ℤ)-g z) := by
  have h1 := (S.bulk_iff).mpr (early_pair hf fc fm up)
  have h2 := (S.bulk_iff).mpr (early_pair hg gc gm up')
  have t := mid_bulk (S := S) (P := fun a ↦ S.Opposes f h i a.1 a.2 ∧
    S.Opposes g h i a.1 a.2) (h1.and h2) hf fm
  obtain ⟨R,hR⟩ := hg
  filter_upwards [t,S.base fm,S.base gm,S.above R,S.base hR] with a ha md mg gt le
  intro xj
  obtain ⟨eq,mi⟩ := mid_info md xj
  obtain ⟨ne,ne'⟩ := ha xj
  have l := ne mi
  have u := ne' mi
  let y := slide (fun z ↦ (f z : ℤ)-g z) a.1 a.2
  have gy : g a.1 + y = 2*mid f a.1 a.2 := by dsimp only [y,slide]; omega
  have left : point f a.1 (mid f a.1 a.2) = a.2 := by unfold point; omega
  have right : point g a.1 (mid f a.1 a.2) = y := by unfold point; omega
  rw [left] at l
  rw [right] at u
  refine ⟨?_,?_⟩
  · change y ≡ k [MOD 2*2^h]
    apply Nat.ModEq.add_left_cancel' (g a.1)
    rw [gy]
    exact (mi.mul_left' 2).trans mg.symm
  change (S.w a.1.1).color y = (S.w a.1.1).color a.2
  have diff {x y z : Bool} (h : x ≠ z) (g : y ≠ z) : x = y := by decide +revert
  exact diff u l

end Erdos197.Limits.Streams

end

/-! ## Class Period -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Finset

variable {F : Ultrafilter Stage} {S : Streams F} {f : Stage → ℕ} {t : ℝ}

theorem mid_range (hf : S.Cut (fun z ↦ f z) t) {a b : ℝ} (ap : 0 < a) (ab : a < b) :
    ∀ᶠ z in F, ∀ x : ℕ, S.Inside a b z x → f z+x = 2*mid f z x →
      S.Inside (t/2+a/4) (t/2+b) z (mid f z x) := by
  filter_upwards [((S.fixed (t-a/2)).lt hf (by linarith)),
    hf.lt (S.fixed (t+b)) (by linarith)] with z lower upper
  intro x hx eq
  obtain ⟨l,u⟩ := hx
  have r : (f z : ℝ)+x = 2*(mid f z x : ℝ) := by exact_mod_cast eq
  unfold edge at l u lower upper
  unfold Inside edge
  constructor <;> linarith

theorem per_class {h i j : ℕ} {c : Bool} (hf : S.Cut (fun z ↦ f z) t)
    (bad : ∀ᶠ z in F, S.OffBin h i c z (f z))
    (m : ∀ᶠ z in F, f z+j ≡ 2*i [MOD 2*2^h])
    (dbl : ∀ᶠ p in S.bulk, (S.w p.1.1).color (2*p.2) ≠ (S.w p.1.1).color p.2) :
    S.PerClass f (2*2^h) j := by
  let D (z : Stage) (x : ℕ) := (S.w z.1).color (2*x) ≠ (S.w z.1).color x
  have dd : S.Usually D := dbl
  change S.Usually (fun z x ↦ x ≡ j [MOD 2*2^h] →
    (S.w z.1).color (x+f z) = (S.w z.1).color x)
  intro a b ap ab
  let l := t/2+a/4
  let u := t/2+b
  have lp : 0 < l := by unfold l; linarith [hf.nonneg]
  have lu : l < u := by unfold l u; linarith
  have lo : 0 < 2*l-t := by unfold l; linarith
  have r := reflection_sparse hf hf.nonneg m (off_bin_reflect hf bad) lo lu
  apply (r.union (dd l u lp lu)).inject (mid f)
  · filter_upwards [m,mid_range hf ap ab] with z md rg
    intro x hx
    obtain ⟨v,w,n⟩ := mem_failures.mp hx
    obtain ⟨xj,ne⟩ := Classical.not_imp.mp n
    obtain ⟨eq,mi⟩ := mid_info md xj
    obtain ⟨low,hi⟩ := rg x ⟨v,w⟩ eq
    by_cases yes : D z (mid f z x)
    · refine mem_union_left _ (mem_failures.mpr ⟨low,hi,?_⟩)
      intro opp
      have en := opp mi
      rw [show point f z (mid f z x) = x by unfold point; omega] at en
      unfold D at yes
      rw [← eq,Nat.add_comm (f z)] at yes
      have diff {x y z : Bool} (h : x ≠ z) (g : y ≠ z) : x = y := by decide +revert
      exact ne (diff yes en)
    exact mem_union_right _ (mem_failures.mpr ⟨low,hi,yes⟩)
  filter_upwards [m] with z md
  intro x hx y hy eq
  have := (mid_info md (Classical.not_imp.mp (mem_failures.mp hx).2.2).1).1
  have := (mid_info md (Classical.not_imp.mp (mem_failures.mp hy).2.2).1).1
  omega

end Erdos197.Limits.Streams

end

/-! ## Fixed Class -/

section
namespace Erdos197.Code

theorem equal_class {q : ℕ} (C : Code q) {x i : ℕ} (e : C.idx x = C.idx i) :
    x ≡ i [MOD q] := by
  have h : 0 < q := Nat.zero_lt_of_lt (C.bound x)
  exact C.inj_residues (Nat.mod_lt _ h) (Nat.mod_lt _ h)
    (by rwa [C.mod_idx,C.mod_idx])

end Erdos197.Code

namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} {S : Streams F}

theorem fixed_mod (F : Ultrafilter Stage) (d : Stage → ℤ) {q : ℕ} (qp : 0 < q) :
    ∃ t : ℕ, ∀ᶠ z in F, d z ≡ t [ZMOD (q : ℤ)] := by
  have p : 0 < (q : ℤ) := by exact_mod_cast qp
  have small (z) : (d z % (q : ℤ)).toNat < q := by
    have := Int.emod_lt_of_pos (d z) p
    omega
  by_contra! bad
  have n (t : Fin q) : ∀ᶠ z in F, ¬ d z ≡ t.val [ZMOD (q : ℤ)] :=
    bad t.val
  obtain ⟨z,hz⟩ := (eventually_all.mpr n).exists
  apply hz ⟨_,small z⟩
  dsimp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne')]
  exact (Int.mod_modEq _ _).symm

theorem classwise {q : ℕ} (qp : 0 < q) (P : Stage → ℕ → Prop)
    (h : ∀ i : ℕ, ∀ᶠ p in S.bulk, p.2 ≡ i [MOD q] → P p.1 p.2) :
    ∀ᶠ p in S.bulk, P p.1 p.2 := by
  have e (i : Fin q) := h i.val
  filter_upwards [eventually_all.mpr e] with p hp
  exact hp ⟨p.2 % q,Nat.mod_lt _ qp⟩ (Nat.mod_mod _ _).symm

theorem back_class {q : ℕ} (qp : 0 < q) (i t : ℕ) :
    ∃ k : ℕ, ∀ x : ℕ, x + t ≡ i [MOD q] → x ≡ k [MOD q] := by
  refine ⟨i+(q-1)*t,?_⟩
  intro x hx
  have e : (q-1)*t+t = q*t := by
    conv_rhs => rw [← Nat.sub_add_cancel qp,Nat.succ_mul]
  have u : i+(q-1)*t+t ≡ i [MOD q] := by
    rw [Nat.add_assoc,e]
    exact Nat.add_mul_mod_self_left _ _ _
  exact Nat.ModEq.add_right_cancel' t (hx.trans u.symm)

end Erdos197.Limits.Streams

end

/-! ## Walk -/

section
namespace Erdos197.Avoiding
variable (w : Avoiding) (c : Bool)

/-- Exactly n signed differences of points of the specified colour. -/
def Walk : ℕ → ℤ → Prop
  | 0, z => z = 0
  | n+1, z => ∃ x y : ℕ, w.color x = c ∧ w.color y = c ∧
      Walk n (z-x+y)

theorem walk_add {n : ℕ} {z : ℤ} (h : w.Walk c n z) {x y : ℕ}
    (hx : w.color x = c) (hy : w.color y = c) :
    w.Walk c (n+1) (z+x-y) := by
  rw [Walk]
  exact ⟨x,y,hx,hy,by rwa [show z+x-y-x+y = z by omega]⟩

theorem walk_append {n m : ℕ} {u v : ℤ} (hu : w.Walk c n u) (hv : w.Walk c m v) :
    w.Walk c (n+m) (u+v) := by
  induction m generalizing v with
  | zero =>
    rw [Walk] at hv
    simpa [hv] using hu
  | succ m ih =>
    rw [Walk] at hv
    obtain ⟨x,y,hx,hy,h⟩ := hv
    rw [Nat.add_succ,Walk]
    exact ⟨x,y,hx,hy,by rw [show u+v-x+y = u+(v-x+y) by omega]; exact ih h⟩

theorem walk_single {x y : ℕ} (hx : w.color x = c) (hy : w.color y = c) :
    w.Walk c 1 ((x : ℤ)-y) := by
  simpa using w.walk_add c (show w.Walk c 0 0 by rfl) hx hy

theorem walk_mul {n : ℕ} {z : ℤ} (h : w.Walk c n z) (k : ℕ) :
    w.Walk c (n*k) (z*k) := by
  induction k with
  | zero => simp [Walk]
  | succ k ih =>
    rw [Nat.mul_succ,Int.natCast_succ,mul_add,mul_one]
    exact w.walk_append c ih h

theorem walk_neg {n : ℕ} {z : ℤ} (h : w.Walk c n z) : w.Walk c n (-z) := by
  induction n generalizing z with
  | zero =>
    rw [Walk] at h
    simp [Walk,h]
  | succ n ih =>
    rw [Walk] at h ⊢
    obtain ⟨x,y,hx,hy,g⟩ := h
    exact ⟨y,x,hy,hx,by rw [show -z-y+x = -(z-x+y) by omega]; exact ih g⟩

theorem walk_one : ∃ n, w.Walk c n 1 := by
  obtain ⟨x,_,hx⟩ := w.recurrent c 0 1 (by decide) 0
  simp only [zero_add,one_mul] at hx
  obtain ⟨d,dp,hd⟩ := w.recurrent c x 1 (by decide) 1
  rw [one_mul] at hd
  obtain ⟨k,_,hk⟩ := w.recurrent c (x+1) d dp 0
  have a := w.walk_single c hk hx
  have b := w.walk_mul c (w.walk_single c hx hd) k
  refine ⟨1+1*k,?_⟩
  have h := w.walk_append c a b
  push_cast at h
  convert h using 1
  ring

theorem walk_all (z : ℤ) : ∃ n, w.Walk c n z := by
  obtain ⟨n,h⟩ := w.walk_one c
  have b := w.walk_mul c h z.natAbs
  rw [one_mul] at b
  refine ⟨n*z.natAbs,?_⟩
  by_cases hz : 0 ≤ z
  · rwa [Int.natCast_natAbs,abs_of_nonneg hz] at b
  have t := w.walk_neg c b
  rwa [Int.natCast_natAbs,abs_of_neg (by omega : z < 0),neg_neg] at t

end Erdos197.Avoiding

end

/-! ## Walk Dist -/

noncomputable section
namespace Erdos197.Avoiding
variable (w : Avoiding) (c : Bool)

open scoped Classical

def dist (z : ℤ) := Nat.find (w.walk_all c z)

theorem walk_dist (z : ℤ) : w.Walk c (w.dist c z) z :=
  Nat.find_spec (w.walk_all c z)

theorem dist_le {n : ℕ} {z : ℤ} (h : w.Walk c n z) : w.dist c z ≤ n :=
  Nat.find_min' (w.walk_all c z) h

theorem dist_step (z : ℤ) {x y : ℕ} (hx : w.color x = c) (hy : w.color y = c) :
    w.dist c (z+x-y) ≤ w.dist c z + 1 :=
  w.dist_le c (w.walk_add c (w.walk_dist c z) hx hy)

theorem all_radii {z : ℤ} {r : ℕ} (hr : r ≤ w.dist c z) :
    ∃ u, w.dist c u = r := by
  generalize eq : w.dist c z = n at hr
  induction n generalizing z with
  | zero => exact ⟨z,by omega⟩
  | succ n ih =>
    by_cases e : r = n+1
    · exact ⟨z,eq.trans e.symm⟩
    have path := w.walk_dist c z
    rw [eq,Walk] at path
    obtain ⟨x,y,hx,hy,h⟩ := path
    have u := w.dist_le c h
    have v := w.dist_step c (z-x+y) hx hy
    rw [show z-x+y+x-y = z by omega] at v
    have eu : w.dist c (z-x+y) = n := by omega
    exact ih eu (by omega)

theorem dist_translate {i j : ℕ} {u v : ℤ} (iu : w.dist c u = 2*i)
    (jv : w.dist c v = 2*j) {x y : ℕ} (hx : w.color x = c) (hy : w.color y = c)
    (eq : u+x = v+y) : i = j := by
  have a := w.dist_step c u hx hy
  have b := w.dist_step c v hy hx
  rw [show u+x-y = v by omega] at a
  rw [show v+y-x = u by omega] at b
  omega

end Erdos197.Avoiding

end

/-! ## Walk Pack -/

section
namespace Erdos197.Avoiding
open Finset Density

private theorem pack_translates (w : Avoiding) (c : Bool) {k : ℕ} (u : Fin k → ℤ)
    (hu : ∀ i, w.dist c (u i) = 2*i.val) (n : ℕ) (hn : ∀ i, (u i).natAbs ≤ n) :
    k * (points ⟨w,n⟩ c 1 2).card ≤ 3*n := by
  let T := points ⟨w,n⟩ c 1 2
  let g (p : Fin k × ℕ) := (u p.1 + p.2).toNat
  have bound (p : Fin k × ℕ) (hp : p ∈ (univ ×ˢ T)) :
      n < p.2 ∧ p.2 < 2*n ∧ w.color p.2 = c := by
    obtain ⟨⟨lo,up⟩,col⟩ := mem_points.mp (mem_product.mp hp).2
    change 1*(n : ℝ) < p.2 at lo
    rw [one_mul] at lo
    exact ⟨by exact_mod_cast lo,by exact_mod_cast (show (p.2 : ℝ) < 2*n from up),col⟩
  have h : (univ ×ˢ T : Finset (Fin k × ℕ)).card ≤ (range (3*n)).card := by
    apply card_le_card_of_injOn g
    · intro p hp
      have := hn p.1
      have := bound p hp
      apply mem_range.mpr
      unfold g
      omega
    intro p hp q hq e
    unfold g at e
    have := hn p.1
    have := hn q.1
    obtain ⟨lp,_,cp⟩ := bound p hp
    obtain ⟨lq,_,cq⟩ := bound q hq
    have eq : u p.1 + p.2 = u q.1 + q.2 := by omega
    have e1 : p.1 = q.1 := Fin.ext (w.dist_translate c (hu p.1) (hu q.1) cp cq eq)
    rw [e1] at eq
    exact Prod.ext e1 (by omega)
  simpa only [card_product,card_univ,Fintype.card_fin,card_range] using h

theorem bounded_walk (c : Bool) :
    ∃ B : ℕ, ∀ (w : Avoiding) (z : ℤ), w.dist c z ≤ B := by
  obtain ⟨K,_,unif⟩ := Density.uniform c (a := 1) (b := 2) (by norm_num) (by norm_num)
  refine ⟨2*(3*K),?_⟩
  intro w z
  by_contra! big
  have ex (i : Fin (3*K+1)) := w.all_radii c (z := z) (r := 2*i.val) (by omega)
  choose u hu using ex
  obtain ⟨m,hm⟩ := unif w
  let n := m + univ.sup (fun i ↦ (u i).natAbs) + 1
  have hn (i) : (u i).natAbs ≤ n := by
    have h := le_sup (s := univ) (f := fun j ↦ (u j).natAbs) (mem_univ i)
    unfold n
    omega
  have lo := hm n (by unfold n; omega)
  have hi := pack_translates w c u hu n hn
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at hi
  have nz : 0 < n := by unfold n; omega
  have ep : 0 < (points ⟨w,n⟩ c 1 2).card := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at lo
    omega
  omega

end Erdos197.Avoiding

end

/-! ## Walk Steps -/

namespace Erdos197.Avoiding

theorem walk_pad (w : Avoiding) (c : Bool) (z : ℤ) {n : ℕ} (h : w.dist c z ≤ n) :
    w.Walk c n z := by
  obtain ⟨x,_,hx⟩ := w.recurrent c 0 1 (by decide) 0
  induction n, h using Nat.le_induction with
  | base => exact w.walk_dist c z
  | succ n _ ih =>
    have step := w.walk_add c ih hx hx
    rwa [add_sub_cancel_right] at step

end Erdos197.Avoiding

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Finset
open scoped Classical

variable {F : Ultrafilter Stage} {d : Stage → ℤ}

theorem early_select (hd : Early F (fun z ↦ (d z).natAbs))
    (P : ℕ → ℤ → ℕ → ℕ → Prop)
    (ex : ∀ᶠ z in F, ∃ x y, P z.1 (d z) x y) :
    ∃ f g : Stage → ℕ, Early F f ∧ Early F g ∧ ∀ᶠ z in F, P z.1 (d z) (f z) (g z) := by
  have all (j : ℕ) (a : ℤ) : ∃ x y, (∃ u v, P j a u v) → P j a x y := by
    by_cases h : ∃ u v, P j a u v
    · obtain ⟨x,y,h⟩ := h
      exact ⟨x,y,fun _ ↦ h⟩
    exact ⟨0,0,fun e ↦ False.elim (h e)⟩
  choose X Y h using all
  obtain ⟨R,le⟩ := hd
  have bound (A : ℕ → ℤ → ℕ) : Early F (fun z ↦ A z.1 (d z)) := by
    refine ⟨fun j ↦ (Icc (-(R j : ℤ)) (R j : ℤ)).sup (A j),?_⟩
    filter_upwards [le] with z hz
    apply le_sup (f := A z.1)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  exact ⟨_,_,bound X,bound Y,ex.mono fun z hz ↦ h _ _ hz⟩

theorem early_walk (w : ℕ → Avoiding) (c : Bool) (n : ℕ)
    (hd : Early F (fun z ↦ (d z).natAbs))
    (hw : ∀ᶠ z in F, (w z.1).Walk c (n+1) (d z)) :
    ∃ f g : Stage → ℕ, Early F f ∧ Early F g ∧
      ∀ᶠ z in F, (w z.1).color (f z) = c ∧ (w z.1).color (g z) = c ∧
        (w z.1).Walk c n (d z - f z + g z) := by
  apply early_select hd (fun j a x y ↦ (w j).color x = c ∧ (w j).color y = c ∧
    (w j).Walk c n (a-x+y))
  filter_upwards [hw] with z hz
  rwa [Avoiding.Walk] at hz

end Erdos197.Limits.Streams

end

/-! ## Route Walk -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} {S : Streams F}
    {d e : Stage → ℤ} {f g : Stage → ℕ}

theorem Early.sub (hf : Early F f) (hg : Early F g) :
    Small F (fun z ↦ (f z : ℤ) - g z) := by
  obtain ⟨R,r⟩ := hf
  obtain ⟨T,t⟩ := hg
  refine ⟨fun j ↦ R j+T j,?_⟩
  filter_upwards [r,t] with z u v
  omega

def place (q b : ℕ) (f : Stage → ℕ) (z : Stage) := b + q*f z

theorem Early.place_early (hf : Early F f) (q b : ℕ) : Early F (place q b f) := by
  obtain ⟨R,r⟩ := hf
  refine ⟨fun j ↦ b+q*R j,?_⟩
  filter_upwards [r] with z hz
  exact Nat.add_le_add_left (Nat.mul_le_mul_left q hz) b

theorem Route.congr {q i j : ℕ} (r : S.Route q i j d) (eq : ∀ᶠ z in F, d z = e z) :
    S.Route q i j e := by
  filter_upwards [r,S.base eq] with p hp he
  unfold slide at hp ⊢
  rwa [← he]

theorem place_mod {q b i j : ℕ} (m : b+j ≡ 2*i [MOD q]) (f : Stage → ℕ) (z : Stage) :
    place q b f z + j ≡ 2*i [MOD q] := by
  rw [place,Nat.add_right_comm]
  exact Nat.ModEq.trans (Nat.add_mul_mod_self_left _ _ _) m

theorem route_walk {i j h b : ℕ} {c : Bool}
    (up : (S.code h c).idx i < (S.code h c).idx j)
    (m : b+j ≡ 2*i [MOD 2*2^h]) (n : ℕ) (hd : Small F d)
    (path : ∀ᶠ z in F, ((S.w z.1).restrict b (2*2^h) (by positivity)).Walk c n (d z)) :
    S.Route (2*2^h) j j (fun z ↦ ((2*2^h : ℕ) : ℤ)*d z) := by
  induction n generalizing d with
  | zero =>
    filter_upwards [S.base path] with p hp
    rw [Avoiding.Walk] at hp
    simp only [slide,hp,mul_zero,add_zero,Int.toNat_natCast]
    exact fun e ↦ ⟨e,trivial⟩
  | succ n ih =>
    let q := 2*2^h
    let w (k) := (S.w k).restrict b q (by unfold q; positivity)
    obtain ⟨f,g,hf,hg,h⟩ := early_walk w c n hd path
    have first := early_hop (S := S) (hf.place_early q b) (hg.place_early q b)
      (h.mono fun _ u ↦ u.1) (h.mono fun _ u ↦ u.2.1)
      (Eventually.of_forall (place_mod m f)) (Eventually.of_forall (place_mod m g)) up up
    have rem : Small F (fun z ↦ d z - f z + g z) := by
      obtain ⟨R,r⟩ := hd
      obtain ⟨X,x⟩ := hf
      obtain ⟨Y,y⟩ := hg
      refine ⟨fun k ↦ R k+X k+Y k,?_⟩
      filter_upwards [r,x,y] with z u v a
      omega
    have later := ih rem (h.mono fun _ u ↦ u.2.2)
    apply (first.add later ((hf.place_early q b).sub (hg.place_early q b))).congr
    filter_upwards with z
    unfold place q
    push_cast
    ring

end Erdos197.Limits.Streams

end

/-! ## Route Any -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} (S : Streams F)

theorem early_rep (c : Bool) (q i j : ℕ) (qp : 0 < q) :
    ∃ f : Stage → ℕ, Early F f ∧ (∀ᶠ z in F, S.hue c z (f z)) ∧
      ∀ᶠ z in F, f z+j ≡ 2*i [MOD q] := by
  let b := Density.partner q j i
  have m : b+j ≡ 2*i [MOD q] := by
    rw [Nat.add_comm]
    exact Density.partner_sum qp j i
  choose n _ hn using fun k ↦ (S.w k).recurrent c b q qp 0
  let f := fun z : Stage ↦ n z.1
  have hf : Early F f := ⟨n,Eventually.of_forall fun _ ↦ le_rfl⟩
  exact ⟨_,hf.place_early q b,Eventually.of_forall fun z ↦ hn z.1,
    Eventually.of_forall (place_mod m f)⟩

variable {S} {d : Stage → ℤ} {q : ℕ}

theorem div_small (qp : 0 < q) (hd : Small F d)
    (dv : ∀ᶠ z in F, (q : ℤ) ∣ d z) :
    ∃ r : Stage → ℤ, Small F r ∧ ∀ᶠ z in F, d z = (q : ℤ)*r z := by
  let r (z : Stage) := if p : (q : ℤ) ∣ d z then p.choose else 0
  have h : ∀ᶠ z in F, d z = (q : ℤ)*r z := by
    filter_upwards [dv] with z p
    rw [show r z = p.choose by simp only [r,dif_pos p]]
    exact p.choose_spec
  obtain ⟨R,hR⟩ := hd
  refine ⟨r,⟨R,?_⟩,h⟩
  filter_upwards [hR,h] with z hz eq
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast] at hz
  exact (Nat.le_mul_of_pos_left _ qp).trans hz

theorem join_mod {j k : ℕ} {a : ℕ} {f g : ℕ}
    (fm : f+j ≡ a [MOD q]) (gm : g+k ≡ a [MOD q])
    {v : ℤ} (e : (j : ℤ)+v ≡ k [ZMOD (q : ℤ)]) :
    (q : ℤ) ∣ v - ((f : ℤ)-g) := by
  have b := Int.natCast_modEq_iff.mpr (fm.trans gm.symm)
  push_cast at b
  have u := b.dvd
  have w := e.dvd
  rw [show v - ((f : ℤ)-g) = ((g : ℤ)+k-(f+j)) - (k-((j : ℤ)+v)) by ring]
  exact dvd_sub u w

theorem route_any {h i j k : ℕ} {c : Bool}
    (hd : Small F d)
    (m : ∀ᶠ z in F, (j : ℤ)+d z ≡ k [ZMOD ((2*2^h : ℕ) : ℤ)])
    (up : (S.code h c).idx i < (S.code h c).idx j)
    (up' : (S.code h c).idx i < (S.code h c).idx k) :
    S.Route (2*2^h) j k d := by
  let q := 2*2^h
  have qp : 0 < q := by unfold q; positivity
  obtain ⟨f,hf,fc,fm⟩ := S.early_rep c q i j qp
  obtain ⟨g,hg,gc,gm⟩ := S.early_rep c q i k qp
  have step := early_hop hf hg fc gc fm gm up up'
  let v (z : Stage) := d z - ((f z : ℤ)-g z)
  have small : Small F v := by
    obtain ⟨X,x⟩ := hd
    obtain ⟨Y,y⟩ := hf.sub hg
    refine ⟨fun n ↦ X n+Y n,?_⟩
    filter_upwards [x,y] with z xd yd
    unfold v
    omega
  have dv : ∀ᶠ z in F, (q : ℤ) ∣ v z := by
    filter_upwards [fm,gm,m] with z u w a
    exact join_mod u w a
  obtain ⟨r,hr,eq⟩ := div_small qp small dv
  let b := Density.partner q k i
  have bmod : b+k ≡ 2*i [MOD q] := by
    rw [Nat.add_comm]
    exact Density.partner_sum qp k i
  obtain ⟨B,walk⟩ := Avoiding.bounded_walk c
  have later := route_walk up' bmod B hr
    (Eventually.of_forall fun z ↦ Avoiding.walk_pad _ c _ (walk _ _))
  apply (step.add later (hf.sub hg)).congr
  filter_upwards [eq] with z hz
  change (f z : ℤ)-g z + (q : ℤ)*r z = d z
  rw [← hz]
  unfold v
  ring

end Erdos197.Limits.Streams

end

/-! ## Thin Classes -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset

variable {F : Ultrafilter Stage} (S : Streams F)

def residue (q i : ℕ) (_ : Stage) (x : ℕ) := x ≡ i [MOD q]

theorem residue_count (h i : ℕ) {a b : ℝ} (ap : 0 < a) (ab : a < b) :
    Tendsto (S.weight (band (residue (2^h) i) (S.edge a) (S.edge b)))
      (F : Filter Stage) (𝓝 ((b-a) / ((2^h : ℕ) : ℝ))) := by
  have t (c : Bool) := (S.calibrated h i c).limit (by positivity)
    (S.fixed a) (S.fixed b) ap ab
  have v := (t true).add (t (!true))
  rw [← add_div,S.profile_add true ap ab] at v
  apply v.congr'
  filter_upwards with z
  let C (c : Bool) := band (lane (2^h) i (S.hue c)) (S.edge a) (S.edge b) z
  have d : Disjoint (C true) (C (!true)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have t : (S.w z.1).color x = true := (mem_portion.mp hx).2.2.2
    have f : (S.w z.1).color x = false := (mem_portion.mp hy).2.2.2
    simp [t] at f
  have eq : band (residue (2^h) i) (S.edge a) (S.edge b) z = C true ∪ C (!true) := by
    ext x
    simp only [C,band,mem_union,mem_portion,lane,inClass,residue,hue]
    cases (S.w z.1).color x <;> simp
  unfold weight
  rw [eq,card_union_of_disjoint d,Nat.cast_add,add_div]

variable {S}
theorem usually_except_two {P : Stage → ℕ → Prop}
    (h : ∀ k : ℕ, ∃ i j : ℕ, ∀ᶠ p in S.bulk, ¬p.2 ≡ i [MOD 2^k] →
       ¬p.2 ≡ j [MOD 2^k] → P p.1 p.2) : S.Usually P := by
  intro a b ap ab
  apply tendsto_order.2
  constructor
  · intro x hx
    exact (S.weight_nonneg _).mono fun _ ge ↦ hx.trans_le ge
  intro ε pos
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*(b-a)/ε) (by norm_num : (1 : ℝ) < 2)
  have qp : 0 < ((2^k : ℕ) : ℝ) := by positivity
  have large : 2*(b-a) / ((2^k : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ qp,mul_comm ε]
    push_cast
    exact (div_lt_iff₀ pos).mp hk
  obtain ⟨i,j,g⟩ := h k
  let Q (z : Stage) (x : ℕ) := ¬x ≡ i [MOD 2^k] → ¬x ≡ j [MOD 2^k] → P z x
  change S.Usually Q at g
  let C (r) := band (residue (2^k) r) (S.edge a) (S.edge b)
  let B := failures Q (S.edge a) (S.edge b)
  have bd := ((S.residue_count k i ap ab).add (S.residue_count k j ap ab)).add (g a b ap ab)
  have less := bd.eventually (gt_mem_nhds (show (b-a)/((2^k : ℕ) : ℝ) +
      (b-a)/((2^k : ℕ) : ℝ) + 0 < ε by rw [add_zero,← add_div,← two_mul]; exact large))
  filter_upwards [less,S.positive] with z lt p
  apply lt_of_le_of_lt _ lt
  have sub : failures P (S.edge a) (S.edge b) z ⊆ C i z ∪ C j z ∪ B z := by
    intro x hx
    obtain ⟨v,w,n⟩ := mem_failures.mp hx
    by_cases hi : x ≡ i [MOD 2^k]
    · exact mem_union_left _ (mem_union_left _ (mem_portion.mpr ⟨v,w,hi⟩))
    by_cases hj : x ≡ j [MOD 2^k]
    · exact mem_union_left _ (mem_union_right _ (mem_portion.mpr ⟨v,w,hj⟩))
    exact mem_union_right _ (mem_failures.mpr ⟨v,w,fun t ↦ n (t hi hj)⟩)
  have card := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  unfold weight
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) p.le

end Erdos197.Limits.Streams

end

/-! ## Word Shift -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} (S : Streams F)

def Period (d : Stage → ℤ) :=
  ∀ᶠ p in S.bulk, (S.w p.1.1).color (slide d p.1 p.2) = (S.w p.1.1).color p.2

theorem period_small {d : Stage → ℤ} (hd : Small F d) : S.Period d := by
  change S.Usually (fun z x ↦ (S.w z.1).color (slide d z x) = (S.w z.1).color x)
  apply usually_except_two
  intro h
  let q := 2^h
  have qp : 0 < q := by unfold q; positivity
  let C := S.code h true
  obtain ⟨i,_,low⟩ := C.onto 0 qp
  obtain ⟨t,m⟩ := fixed_mod F d (show 0 < 2*q by omega)
  obtain ⟨k,back⟩ := back_class qp i t
  refine ⟨i,k,?_⟩
  apply classwise (show 0 < 2*q by omega)
    (fun z x ↦ ¬x ≡ i [MOD q] → ¬x ≡ k [MOD q] →
      (S.w z.1).color (slide d z x) = (S.w z.1).color x)
  intro j
  have up (r : ℕ) (ne : ¬r ≡ i [MOD q]) : C.idx i < C.idx r := by
    by_contra! less
    exact ne (C.equal_class (by omega))
  by_cases e : j ≡ i [MOD q]
  · filter_upwards with p
    intro xj no
    exact False.elim (no ((xj.of_dvd (dvd_mul_left _ _)).trans e))
  by_cases u : j+t ≡ i [MOD q]
  · filter_upwards with p
    intro xj _ no
    exact False.elim (no ((xj.of_dvd (dvd_mul_left _ _)).trans (back j u)))
  have modj : ∀ᶠ z in F, (j : ℤ) + d z ≡ ((j+t : ℕ) : ℤ) [ZMOD ((2*q : ℕ) : ℤ)] := by
    filter_upwards [m] with z hmod
    rw [Nat.cast_add]
    exact hmod.add_left _
  have r := route_any (S := S) (c := true) (h := h) hd modj (up j e) (up (j+t) u)
  filter_upwards [r] with p ht
  intro xj _ _
  exact (ht xj).2

end Erdos197.Limits.Streams

end

/-! ## Word Double -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} {S : Streams F}

theorem bulk_double {P : Sample → Prop} (h : ∀ᶠ p in S.bulk, P p) :
    ∀ᶠ p in S.bulk, P (p.1,2*p.2) := by
  suffices hb : ∀ᶠ p in S.bulk, True → P (p.1,2*p.2) from hb.mono fun _ t ↦ t trivial
  apply S.transfer h (fun _ x ↦ 2*x) (fun _ _ ↦ True)
  · intro a b ap ab
    refine ⟨2*a,2*b,by linarith,by linarith,?_⟩
    filter_upwards with z
    intro x hx _
    unfold Inside edge at hx ⊢
    push_cast
    constructor <;> linarith [hx.1,hx.2]
  filter_upwards with p
  intro _ y _ eq
  omega

variable (S)
theorem word_double :
    ∀ᶠ p in S.bulk, (S.w p.1.1).color (2*p.2) ≠ (S.w p.1.1).color p.2 := by
  change S.Usually (fun z x ↦ (S.w z.1).color (2*x) ≠ (S.w z.1).color x)
  apply usually_except_two
  intro h
  let C := S.code h true
  have qp : 0 < (2:ℕ)^h := by positivity
  obtain ⟨j,_,last⟩ := C.onto (2^h-1) (by omega)
  refine ⟨j,j,?_⟩
  apply classwise qp (fun z x ↦ ¬x ≡ j [MOD 2^h] → ¬x ≡ j [MOD 2^h] →
    (S.w z.1).color (2*x) ≠ (S.w z.1).color x)
  intro i
  by_cases bad : i ≡ j [MOD 2^h]
  · filter_upwards with p
    intro xp ne
    exact False.elim (ne (xp.trans bad))
  have up : C.idx i < C.idx j := by
    have le := C.bound i
    by_contra! fail
    exact bad (C.equal_class (by omega))
  obtain ⟨f,hf,fc,fm⟩ := S.early_rep true (2*2^h) i j (by positivity)
  have pair := S.bulk_iff.mpr (early_pair hf fc fm up)
  let d (z : Stage) : ℤ := -(f z : ℤ)
  have small : Small F d := by
    obtain ⟨R,hR⟩ := hf
    refine ⟨R,?_⟩
    filter_upwards [hR] with z hz
    simpa [d] using hz
  have per := bulk_double (S := S)
    (P := fun p ↦ (S.w p.1.1).color (slide d p.1 p.2) = (S.w p.1.1).color p.2)
    (S.period_small small)
  filter_upwards [pair,per] with p comp e
  intro xp _ _
  have n := comp xp
  have eq : slide d p.1 (2*p.2) = point f p.1 p.2 := by
    unfold slide point d
    omega
  change (S.w p.1.1).color (slide d p.1 (2*p.2)) = (S.w p.1.1).color (2*p.2) at e
  rw [← e,eq]
  exact n

end Erdos197.Limits.Streams

end

/-! ## Off Period -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} {S : Streams F} {f g : Stage → ℕ} {t : ℝ}

theorem per_small (S : Streams F) (h : Early F f) : S.Per f := by
  have sm : Small F (fun z ↦ (f z : ℤ)) := by
    obtain ⟨R,r⟩ := h
    exact ⟨R,r.mono fun z hz ↦ by simpa using hz⟩
  filter_upwards [S.period_small sm] with p eq
  rw [show slide (fun z ↦ (f z : ℤ)) p.1 p.2 = p.2 + f p.1 by
    dsimp only [slide]; omega] at eq
  exact eq

theorem PerClass.full {q j : ℕ} (e : S.PerClass f q j) (qp : 0 < q)
    (hf : S.Cut (fun z ↦ f z) t) : S.Per f := by
  apply classwise qp (fun z x ↦ (S.w z.1).color (x+f z) = (S.w z.1).color x)
  intro i
  let k := j+(q-1)*i
  have m : i+k ≡ j [MOD q] := by
    have a : (q-1)*i+i = q*i := by
      conv_rhs => rw [← Nat.sub_add_cancel qp,Nat.succ_mul]
    rw [show i+k = j+q*i by unfold k; omega]
    exact Nat.add_mul_mod_self_left _ _ _
  have ek : Early F (fun _ ↦ k) := ⟨fun _ ↦ k,Eventually.of_forall fun _ ↦ le_rfl⟩
  have pk := S.per_small ek
  have after := hf.bulk_add (P := fun p ↦ (S.w p.1.1).color (p.2+k) = (S.w p.1.1).color p.2) pk
  have later := (ek.cut S).bulk_add (P := fun p ↦ p.2 ≡ j [MOD q] →
    (S.w p.1.1).color (p.2+f p.1) = (S.w p.1.1).color p.2) e
  filter_upwards [pk,after,later] with p a b l
  intro pi
  have u := l ((pi.add_right k).trans m)
  change (S.w p.1.1).color (p.2+k+f p.1) = (S.w p.1.1).color (p.2+k) at u
  rw [Nat.add_right_comm] at u
  exact b.symm.trans (u.trans a)

theorem off_bin_period {h i : ℕ} {c : Bool} (hf : S.Cut (fun z ↦ f z) t)
    (bad : ∀ᶠ z in F, S.OffBin h i c z (f z)) : S.Per f := by
  let q := 2*2^h
  have qp : 0 < q := by unfold q; positivity
  obtain ⟨j,m⟩ := fixed_mod F (fun z ↦ ((2*i : ℕ) : ℤ) - (f z : ℤ)) qp
  have md : ∀ᶠ z in F, f z+j ≡ 2*i [MOD 2*2^h] := by
    filter_upwards [m] with z e
    apply Int.natCast_modEq_iff.mp
    rw [Nat.cast_add]
    have u := e.symm.add_left (f z : ℤ)
    rwa [show (f z : ℤ) + (((2*i : ℕ) : ℤ) - f z) = ((2*i : ℕ) : ℤ) by omega] at u
  exact (per_class hf bad md S.word_double).full qp hf

theorem Per.half (p : S.Per (fun z ↦ 2*f z)) (hf : S.Cut (fun z ↦ f z) t) :
    S.Per f := by
  have a := hf.bulk_add (P := fun p ↦ (S.w p.1.1).color (2*p.2) ≠
    (S.w p.1.1).color p.2) S.word_double
  have b := bulk_double (S := S) (P := fun p ↦ (S.w p.1.1).color (p.2+2*f p.1) =
    (S.w p.1.1).color p.2) p
  filter_upwards [a,b,S.word_double] with p ne eq dbl
  change (S.w p.1.1).color (2*(p.2+f p.1)) ≠ (S.w p.1.1).color (p.2+f p.1) at ne
  change (S.w p.1.1).color (2*p.2+2*f p.1) = (S.w p.1.1).color (2*p.2) at eq
  rw [Nat.mul_add,eq] at ne
  have diff {x y z : Bool} (h : z ≠ x) (g : z ≠ y) : x = y := by decide +revert
  exact diff ne dbl

theorem Per.remove_offset (p : S.Per g) (hf : S.Cut (fun z ↦ f z) t)
    (sg : Small F (fun z ↦ (g z : ℤ)-f z)) : S.Per f := by
  let d (z) : ℤ := (g z : ℤ)-f z
  have a := hf.bulk_add (P := fun p ↦ (S.w p.1.1).color (slide d p.1 p.2) =
    (S.w p.1.1).color p.2) (S.period_small sg)
  filter_upwards [p,a] with p e u
  change (S.w p.1.1).color (slide d p.1 (p.2+f p.1)) =
    (S.w p.1.1).color (p.2+f p.1) at u
  rw [show slide d p.1 (p.2+f p.1) = p.2+g p.1 by unfold slide d; omega] at u
  exact u.symm.trans e

end Erdos197.Limits.Streams

end

/-! ## Local Moves -/

section
namespace Erdos197.Avoiding
variable {q : ℕ}

def Near (x R z : ℕ) : Prop :=
  ∃ a : ℕ, (a = 1 ∨ a = 2 ∨ a = 4) ∧ z ≤ a*x+R ∧ a*x ≤ z+R

theorem near_move {x y R K z : ℕ} (h : Near y R z) (u : x ≤ y+K) (v : y ≤ x+K) :
    Near x (R+4*K) z := by
  obtain ⟨a,ha,l,r⟩ := h
  refine ⟨a,ha,?_⟩
  rcases ha with rfl | rfl | rfl <;> omega

theorem near_mono {x R T z : ℕ} (h : Near x R z) (e : R ≤ T) : Near x T z := by
  obtain ⟨a,ha,l,r⟩ := h
  exact ⟨a,ha,by omega,by omega⟩

variable (w : Avoiding)

def Quiet (A : Bool → Code q) (x R : ℕ) :=
  ∀ u v c, Near x R u → Near x R v → w.color u = c → w.color v = c →
    (A c).idx u + 3 ≤ (A c).idx v → w.pos v < w.pos u → False

def Move (A : Bool → Code q) (r : ℕ) (d : ℤ) :=
  ∃ R : ℕ, ∀ x y : ℕ, R < x → x ≡ r [MOD q] → (y : ℤ) = x+(q : ℤ)*d →
    w.Quiet A x R → w.color x = false → w.color y = false

variable {w} {A : Bool → Code q} {r : ℕ} {d e : ℤ}

theorem Move.add (p : w.Move A r d) (v : w.Move A r e) : w.Move A r (d+e) := by
  obtain ⟨R,hR⟩ := p
  obtain ⟨T,hT⟩ := v
  let K := ((q : ℤ)*d).natAbs
  refine ⟨R+T+4*K,?_⟩
  intro x y late xr eq quiet cx
  let z := ((x : ℤ)+(q : ℤ)*d).toNat
  have zq : (z : ℤ) = x+(q : ℤ)*d := by unfold z; unfold K at late; omega
  have left : x ≤ z+K := by unfold K; omega
  have right : z ≤ x+K := by unfold K; omega
  have cz := hR x z (by omega) xr zq
    (fun i j c hi hj ↦ quiet i j c (near_mono hi (by omega)) (near_mono hj (by omega))) cx
  have zx : z ≡ x [MOD q] := by
    apply Int.natCast_modEq_iff.mp
    rw [zq]
    exact Int.modEq_iff_add_fac.mpr ⟨d,rfl⟩ |>.symm
  rw [mul_add] at eq
  apply hT z y (by omega) (zx.trans xr) (by omega) _ cz
  intro i j c hi hj
  exact quiet i j c (near_mono (near_move hi left right) (by omega))
    (near_mono (near_move hj left right) (by omega))

theorem Move.times (p : w.Move A r d) (k : ℕ) : w.Move A r (d*k) := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    intro x y _ _ eq _ cx
    simp at eq
    rwa [eq]
  | succ k ih =>
    rw [Nat.cast_succ,mul_add,mul_one]
    exact ih.add p

theorem move_unit {n k : ℕ} (np : 0 < n) (back : w.Move A r (-(n : ℤ)))
    (forward : w.Move A r (1+(n : ℤ)*k)) :
    w.Move A r 1 ∧ w.Move A r (-1) := by
  have first := forward.add (back.times k)
  rw [show 1+(n : ℤ)*k + -(n : ℤ)*k = 1 by ring] at first
  have second := back.add (first.times (n-1))
  rw [show -(n : ℤ) + 1*((↑(n-1) : ℤ)) = -1 by omega] at second
  exact ⟨first,second⟩

end Erdos197.Avoiding

end

/-! ## Scale Period -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} {S : Streams F}
    {f g : Stage → ℕ} {h i : ℕ} {c : Bool} {t : ℝ}

theorem near_period (hf : S.Cut (fun z ↦ f z) t)
    (bad : ∀ᶠ z in F, S.OffBin h i c z (g z)) {R : ℕ → ℕ}
    (near : ∀ᶠ z in F, Avoiding.Near (f z) (R z.1) (g z)) :
    S.Per f := by
  have finite : ∀ᶠ z in F, ∃ a : Fin 5, (a.val = 1 ∨ a.val = 2 ∨ a.val = 4) ∧
      ((g z : ℤ) - ((a.val * f z : ℕ) : ℤ)).natAbs ≤ R z.1 := by
    filter_upwards [near] with z hz
    obtain ⟨a,ha,l,u⟩ := hz
    exact ⟨⟨a,by omega⟩,ha,show ((g z : ℤ) - ((a * f z : ℕ) : ℤ)).natAbs ≤ R z.1 by omega⟩
  obtain ⟨a,ha⟩ := split_finite finite
  have sm : Small F (fun z ↦ (g z : ℤ)-((a.val*f z : ℕ) : ℤ)) :=
    ⟨R,ha.mono fun _ v ↦ v.2⟩
  obtain ⟨_,e,_⟩ := ha.exists
  have get {k : Stage → ℕ} {v : ℝ} (hk : S.Cut (fun z ↦ k z) v)
      (hs : Small F (fun z ↦ (g z : ℤ)-k z)) : S.Per k :=
    (off_bin_period (hk.small_change hs) bad).remove_offset hk hs
  rcases e with e|e|e
  · simp only [e,one_mul] at sm
    exact get hf sm
  · rw [e] at sm
    exact (get hf.twice sm).half hf
  · rw [e] at sm
    have id : ∀ x : ℕ, 4*x = 2*(2*x) := by intro x; omega
    simp only [id] at sm
    exact ((get hf.twice.twice sm).half hf.twice).half hf

theorem choose_point {P : Stage → ℕ → Prop} (ex : ∀ᶠ z in F, ∃ y, P z y) :
    ∃ y : Stage → ℕ, ∀ᶠ z in F, P z (y z) := by
  classical
  refine ⟨fun z ↦ if h : ∃ y, P z y then h.choose else 0,?_⟩
  filter_upwards [ex] with z hz
  rw [dif_pos hz]
  exact hz.choose_spec

end Erdos197.Limits.Streams

end

/-! ## Legs -/

section
namespace Erdos197.Avoiding
variable {q : ℕ} (w : Avoiding)

structure Leg (A : Bool → Code q) (c : Bool) (r t f : ℕ) : Prop where
  col : w.color f = c
  hit : f+t ≡ 2*r [MOD q]
  rise : (A c).idx r + 3 ≤ (A c).idx t

variable {w} {A : Bool → Code q} {c : Bool} {r s t f g x R z : ℕ}

theorem Leg.lands (a : w.Leg A c r t f) (zr : z ≡ r [MOD q]) (small : f < z) :
    2*z-f ≡ t [MOD q] := by
  apply Nat.ModEq.add_left_cancel' f
  rw [Nat.add_sub_of_le (by omega : f ≤ 2*z)]
  exact (zr.mul_left 2).trans a.hit.symm

theorem Leg.force (a : w.Leg A c r t f) (quiet : w.Quiet A x R)
    (zr : z ≡ r [MOD q]) (small : f < z) (cz : w.color z = c)
    (early : w.pos f < w.pos z) (nz : Near x R z) (nt : Near x R (2*z-f)) :
    w.color (2*z-f) = (!c) := by
  have ne : w.color (2*z-f) ≠ c := by
    intro cy
    have pre := (w.before (a.col.trans cz.symm) (cy.trans cz.symm) (by omega)).mp early
    have rise : (A c).idx z + 3 ≤ (A c).idx (2*z-f) := by
      rw [(A c).congr zr,(A c).congr (a.lands zr small)]
      exact a.rise
    exact quiet z (2*z-f) c nz nt cz cy rise pre
  cases c <;> simpa using ne

theorem move_residue {y : ℕ} {d : ℤ} (xr : x ≡ r [MOD q])
    (eq : (y : ℤ) = x+(q : ℤ)*d) : y ≡ r [MOD q] := by
  apply Nat.ModEq.trans _ xr
  apply Int.natCast_modEq_iff.mp
  exact (Int.modEq_iff_add_fac.mpr ⟨d,eq⟩).symm

theorem leg_pair (a : w.Leg A false r t f) (b : w.Leg A true r t g)
    {d : ℤ} (hit : 2*((q : ℤ)*d) + f = g) : w.Move A r d := by
  obtain ⟨N,hn,early⟩ := w.before_all (f+g)
  refine ⟨5*N+1,?_⟩
  intro x y late xr eq quiet cx
  by_contra wrong
  have cy : w.color y = true := by simpa using wrong
  have yr := move_residue xr eq
  have u := a.force quiet xr (by omega) cx
    (early f (by omega) x (by omega) (cx.trans a.col.symm))
    ⟨1,by simp,by omega,by omega⟩ ⟨2,by simp,by omega,by omega⟩
  have v := b.force quiet yr (by omega) cy
    (early g (by omega) y (by omega) (cy.trans b.col.symm))
    ⟨1,by simp,by omega,by omega⟩ ⟨2,by simp,by omega,by omega⟩
  rw [show 2*x-f = 2*y-g by omega] at u
  simp [v] at u

end Erdos197.Avoiding

end

/-! ## Leg Square -/

section
namespace Erdos197.Avoiding
variable {q : ℕ} {w : Avoiding} {A : Bool → Code q} {r s t f g b e : ℕ}

set_option maxHeartbeats 600000 in
theorem leg_square (sf : w.Leg A false r t f) (tg : w.Leg A true r s g)
    (tb : w.Leg A true t r b) (se : w.Leg A false s r e)
    {d : ℤ} (hit : 4*((q : ℤ)*d) + 2*f + b = 2*g + e) : w.Move A r d := by
  obtain ⟨N,hn,early⟩ := w.before_all (f+g+b+e)
  refine ⟨10*N+1,?_⟩
  intro x y late xr eq quiet cx
  by_contra wrong
  have cy : w.color y = true := by simpa using wrong
  have yr := move_residue xr eq
  let u := 2*x-f
  let v := 2*y-g
  have ut : u ≡ t [MOD q] := sf.lands xr (by omega)
  have vs : v ≡ s [MOD q] := tg.lands yr (by omega)
  have nu : Near x (10*N+1) u := ⟨2,by simp,by unfold u; omega,by unfold u; omega⟩
  have nv : Near x (10*N+1) v := ⟨2,by simp,by unfold v; omega,by unfold v; omega⟩
  have cu : w.color u = true := sf.force quiet xr (by omega) cx
    (early f (by omega) x (by omega) (cx.trans sf.col.symm)) ⟨1,by simp,by omega,by omega⟩ nu
  have cv : w.color v = false := tg.force quiet yr (by omega) cy
    (early g (by omega) y (by omega) (cy.trans tg.col.symm)) ⟨1,by simp,by omega,by omega⟩ nv
  have last : 2*u-b = 2*v-e := by unfold u v; omega
  have nb : Near x (10*N+1) (2*u-b) := ⟨4,by simp,by unfold u; omega,by unfold u; omega⟩
  have ne : Near x (10*N+1) (2*v-e) := last ▸ nb
  have a := tb.force quiet ut (by unfold u; omega) cu
    (early b (by omega) u (by unfold u; omega) (cu.trans tb.col.symm)) nu nb
  have l := se.force quiet vs (by unfold v; omega) cv
    (early e (by omega) v (by unfold v; omega) (cv.trans se.col.symm)) nv ne
  rw [last] at a
  simp [l] at a

end Erdos197.Avoiding

end

/-! ## Leg Units -/

section
namespace Erdos197.Avoiding
variable {q : ℕ} {w : Avoiding} {A : Bool → Code q} {r : ℕ}

/-- One negative displacement and a later displacement congruent to one
modulo its absolute value suffice. -/
theorem two_moves {D n a : ℕ} {c : Bool} (p : 0 < D) (np : 0 < n) (ac : w.color a = c)
    (step : ∀ u : ℕ, w.color (a+D*u) = c → w.Move A r ((u : ℤ)-n)) :
    w.Move A r 1 ∧ w.Move A r (-1) := by
  have back := step 0 (by simpa using ac)
  rw [Int.natCast_zero,zero_sub] at back
  obtain ⟨k,_,hk⟩ := w.recurrent c (a+D*(n+1)) (D*n) (Nat.mul_pos p np) 0
  rw [Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add] at hk
  have f := step _ hk
  rw [show ((↑(n+1+n*k) : ℤ)) - n = 1+(n : ℤ)*k by push_cast; ring] at f
  exact move_unit np back f

theorem plus_multiple {f t m b : ℕ} (e : f+t ≡ b [MOD q]) (n : ℕ) :
    f+m*q*n+t ≡ b [MOD q] := by
  rw [Nat.add_right_comm,Nat.mul_assoc,Nat.mul_left_comm m q]
  exact Nat.ModEq.trans (Nat.add_mul_mod_self_left _ _ _) e

theorem anchor_mod {f t m b n : ℕ} (e : f+t = b+m*q*n) :
    f+t ≡ b [MOD q] := by
  rw [e,Nat.mul_assoc,Nat.mul_left_comm m q]
  exact Nat.add_mul_mod_self_left _ _ _

theorem common_moves (w : Avoiding) {t : ℕ}
    (up : (A false).idx r + 3 ≤ (A false).idx t)
    (rise : (A true).idx r + 3 ≤ (A true).idx t) :
    w.Move A r 1 ∧ w.Move A r (-1) := by
  have qp := (A false).positive
  obtain ⟨g,_,cg,k,eg⟩ := w.anchor true (2*q) r t 0 (by omega)
  have mg := anchor_mod eg
  obtain ⟨n,hn,cn⟩ := w.recurrent false g (2*q) (by omega) 1
  apply two_moves (D := 2*q) (by omega) hn cg
  intro u cu
  apply leg_pair (f := g+2*q*n) (g := g+2*q*u) (t := t)
    ⟨cn,plus_multiple (m := 2) mg n,up⟩ ⟨cu,plus_multiple (m := 2) mg u,rise⟩
  push_cast
  ring

end Erdos197.Avoiding

end

/-! ## Opposite Moves -/

section
namespace Erdos197.Avoiding
variable {q : ℕ} {A : Bool → Code q}

set_option maxHeartbeats 500000 in
theorem opposite_moves (w : Avoiding) {r s t : ℕ}
    (s0 : (A false).idx s + 3 ≤ (A false).idx r)
    (t0 : (A false).idx r + 3 ≤ (A false).idx t)
    (t1 : (A true).idx t + 3 ≤ (A true).idx r)
    (s1 : (A true).idx r + 3 ≤ (A true).idx s) :
    w.Move A r 1 ∧ w.Move A r (-1) := by
  have qp := (A false).positive
  obtain ⟨f,_,cf,i,ei⟩ := w.anchor false (4*q) r t 0 (by omega)
  obtain ⟨g,_,cg,j,ej⟩ := w.anchor true (4*q) r s 0 (by omega)
  obtain ⟨e,_,ce,l,el⟩ := w.anchor false (4*q) s r 0 (by omega)
  obtain ⟨b,large,cb,k,ek⟩ := w.anchor true (4*q) t r (2*g+e+1) (by omega)
  let n := 2*i+k-(2*j+l)
  have eq : 2*f+b+4*q*(2*j+l) = 2*g+e+4*q*(2*i+k) := by
    rw [Nat.mul_add (4*q),Nat.mul_add (4*q),Nat.mul_left_comm (4*q) 2 j,
      Nat.mul_left_comm (4*q) 2 i]
    omega
  have lt : 2*j+l < 2*i+k :=
    Nat.lt_of_mul_lt_mul_left (show 4*q*(2*j+l) < 4*q*(2*i+k) by omega)
  have np : 0 < n := by unfold n; omega
  have ne : 2*f+b = 2*g+e+4*q*n := by unfold n; rw [Nat.mul_sub]; omega
  apply two_moves (D := 4*q) (by omega) np ce
  intro u cu
  apply leg_square (f := f) (g := g) (b := b) (e := e+4*q*u) (s := s) (t := t)
    ⟨cf,anchor_mod ei,t0⟩ ⟨cg,anchor_mod ej,s1⟩ ⟨cb,anchor_mod ek,t1⟩
    ⟨cu,plus_multiple (m := 4) (anchor_mod el) u,s0⟩
  have he : 2*(f : ℤ)+b = 2*(g : ℤ)+e+4*(q : ℤ)*n := by exact_mod_cast ne
  push_cast
  linarith

theorem find_moves (A : Bool → Code q) (hq : 17 ≤ q) :
    ∃ r, ∀ w : Avoiding, w.Move A r 1 ∧ w.Move A r (-1) := by
  rcases (A false).alternatives (A true) hq with ⟨r,t,u,v⟩ | ⟨s,r,t,a,b,d,e⟩
  · exact ⟨r,fun w ↦ common_moves w u v⟩
  · exact ⟨r,fun w ↦ opposite_moves w a b d e⟩

end Erdos197.Avoiding

end

/-! ## Quiet Change -/

section
namespace Erdos197.Avoiding
variable {q r : ℕ} {A : Bool → Code q} {w : Avoiding}

theorem force_change (next : w.Move A r 1) (prev : w.Move A r (-1)) :
    ∃ R, ∀ x > R, x ≡ r [MOD q] → w.color x ≠ w.color (x+q) → ¬w.Quiet A x R := by
  obtain ⟨N,u⟩ := next
  obtain ⟨M,v⟩ := prev
  refine ⟨N+M+4*q,?_⟩
  intro x late xr change quiet
  by_cases c : w.color x = false
  · have k := u x (x+q) (by omega) xr (by push_cast; ring)
      (fun i j t hi hj ↦ quiet i j t (near_mono hi (by omega)) (near_mono hj (by omega))) c
    exact change (c.trans k.symm)
  have cx : w.color (x+q) = false := by
    cases h : w.color (x+q) with
    | false => rfl
    | true => exact False.elim (change ((show w.color x = true by simpa using c).trans h.symm))
  have j : x+q ≡ r [MOD q] := Nat.ModEq.trans (Nat.add_mod_right _ _) xr
  apply c
  apply v (x+q) x (by omega) j (by push_cast; ring) _ cx
  intro i l t hi hl
  exact quiet i l t (near_mono (near_move (x := x) (K := q) hi (by omega) le_rfl) (by omega))
    (near_mono (near_move (x := x) (K := q) hl (by omega) le_rfl) (by omega))

theorem choose_residue (A : Bool → Code q) (hq : 17 ≤ q) :
    ∃ r, ∀ w : Avoiding, ∃ R, ∀ x > R, x ≡ r [MOD q] →
      w.color x ≠ w.color (x+q) → ¬w.Quiet A x R := by
  obtain ⟨r,hr⟩ := find_moves A hq
  exact ⟨r,fun w ↦ force_change (hr w).1 (hr w).2⟩

end Erdos197.Avoiding

end

/-! ## Witness Bin -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} (S : Streams F)

theorem witness_bin (h : ℕ) :
    ∀ᶠ z in F, ∀ x R, ¬(S.w z.1).Quiet (S.code h) x R →
      ∃ (y : ℕ) (i : Fin (2^h)) (c : Bool), Avoiding.Near x R y ∧ S.OffBin h i.val c z y := by
  filter_upwards [eventually_all.mpr (S.order h)] with z ord
  intro x R n
  unfold Avoiding.Quiet at n
  push Not at n
  obtain ⟨u,v,c,nu,nv,cu,cv,rise,back⟩ := n
  let C := S.code h c
  have bound := C.bound v
  change C.idx u + 3 ≤ C.idx v at rise
  obtain ⟨i,hi,ei⟩ := C.onto (C.idx u+1) (by omega)
  obtain ⟨j,hj,ej⟩ := C.onto (C.idx u+2) (by omega)
  by_cases small : ∀ a, a ≡ i [MOD 2^h] → S.clean h c z a →
      (S.w z.1).pos a < (S.w z.1).pos u
  · refine ⟨u,⟨i,hi⟩,c,nu,cu,?_⟩
    intro a ai ca
    have e : C.idx a = C.idx i := C.congr ai
    exact Or.inl ⟨show C.idx u < C.idx a by omega,small a ai ca⟩
  push Not at small
  obtain ⟨a,ai,ca,la⟩ := small
  refine ⟨v,⟨j,hj⟩,c,nv,cv,?_⟩
  intro b bj cb
  have ea := C.congr ai
  have eb : C.idx b = C.idx j := C.congr bj
  have p := ord c a b ca cb (show C.idx a < C.idx b by omega)
  exact Or.inr ⟨show C.idx b < C.idx v by omega,by omega⟩

end Erdos197.Limits.Streams

end

/-! ## Change Period -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

variable {F : Ultrafilter Stage} (S : Streams F)

theorem changes (h : ℕ) (hq : 17 ≤ 2^h) :
    ∃ r : ℕ, ∀ (x : Stage → ℕ) (t : ℝ), 0 < t → S.Cut (fun z ↦ x z) t →
      (∀ᶠ z in F, x z ≡ r [MOD 2^h] ∧
        (S.w z.1).color (x z) ≠ (S.w z.1).color (x z+2^h)) → S.Per x := by
  obtain ⟨r,p⟩ := Avoiding.choose_residue (S.code h) hq
  choose R bound using fun j ↦ p (S.w j)
  refine ⟨r,?_⟩
  intro x t tp hx change
  have e : ∀ᶠ z in F, ∃ y : ℕ, ∃ i : Fin (2^h), ∃ c : Bool,
      Avoiding.Near (x z) (R z.1) y ∧ S.OffBin h i.val c z y := by
    filter_upwards [S.witness_bin h,hx.above tp R,change] with z get late step
    exact get (x z) (R z.1) (bound z.1 (x z) late step.1 step.2)
  obtain ⟨y,ey⟩ := choose_point e
  obtain ⟨i,ei⟩ := split_finite ey
  obtain ⟨c,ec⟩ := split_finite ei
  exact near_period hx (ec.mono fun _ u ↦ u.2) (ec.mono fun _ u ↦ u.1)

end Erdos197.Limits.Streams

end

/-! ## Rounded -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter

/-- Extend one progression to the whole word by a constant on each block. -/
def rep (q r x : ℕ) : ℕ := x - x%q + r

theorem rep_mod (q r x : ℕ) : rep q r x ≡ r [MOD q] := by
  rw [rep,show x-x%q = q*(x/q) by have := Nat.mod_add_div x q; omega,Nat.add_comm]
  exact Nat.add_mul_mod_self_left _ _ _

theorem rep_step {q : ℕ} (qp : 0 < q) (r x : ℕ) :
    rep q r (x+1) = rep q r x ∨ rep q r (x+1) = rep q r x + q := by
  have b := Nat.mod_lt x qp
  have eq : (x+1)%q = (x%q + 1)%q := (Nat.mod_add_mod _ _ _).symm
  by_cases e : x%q+1 = q
  · rw [e,Nat.mod_self] at eq
    right
    unfold rep
    have := Nat.mod_le x q
    omega
  rw [Nat.mod_eq_of_lt (by omega : x%q+1 < q)] at eq
  left
  unfold rep
  omega

variable {F : Ultrafilter Stage} (S : Streams F)

def word (q r : ℕ) (z : Stage) (x : ℕ) := (S.w z.1).color (rep q r x)
def VPer (v : Stage → ℕ → Bool) (f : Stage → ℕ) :=
  ∀ᶠ p in S.bulk, v p.1 (p.2+f p.1) = v p.1 p.2

theorem word_eq {q : ℕ} (qp : 0 < q) (r : ℕ) :
    ∀ᶠ p in S.bulk, S.word q r p.1 p.2 = (S.w p.1.1).color p.2 := by
  apply classwise qp (fun z x ↦ S.word q r z x = (S.w z.1).color x)
  intro i
  let d := fun _ : Stage ↦ (r : ℤ) - ((i%q : ℕ) : ℤ)
  have hd : Small F d := ⟨fun _ ↦ ((r : ℤ) - ((i%q : ℕ) : ℤ)).natAbs,Eventually.of_forall fun _ ↦ le_rfl⟩
  filter_upwards [S.period_small hd] with p hp
  intro eq
  have e : p.2 % q = i % q := eq
  have u : rep q r p.2 = slide d p.1 p.2 := by
    have b := Nat.mod_le p.2 q
    unfold rep slide d
    omega
  unfold word
  rwa [u]

theorem word_per {q : ℕ} (qp : 0 < q) (r : ℕ) {f : Stage → ℕ} {t : ℝ}
    (hf : S.Cut (fun z ↦ f z) t) (e : S.Per f) :
    S.VPer (S.word q r) f := by
  have after := hf.bulk_add (P := fun p ↦ S.word q r p.1 p.2 = (S.w p.1.1).color p.2)
    (S.word_eq qp r)
  filter_upwards [e,S.word_eq qp r,after] with p ep here later
  exact later.trans (ep.trans here.symm)

theorem word_twice {q : ℕ} (qp : 0 < q) (r : ℕ) :
    ∀ᶠ p in S.bulk, S.word q r p.1 (2*p.2) ≠ S.word q r p.1 p.2 := by
  have atTwo := bulk_double (S := S)
    (P := fun p ↦ S.word q r p.1 p.2 = (S.w p.1.1).color p.2) (S.word_eq qp r)
  filter_upwards [S.word_double,S.word_eq qp r,atTwo] with p hp here later
  intro eq
  exact hp (later.symm.trans (eq.trans here))

end Erdos197.Limits.Streams

end

/-! ## Oscillation -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology

variable {F : Ultrafilter Stage} (S : Streams F)

structure Osc where
  v : Stage → ℕ → Bool
  unit : S.VPer v (fun _ ↦ 1)
  double : ∀ᶠ p in S.bulk, v p.1 (2*p.2) ≠ v p.1 p.2
  changes : ∀ (x : Stage → ℕ) (t : ℝ), 0 < t → S.Cut (fun z ↦ x z) t →
    (∀ᶠ z in F, v z (x z) ≠ v z (x z+1)) → S.VPer v x

theorem oscillation : Nonempty (Osc S) := by
  let q := 2^5
  have qp : 0 < q := by decide
  obtain ⟨r,moves⟩ := S.changes 5 (by decide)
  have one : Early F (fun _ ↦ 1) := ⟨fun _ ↦ 1,Eventually.of_forall fun _ ↦ le_rfl⟩
  refine ⟨⟨S.word q r,S.word_per qp r (one.cut S) (S.per_small one),S.word_twice qp r,?_⟩⟩
  intro x t pt hx jump
  let y (z : Stage) := rep q r (x z)
  have sm : Small F (fun z ↦ (y z : ℤ) - x z) := by
    refine ⟨fun _ ↦ q+r,?_⟩
    filter_upwards with z
    have := Nat.mod_lt (x z) qp
    unfold y rep
    omega
  have hy := hx.small_change sm
  have change : ∀ᶠ z in F, y z ≡ r [MOD q] ∧
      (S.w z.1).color (y z) ≠ (S.w z.1).color (y z+q) := by
    filter_upwards [jump] with z ne
    refine ⟨rep_mod _ _ _,?_⟩
    unfold word at ne
    rcases rep_step qp r (x z) with u|u
    · exact False.elim (ne (congrArg _ u.symm))
    · rw [u] at ne
      exact ne
  exact S.word_per qp r hx ((moves y t pt hy change).remove_offset hx sm)

variable {S}
theorem cut_between {x : Stage → ℕ} {a b : ℝ} (p : 0 < a)
    (h : ∀ᶠ z in F, S.Inside a b z (x z)) :
    ∃ t : ℝ, 0 < t ∧ S.Cut (fun z ↦ x z) t := by
  let v (z) := (x z : ℝ) / S.M z
  have mem : Set.Icc a b ∈ F.map v := by
    change ∀ᶠ z in F, v z ∈ Set.Icc a b
    filter_upwards [S.positive,h] with z pos hz
    exact ⟨((lt_div_iff₀ pos).mpr hz.1).le,((div_lt_iff₀ pos).mpr hz.2).le⟩
  obtain ⟨t,ht,lim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ mem
  exact ⟨t,p.trans_le ht.1,lim⟩

end Erdos197.Limits.Streams

end

/-! ## End Box -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset

variable {F : Ultrafilter Stage} (S : Streams F)

def size (z : Stage) := ⌊S.M z⌋₊

theorem size_ge (k : ℕ) : ∀ᶠ z in F, k ≤ S.size z := by
  filter_upwards [S.large (fun _ ↦ k)] with z h
  exact Nat.le_floor h.le

theorem size_lower : ∀ᶠ z in F, S.M z < 2*(S.size z : ℝ) := by
  filter_upwards [S.size_ge 1] with z h
  have p : 1 ≤ (S.size z : ℝ) := by exact_mod_cast h
  have b : S.M z < (S.size z : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

theorem size_box {k : ℕ} (kp : 0 < k) :
    ∀ᶠ z in F, ∀ x ∈ Ico (S.size z/k) (8*S.size z),
      S.Inside (1/(4*k : ℝ)) 9 z x := by
  filter_upwards [S.positive,S.size_lower,S.size_ge k] with z p b kn
  intro x hx
  obtain ⟨l,r⟩ := mem_Ico.mp hx
  have q := Nat.div_add_mod (S.size z) k
  have m := Nat.mod_lt (S.size z) kp
  have mu := Nat.mul_le_mul_left k l
  have pr : 1 ≤ x := ((Nat.le_div_iff_mul_le kp).mpr (by simpa using kn : 1*k ≤ S.size z)).trans l
  have l' : (S.size z : ℝ) < 2*k*x := by
    have a := Nat.mul_le_mul_left k pr
    rw [Nat.mul_one] at a
    exact_mod_cast (show S.size z < 2*k*x by rw [Nat.mul_assoc]; omega)
  have kp' : 0 < (k : ℝ) := by exact_mod_cast kp
  unfold Inside edge
  constructor
  · rw [one_div,inv_mul_lt_iff₀ (by positivity : 0 < (4:ℝ)*k)]
    linarith
  have le : (S.size z : ℝ) ≤ S.M z := Nat.floor_le p.le
  have r' : (x : ℝ) < 8 * (S.size z : ℝ) := by exact_mod_cast r
  linarith

variable {S}
theorem Sparse.rate {E : Stage → Finset ℕ} (s : S.Sparse E) (k : ℕ) :
    ∀ᶠ z in F, k*(E z).card ≤ S.size z := by
  have t := Tendsto.const_mul (k : ℝ) s
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),S.positive,
    S.size_lower] with z hz p b
  unfold weight at hz
  rw [← mul_div_assoc,div_lt_iff₀ p] at hz
  exact_mod_cast (show (k : ℝ)*(E z).card ≤ S.size z by linarith)

theorem sparse_box {P : Stage → ℕ → Prop} (h : S.Usually P) {E : Stage → Finset ℕ}
    {k : ℕ} (kp : 0 < k)
    (sub : ∀ᶠ z in F, ∀ x ∈ E z, x ∈ Ico (S.size z/k) (8*S.size z) ∧ ¬P z x) :
    S.Sparse E := by
  have p : 0 < 1/(4*k : ℝ) := by positivity
  have le : 1 ≤ (k : ℝ) := by exact_mod_cast kp
  have lt : 1/(4*k : ℝ) < 9 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  apply (h _ _ p lt).mono
  filter_upwards [S.size_box kp,sub] with z ready data
  intro x hx
  obtain ⟨loc,no⟩ := data x hx
  have t := ready x loc
  exact mem_failures.mpr ⟨t.1,t.2,no⟩

end Erdos197.Limits.Streams

end

/-! ## To Ready -/

noncomputable section
namespace Erdos197.Limits.Streams
open Filter Topology Finset
open Erdos197.EndWord

variable {F : Ultrafilter Stage} {S : Streams F} (T : Osc S)

theorem Osc.period_rate {x : Stage → ℕ} (h : S.VPer T.v x) (m : ℕ) :
    ∀ᶠ z in F, m*errors (T.v z) (S.size z) (x z) ≤ S.size z := by
  have p : S.Usually (fun z n ↦ T.v z (n+x z) = T.v z n) := h
  apply Sparse.rate (E := fun z ↦ bad (T.v z) (S.size z) (8*S.size z) (x z))
  apply sparse_box p (k := 1) (by decide)
  filter_upwards with z
  intro n hn
  obtain ⟨l,u,ne⟩ := mem_bad.mp hn
  exact ⟨mem_Ico.mpr ⟨by simpa using l,u⟩,Ne.symm ne⟩

theorem Osc.uniform_rate {k : ℕ} (kp : 0 < k) (m : ℕ) :
    ∀ᶠ z in F, ∀ b, S.size z/k ≤ b → b < 8*S.size z → Change (T.v z) b →
      m*errors (T.v z) (S.size z) b ≤ S.size z := by
  by_contra! bad
  obtain ⟨x,hx⟩ := choose_point bad
  have box : ∀ᶠ z in F, S.Inside (1/(4*k : ℝ)) 9 z (x z) := by
    filter_upwards [S.size_box kp,hx] with z sub data
    exact sub _ (mem_Ico.mpr ⟨data.1,data.2.1⟩)
  obtain ⟨t,pt,cut⟩ := cut_between (by positivity) box
  have e := T.changes x t pt cut (hx.mono fun _ hz ↦ hz.2.2.1)
  obtain ⟨_,g,f⟩ := ((T.period_rate e m).and hx).exists
  exact f.2.2.2.not_ge g

theorem Osc.ready {k : ℕ} (kp : 0 < k) :
    ∀ᶠ z in F, Ready (T.v z) (S.size z) k := by
  have p : S.Usually (fun z x ↦ T.v z (2*x) ≠ T.v z x) := T.double
  have a : S.Sparse (fun z ↦ anti (T.v z) (S.size z/k) (8*S.size z)) := by
    apply sparse_box p kp
    filter_upwards with z
    intro x hx
    obtain ⟨l,u,eq⟩ := mem_anti.mp hx
    exact ⟨mem_Ico.mpr ⟨l,u⟩,fun ne ↦ ne eq.symm⟩
  filter_upwards [S.size_ge k,T.period_rate T.unit (k*k),a.rate (k*k),
    T.uniform_rate kp (k*k)] with z r b e f
  exact ⟨r,b,e,f⟩

end Erdos197.Limits.Streams

end

/-! ## No Streams -/

section
namespace Erdos197.EndWord

theorem no_ready {v : Word} {N : ℕ} (r : Ready v N scaleBound) : False := by
  obtain ⟨z,h,hz,pp,np,hn,short,big,sm⟩ := r.strong_peak
  apply conflict hz precision_pos pp np hn short big sm
  intro b l u c
  have e := r.allowed_error b l u c
  unfold precision
  linarith

end Erdos197.EndWord

namespace Erdos197.Limits
open Filter EndWord

theorem no_streams {F : Ultrafilter (ℕ × ℕ)} (S : Streams F) : False := by
  obtain ⟨T⟩ := S.oscillation
  have k : 0 < scaleBound := lt_of_lt_of_le (by decide) scaleBound_large
  obtain ⟨_,r⟩ := (T.ready k).exists
  exact no_ready r

end Erdos197.Limits

end
