import CompactModel
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Piecewise

/-! ## Transform -/

noncomputable section
namespace Erdos197.Limits
open Finset ZMod
open scoped ComplexConjugate

theorem tone_pow (x : ℝ) (j : ℕ) : tone ((j : ℝ)*x) = tone x ^ j := by
  induction j with
  | zero => simp [tone]
  | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,tone_add,ih,pow_succ]

theorem grid_char {M : ℕ} [NeZero M] (t : ZMod M) (j : ℕ) :
    stdAddChar (-((j : ZMod M)*t)) = conj (tone ((j : ℝ)*(t.val / (M : ℝ)))) := by
  rw [AddChar.map_neg_eq_conj,tone_pow,← tone_zmod]
  congr 1
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,AddChar.map_add_eq_mul,ih,pow_succ]

def transform (m : ℕ) (F : ℕ → ℂ) (θ : ℝ) :=
  ∑ j ∈ range m, conj (tone ((j : ℝ)*θ)) * F j

theorem transform_eq {M : ℕ} [NeZero M] (F : ℕ → ℂ) (t : ZMod M) :
    dft (fun x : ZMod M ↦ F x.val) t = transform M F (t.val / (M : ℝ)) := by
  rw [dft_apply,transform]
  symm
  refine sum_bij (fun j _ ↦ (j : ZMod M)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro j hj k hk e
    have a := congrArg ZMod.val e
    rwa [val_natCast_of_lt (mem_range.mp hj),val_natCast_of_lt (mem_range.mp hk)] at a
  · intro x _
    exact ⟨x.val,mem_range.mpr x.val_lt,natCast_zmod_val x⟩
  · intro j hj
    rw [smul_eq_mul,grid_char,val_natCast_of_lt (mem_range.mp hj)]

theorem transform_cut {m k : ℕ} (F : ℕ → ℂ) (θ : ℝ) (le : k ≤ m)
    (off : ∀ j, k ≤ j → F j = 0) :
    transform m F θ = transform k F θ := by
  symm
  apply sum_subset (range_mono le)
  intro j _ h
  rw [off j (le_of_not_gt (mt mem_range.mpr h)),mul_zero]

end Erdos197.Limits

end

/-! ## Profiles -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology Finset

/-- A continuous function between zero and one, vanishing outside
a fixed open time interval. -/
structure Profile (K : Type) [TopologicalSpace K] (D : ℕ) where
  fn : C(ℝ × K, ℝ)
  bounds : ∀ x, 0 ≤ fn x ∧ fn x ≤ 1
  off : ∀ x, x.1 ∉ Set.Ioo (0 : ℝ) D → fn x = 0

namespace Profile
variable {K : Type} [TopologicalSpace K] {D : ℕ} (P : Profile K D)

def cfn : C(ℝ × K, ℂ) := ⟨fun x ↦ (P.fn x : ℂ),Complex.continuous_ofReal.comp P.fn.continuous⟩

theorem norm_le (x : ℝ × K) : ‖P.cfn x‖ ≤ 1 := by
  change ‖(P.fn x : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.bounds x).1]
  exact (P.bounds x).2

theorem outside (x : ℝ × K) (h : x.1 ∉ Set.Ioo (0 : ℝ) D) : P.cfn x = 0 := by
  change (P.fn x : ℂ) = 0
  rw [P.off _ h,Complex.ofReal_zero]

theorem compact [CompactSpace K] [T2Space K] : HasCompactSupport P.fn := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (0 : ℝ)) (b := (D : ℝ))).prod (isCompact_univ : IsCompact (Set.univ : Set K)))
  intro x hx
  have t : x.1 ∈ Set.Ioo (0 : ℝ) D := by
    by_contra h
    exact hx (P.off _ h)
  exact ⟨⟨t.1.le,t.2.le⟩,Set.mem_univ _⟩

end Profile

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f) {D : ℕ}
  (P : Profile (Fiber S.phase) D)

def sampled (n : ℕ) (j : ZMod (grid D n)) : ℂ := P.cfn (S.location n j.val)

theorem sampled_off (n j : ℕ) (hn : 0 < (n : ℝ)) (out : D*n ≤ j) :
    P.cfn (S.location n j) = 0 := by
  apply P.outside
  intro h
  have e := h.2
  rw [S.location_time,Int.cast_natCast,div_lt_iff₀ hn] at e
  exact (not_lt_of_ge (by exact_mod_cast out : (D : ℝ)*n ≤ j)) e

theorem sampled_transform (n : ℕ) (hn : 0 < (n : ℝ)) (t : ZMod (grid D n)) :
    ZMod.dft (S.sampled P n) t = transform (D*n) (fun j ↦ P.cfn (S.location n j))
      ((t.val : ℝ)/(grid D n : ℝ)) := by
  change ZMod.dft (fun x ↦ (fun j : ℕ ↦ P.cfn (S.location n j)) x.val) t = _
  refine (transform_eq (fun j : ℕ ↦ P.cfn (S.location n j)) t).trans ?_
  exact transform_cut _ _ (by unfold grid; omega) (fun j ↦ S.sampled_off P n j hn)

end Spectrum
end Erdos197.Limits

end

/-! ## Open Bound -/

noncomputable section
namespace Erdos197.Limits.Sampled
open Filter MeasureTheory Topology CompactlySupported CompactlySupportedContinuousMap Finset
open scoped Classical

variable {X : Type} [TopologicalSpace X] {U : Ultrafilter ℕ} (S : Sampled X)

def visit (n : ℕ) (V : Set X) : Finset ℕ :=
  (range (n*n)).filter fun j ↦ S.sample n j ∈ V

theorem sumAt_le_visit (n : ℕ) {V : Set X} {F : C_c(X, ℝ)}
    (sub : tsupport F ⊆ V) (le : ∀ x, F x ≤ 1) :
    S.sumAt n F ≤ ((S.visit n V).card : ℝ) / n := by
  unfold sumAt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e : ∑ _j ∈ S.visit n V, (1 : ℝ) = ((S.visit n V).card : ℝ) := by simp
  rw [← e,visit,sum_filter]
  apply sum_le_sum
  intro j _
  split
  · apply le
  · rename_i h
    exact le_of_eq (image_eq_zero_of_notMem_tsupport (mt (@sub _) h))

theorem visit_le_sumAt (n : ℕ) {K : Set X} {F : C_c(X, ℝ)}
    (one : ∀ x ∈ K, F x = 1) (pos : ∀ x, 0 ≤ F x) :
    ((S.visit n K).card : ℝ) / n ≤ S.sumAt n F := by
  unfold sumAt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e : ∑ _j ∈ S.visit n K, (1 : ℝ) = ((S.visit n K).card : ℝ) := by simp
  rw [← e,visit,sum_filter]
  apply sum_le_sum
  intro j _
  split
  · rename_i h
    exact (one _ h).symm.le
  · apply pos

variable [T2Space X] [LocallyCompactSpace X]

theorem bump {K V : Set X} (hk : IsCompact K) (hv : IsOpen V) (sub : K ⊆ V) :
    ∃ F : C_c(X, ℝ), (∀ x ∈ K, F x = 1) ∧ tsupport F ⊆ V ∧
      ∀ x, 0 ≤ F x ∧ F x ≤ 1 := by
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hk hv sub
  exact ⟨⟨f, hasCompactSupport_def.mpr hf2⟩, fun _ h ↦ hf1 h, hf3⟩

variable [MeasurableSpace X] [BorelSpace X]

theorem open_bound (hu : Diverges U) {V : Set X} (hv : IsOpen V) {C : ℝ}
    (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), ((S.visit n V).card : ℝ)/n ≤ C+ε) :
    S.law hu V ≤ ENNReal.ofReal C := by
  rw [hv.measure_eq_iSup_isCompact (S.law hu)]
  refine iSup_le fun K ↦ iSup_le fun sub ↦ iSup_le fun hk ↦ ?_
  obtain ⟨F,one,inc,hF⟩ := bump hk hv sub
  refine (RealRMK.rieszMeasure_le_of_eq_one (S.functional hu) (f := F)
    (fun x ↦ (hF x).1) hk one).trans (ENNReal.ofReal_le_ofReal ?_)
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto (S.has_limit hu F).choose_spec
  filter_upwards [b ε he] with n hn
  exact (S.sumAt_le_visit n inc (fun x ↦ (hF x).2)).trans hn

end Erdos197.Limits.Sampled

end

/-! ## Approximate -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

theorem clip_error {x y c : ℝ} (hx : 0 ≤ x) (hc : x ≤ c) :
    ‖x - min (max y 0) c‖ ≤ ‖x-y‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total y 0 with l | r
  · rw [max_eq_right l,min_eq_left (hx.trans hc),sub_zero,abs_of_nonneg hx]
    exact (show x ≤ x-y by linarith).trans (le_abs_self _)
  rw [max_eq_left r]
  rcases le_total y c with a | b
  · rw [min_eq_left a]
  rw [min_eq_right b,abs_of_nonpos (sub_nonpos.mpr hc),
    abs_of_nonpos (sub_nonpos.mpr (hc.trans b))]
  linarith

namespace Test
variable {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (T : Test) (κ : Kernel (ℝ × K) Label) [IsMarkovKernel κ]

omit [SecondCountableTopology K] [BorelSpace K] [IsMarkovKernel κ] in
theorem prob_compact : HasCompactSupport (T.prob κ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (T.start : ℝ)) (b := (T.stop : ℝ))).prod
      (isCompact_univ : IsCompact (Set.univ : Set K)))
  intro x hx
  have h : x.1 ∈ Set.Ioo (T.start : ℝ) T.stop := by
    by_contra ne
    exact hx (T.prob_off κ ne)
  exact ⟨⟨h.1.le,h.2.le⟩,Set.mem_univ _⟩

variable (ν : Measure (ℝ × K)) [IsFiniteMeasureOnCompacts ν]

theorem prob_integrable : Integrable (T.prob κ) ν := by
  apply memLp_one_iff_integrable.mp
  apply (T.prob_compact κ).memLp_of_bound (T.prob_measurable κ).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (T.prob_bounds κ x).1]
  exact (T.prob_bounds κ x).2

theorem approximate [ν.WeaklyRegular] {D : ℕ}
    (start : 0 < (T.start : ℝ)) (bound : (T.stop : ℝ) < D) {ε : ℝ} (ep : 0 < ε) :
    ∃ P : Profile K D, (∫ x, ‖T.prob κ x - P.fn x‖ ∂ν) ≤ ε := by
  have intA := T.prob_integrable κ ν
  obtain ⟨G,close,intG⟩ := intA.exists_boundedContinuous_integral_sub_le ep
  let J := Set.Icc (T.start : ℝ) T.stop
  let I := Set.Ioo (0 : ℝ) D
  have sub : J ⊆ I := fun _ h ↦ ⟨start.trans_le h.1,h.2.trans_lt bound⟩
  obtain ⟨c,one,supp,hc⟩ := Sampled.bump (show IsCompact J from isCompact_Icc)
    (show IsOpen I from isOpen_Ioo) sub
  let F : C(ℝ × K, ℝ) := ⟨fun x ↦ min (max (G x) 0) (c x.1),
    (G.continuous.max continuous_const).min (c.continuous.comp continuous_fst)⟩
  have bd (x : ℝ × K) : 0 ≤ F x ∧ F x ≤ 1 :=
    ⟨le_min (le_max_right _ _) (hc _).1,(min_le_right _ _).trans (hc _).2⟩
  have off (x : ℝ × K) (h : x.1 ∉ I) : F x = 0 := by
    have e : c x.1 = 0 := image_eq_zero_of_notMem_tsupport (mt (@supp _) h)
    exact le_antisymm ((min_le_right _ _).trans e.le) (bd x).1
  let P : Profile K D := ⟨F,bd,off⟩
  refine ⟨P,?_⟩
  have intF : Integrable F ν := F.continuous.integrable_of_hasCompactSupport P.compact
  refine (integral_mono (intA.sub intF).norm (intA.sub intG).norm ?_).trans close
  intro x
  apply clip_error (T.prob_bounds κ x).1
  by_cases h : x.1 ∈ Set.Ioo (T.start : ℝ) T.stop
  · rw [one _ ⟨h.1.le,h.2.le⟩]
    exact (T.prob_bounds κ x).2
  rw [T.prob_off κ h]
  exact (hc _).1

end Test
end Erdos197.Limits

end

/-! ## Multiplier -/

section
namespace Erdos197.Limits
open Filter MeasureTheory

theorem uniform_choice {X : ℕ → Type} [∀ n, Nonempty (X n)]
    {l : Filter ℕ} {P : ∀ n, X n → Prop}
    (h : ∀ t : ∀ n, X n, ∀ᶠ n in l, P n (t n)) :
    ∀ᶠ n in l, ∀ x, P n x := by
  classical
  let t (n : ℕ) : X n := if hn : ∃ x, ¬ P n x then hn.choose else Classical.arbitrary _
  filter_upwards [h t] with n hn
  by_contra! bad
  have ne : ¬ P n (t n) := by
    rw [show t n = bad.choose by simp [t,bad]]
    exact bad.choose_spec
  exact ne hn

theorem integral_multiplier {X : Type} [MeasurableSpace X] {ν : Measure X}
    {A B : X → ℝ} (ha : Integrable A ν) (hb : Integrable B ν)
    {F : X → ℂ} (hf : AEStronglyMeasurable F ν) (bd : ∀ x, ‖F x‖ ≤ 1) :
    ‖(∫ x, (A x : ℂ)*F x ∂ν) - ∫ x, (B x : ℂ)*F x ∂ν‖ ≤
      ∫ x, ‖A x - B x‖ ∂ν := by
  have intA : Integrable (fun x ↦ (A x : ℂ)*F x) ν :=
    ha.ofReal.mul_bdd hf (Eventually.of_forall bd)
  have intB : Integrable (fun x ↦ (B x : ℂ)*F x) ν :=
    hb.ofReal.mul_bdd hf (Eventually.of_forall bd)
  rw [← integral_sub intA intB]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (intA.sub intB).norm (ha.sub hb).norm
  intro x
  change ‖(A x : ℂ)*F x - (B x : ℂ)*F x‖ ≤ ‖A x-B x‖
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (bd x)

end Erdos197.Limits

end

/-! ## Probe -/

noncomputable section
namespace Erdos197.Limits
open Filter Topology
open scoped ComplexConjugate

theorem tone_continuous : Continuous tone := by
  unfold tone
  fun_prop

theorem melody_norm (x : UnitAddCircle) : ‖melody x‖ = 1 := by
  exact Circle.norm_coe (AddCircle.toCircle x)

theorem tone_neg (x : ℝ) : tone (-x) = conj (tone x) := by
  rw [← melody_coe,← melody_coe,AddCircle.coe_neg]
  change (AddCircle.toCircle (-(x : UnitAddCircle)) : ℂ) = _
  rw [AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
  rfl

theorem tone_gap (x y : ℝ) : ‖tone x - tone y‖ = ‖tone (x-y) - 1‖ := by
  calc
    _ = ‖(tone (x-y) - 1) * tone y‖ := by rw [sub_mul,← tone_add,sub_add_cancel,one_mul]
    _ = _ := by rw [norm_mul,tone_norm,mul_one]

variable {H : Type} [AddCommGroup H]

def probe (a : ℚ) (g : H) (b : ℝ) (x : ℝ × Fiber H) : ℂ :=
  conj (harmonic a g x.2 * tone (x.1*b))

theorem probe_continuous (a : ℚ) (g : H) (b : ℝ) : Continuous (probe a g b) := by
  unfold probe
  exact (((harmonic_continuous a g).comp continuous_snd).mul
    (tone_continuous.comp (continuous_fst.mul continuous_const))).star

theorem probe_norm (a : ℚ) (g : H) (b : ℝ) (x : ℝ × Fiber H) :
    ‖probe a g b x‖ = 1 := by
  rw [probe,Complex.norm_conj,norm_mul,tone_norm,harmonic,melody_norm,mul_one]

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)

theorem probe_loc (a : ℚ) (g : S.phase) (b : ℝ) (n j : ℕ) :
    probe a g b (S.location n j) =
      conj (tone ((j : ℝ)*(g.val n+a)+(j : ℝ)/n*b)) := by
  rw [probe,← S.orbit_eq,S.wave_orbit,← tone_pow,← tone_add,S.location_time,
    Int.cast_natCast]

theorem probe_close (hu : Diverges U) (D : ℕ) (θ : Freq)
    (a : ℚ) (g : S.phase) (b : ℝ)
    (cv : Tendsto (fun n : ℕ ↦ (n : ℝ)*(θ n-g.val n-a)) (U : Filter ℕ) (𝓝 b))
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ (n : ℕ) in U, ∀ j < D*n,
      ‖conj (tone ((j : ℝ)*θ n)) - probe a g b (S.location n j)‖ ≤ ε := by
  obtain ⟨δ,dp,hδ⟩ := Metric.continuous_iff.mp tone_continuous 0 ε pos
  filter_upwards [hu 0, Metric.tendsto_nhds.mp cv (δ/((D : ℝ)+1)) (by positivity)]
    with n hn h
  intro j hj
  rw [S.probe_loc,← map_sub,Complex.norm_conj,tone_gap]
  rw [Real.dist_eq] at h
  let r := (n : ℝ)*(θ n-g.val n-a)-b
  have e : (j : ℝ)*θ n - (j*(g.val n+a)+(j : ℝ)/n*b) = (j : ℝ)/n*r := by
    unfold r
    field_simp
    ring
  rw [e]
  have le : (j : ℝ)/n ≤ D := (div_le_iff₀ hn).mpr (by exact_mod_cast hj.le)
  have hsmall : dist ((j : ℝ)/n*r) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ j/(n : ℝ))]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le.trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg r))
        ((lt_div_iff₀' (by positivity : (0 : ℝ) < D+1)).mp h)
  have close := hδ _ hsmall
  rw [dist_eq_norm,show tone 0 = 1 by simp [tone]] at close
  exact close.le

end Spectrum
end Erdos197.Limits

end

/-! ## Off Grid -/

noncomputable section
namespace Erdos197.Limits
open Filter Finset
open scoped ComplexConjugate

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq}

namespace Spectrum
variable (S : Spectrum U ι f) (θ : Freq)

/-- Frequencies not represented even after allowing a rational offset
and an error of order 1/n. -/
def outside : Prop := ∀ g : S.phase, θ - g.val ∉ slow U

theorem outside_far (out : S.outside θ) (g : S.phase) (a : ℚ) (k : ℤ) (C : ℝ) :
    ∀ᶠ (n : ℕ) in U, C < |(n : ℝ) * ((g.val n + a - θ n) - k)| := by
  apply Ultrafilter.frequently_iff_eventually.mp
  intro bad
  apply out g
  refine ⟨a-(k : ℚ),C,?_⟩
  filter_upwards [bad] with n hn
  rw [Pi.sub_apply,Rat.cast_sub,Rat.cast_intCast,
    show θ n - g.val n - ((a : ℝ)-k) = -(g.val n + a - θ n - k) by ring,
    mul_neg,abs_neg]
  exact le_of_not_gt hn

theorem outside_escape (hu : Diverges U) (hθ : θ ∈ boundedFreq) (out : S.outside θ)
    (g : S.phase) (a : ℚ) (C : ℝ) :
    ∀ᶠ (n : ℕ) in U, ∀ k : ℤ, C < |(n : ℝ)*((g.val n + a - θ n) - k)| := by
  obtain ⟨B,hB⟩ := S.bounded g.property
  obtain ⟨D,hD⟩ := hθ
  obtain ⟨M,hM⟩ := exists_nat_gt (C+B+|(a : ℝ)|+D)
  let I := Icc (-(M : ℤ)) (M : ℤ)
  have all (k : I) := S.outside_far θ out g a k.val C
  filter_upwards [eventually_all.mpr all,hu 1] with n hn big
  intro k
  by_cases mem : k ∈ I
  · exact hn ⟨k,mem⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left (abs_nonneg _) big.le)
  have low : (M : ℝ) < |(k : ℝ)| := by
    rw [lt_abs]
    have mm : (M : ℤ) < k ∨ k < -(M : ℤ) := by
      rw [show I = Icc (-(M : ℤ)) (M : ℤ) from rfl,mem_Icc] at mem
      omega
    exact_mod_cast (by omega : (M : ℤ) < k ∨ (M : ℤ) < -k)
  have tri := abs_sub_abs_le_abs_sub (k : ℝ) (g.val n+a-θ n)
  rw [abs_sub_comm (k : ℝ) (g.val n+a-θ n)] at tri
  linarith [abs_add_le (g.val n) (a : ℝ),abs_sub (g.val n+(a : ℝ)) (θ n),hB n,hD n]

theorem outside_cancel (hu : Diverges U) (hθ : θ ∈ boundedFreq) (out : S.outside θ)
    (g : S.phase) (a : ℚ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ (n : ℕ) in U, ∀ l m : ℕ,
      ‖∑ j ∈ range m, tone (g.val n+a-θ n) ^ (l+j)‖ ≤ ε*n := by
  filter_upwards [S.outside_escape θ hu hθ out g a (2/ε)] with n hn
  intro l m
  let x := g.val n+(a : ℝ)-θ n
  have h : 2/ε < |(n : ℝ) * (x-round x)| := hn (round x)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have low : |x - round x| ≤ ‖tone x-1‖ := by
    linarith [tone_lower x,abs_nonneg (x-round x)]
  have large := (div_lt_iff₀' pos).mp (h.trans_le (mul_le_mul_of_nonneg_left low nn))
  by_contra! bad
  change ε*n < ‖∑ j ∈ range m, tone x ^ (l+j)‖ at bad
  have err := mul_le_mul_of_nonneg_right bad.le (norm_nonneg (tone x-1))
  linarith [tone_sum_bound x l m]

end Spectrum
end Erdos197.Limits

end

/-! ## Twist -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open Filter Topology Finset
open scoped ComplexConjugate

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f) (θ : Freq)

def twisted (n j : ℕ) : Fiber S.phase × UnitAddCircle :=
  (S.orbit n j, ((j : ℝ)*θ n : ℝ))

theorem twist_atom (hu : Diverges U) (hθ : θ ∈ boundedFreq) (out : S.outside θ)
    (a : ℚ) (g : S.phase) :
    AveragesTo U (S.twisted θ) (fun x ↦ harmonic a g x.1 * conj (melody x.2)) 0 := by
  intro B ε ep
  filter_upwards [S.outside_cancel θ hu hθ out g a ep] with n hn
  intro l m _
  have eq (j : ℕ) : harmonic a g (S.twisted θ n j).1 * conj (melody (S.twisted θ n j).2) =
      tone (g.val n+a-θ n) ^ j := by
    change harmonic a g (S.orbit n j) * conj (melody (((j : ℝ)*θ n : ℝ) : UnitAddCircle)) = _
    rw [S.wave_orbit,melody_coe,← tone_neg,← tone_pow,← tone_add,← tone_pow]
    congr 1
    ring
  simp only [eq,sub_zero]
  exact hn l m

theorem twist_uniform (hu : Diverges U) (hθ : θ ∈ boundedFreq) (out : S.outside θ)
    (F : C(Fiber S.phase, ℂ)) :
    AveragesTo U (S.twisted θ) (fun x ↦ F x.1 * conj (melody x.2)) 0 := by
  have poly (P : C(Fiber S.phase, ℂ)) (h : Trig P) :
      AveragesTo U (S.twisted θ) (fun x ↦ P x.1 * conj (melody x.2)) 0 := by
    induction h with
    | atom a g => exact S.twist_atom θ hu hθ out a g
    | @plus P Q _ _ h k =>
      simp only [ContinuousMap.add_apply,add_mul]
      simpa only [zero_add] using h.add k
    | @scale z P _ h =>
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
      simpa only [mul_zero] using h.scale z
  apply AveragesTo.approx
  intro δ dp
  obtain ⟨P,hP,near⟩ := Metric.mem_closure_iff.mp (trig_dense F) δ dp
  refine ⟨_,0,poly P hP,?_,by simpa using dp.le⟩
  intro x
  rw [← sub_mul,norm_mul,Complex.norm_conj,melody_norm,mul_one]
  rw [dist_eq_norm] at near
  exact ((F-P).norm_coe_le_norm x.1).trans near.le

/-- Off the captured spectrum the Fourier transform of a continuous
sampled function vanishes after normalization. -/
theorem twist_limit (hu : Diverges U) (hθ : θ ∈ boundedFreq) (out : S.outside θ)
    (D : ℕ) (F : C(S.Axis, ℂ)) :
    Tendsto (fun n : ℕ ↦ transform (D*n) (fun j ↦ F (S.location n j)) (θ n) / (n : ℂ))
      (U : Filter ℕ) (𝓝 0) := by
  let G : C(ℝ, C(Fiber S.phase, ℂ)) := F.curry
  let H := fun (t : ℝ) (x : Fiber S.phase × UnitAddCircle) ↦ G t x.1 * conj (melody x.2)
  have avg (t : ℝ) : AveragesTo U (S.twisted θ) (H t) 0 := S.twist_uniform θ hu hθ out (G t)
  have osc (ε : ℝ) (ep : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ t s : ℝ, 0 ≤ t → t ≤ s → s ≤ D → s-t < 2*δ →
        (∀ x, ‖H t x - H s x‖ ≤ ε) ∧ ‖(0 : ℂ)-0‖ ≤ ε := by
    have uni : UniformContinuousOn G (Set.Icc 0 D) :=
      isCompact_Icc.uniformContinuousOn_of_continuous G.continuous.continuousOn
    obtain ⟨δ,dp,near⟩ := Metric.uniformContinuousOn_iff.mp uni ε ep
    refine ⟨δ/2,by positivity,?_⟩
    intro t s ht ts sb d
    have small : dist t s < δ := by
      rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ts)]
      linarith
    have e := near t ⟨ht,ts.trans sb⟩ s ⟨ht.trans ts,sb⟩ small
    rw [dist_eq_norm] at e
    refine ⟨fun x ↦ ?_, by simpa using ep.le⟩
    unfold H
    rw [← sub_mul,norm_mul,Complex.norm_conj,melody_norm,mul_one]
    exact ((G t - G s).norm_coe_le_norm x.1).trans e.le
  have h := time_average (A := fun _ ↦ 0) (F := H) hu avg continuous_const
    (le_refl (0 : ℝ)) (Nat.cast_nonneg D) osc
  rw [intervalIntegral.integral_zero] at h
  apply h.congr
  intro n
  rw [scan,cut,cut,zero_mul,Nat.floor_zero,← Nat.cast_mul,Nat.floor_natCast,
    Nat.Ico_zero_eq_range,transform]
  congr 1
  apply sum_congr rfl
  intro j _
  change F ((j : ℝ)/n,S.orbit n j) * conj (melody (((j : ℝ)*θ n : ℝ) : UnitAddCircle)) = _
  rw [melody_coe,mul_comm,S.orbit_eq]
  have e : ((j : ℝ)/n,(S.location n j).2) = S.location n j :=
    Prod.ext (by rw [S.location_time,Int.cast_natCast]) rfl
  rw [e]

end Erdos197.Limits.Spectrum

end

/-! ## No Atoms -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)

def band (B : ℕ) (c : Bool) (l r : ℝ) : Set (S.Axis × Label) :=
  {z | z.1.1 < B ∧ z.2.1 = c ∧ l < z.2.2.val ∧ z.2.2.val < r}

theorem band_open (B : ℕ) (c : Bool) (l r : ℝ) : IsOpen (S.band B c l r) := by
  have rank : Continuous (fun z : S.Axis × Label ↦ z.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have col : IsOpen {z : S.Axis × Label | z.2.1 = c} :=
    (isOpen_discrete ({c} : Set Bool)).preimage (continuous_fst.comp continuous_snd)
  exact (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const).inter
    (col.inter ((isOpen_lt continuous_const rank).inter (isOpen_lt rank continuous_const)))

variable [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
  (w : Avoiding) (hu : Diverges U)

theorem band_bound (B : ℕ) (c : Bool) {l r : ℝ} (le : l ≤ r) :
    S.joint w hu (S.band B c l r) ≤ ENNReal.ofReal (((B : ℝ)+1)^2 * (r-l)) := by
  let _ : Countable S.phase := S.small
  apply (S.base.mark (label w)).open_bound hu (S.band_open B c l r)
  intro ε ep
  filter_upwards [hu 0,hu (((B : ℝ)+1)^2 / ε)] with n pos big
  have hn : 0 < n := by exact_mod_cast pos
  refine (score_count (w := w) (c := c) hn le B _ ?_).trans ?_
  · intro j hj
    have mem := (Finset.mem_filter.mp hj).2
    change (S.location n j).1 < B ∧ w.color j = c ∧ l < (label w n j).2.val ∧
      (label w n j).2.val < r at mem
    rw [S.location_time,Int.cast_natCast,div_lt_iff₀ pos,label_pos w hn] at mem
    exact ⟨by exact_mod_cast mem.1, mem.2.1,mem.2.2.1.le,mem.2.2.2.le⟩
  · rw [mul_add,mul_one_div]
    exact add_le_add_right ((div_le_iff₀ pos).mpr (by
      rw [mul_comm]
      exact ((div_lt_iff₀ ep).mp big).le)) _

theorem band_null (B : ℕ) (c : Bool) (u : ℝ) :
    S.joint w hu {z | z.1.1 < B ∧ z.2.1 = c ∧ z.2.2.val = u} = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply ENNReal.le_of_forall_pos_le_add
  intro ε he _
  rw [zero_add]
  let δ := (ε : ℝ)/(2*((B : ℝ)+1)^2)
  have dp : 0 < δ := by unfold δ; positivity
  have sub : {z : S.Axis × Label | z.1.1 < B ∧ z.2.1 = c ∧ z.2.2.val = u} ⊆
      S.band B c (u-δ) (u+δ) := by
    rintro z ⟨t,co,h⟩
    exact ⟨t,co,by linarith,by linarith⟩
  refine (measure_mono sub).trans ((S.band_bound w hu B c (by linarith : u-δ ≤ u+δ)).trans ?_)
  have eq : ((B : ℝ)+1)^2 * (u+δ-(u-δ)) = ε := by
    unfold δ
    field_simp
    ring
  rw [eq,ENNReal.ofReal_coe_nnreal]

theorem rank_null (u : ℝ) : S.joint w hu {z | z.2.2.val = u} = 0 := by
  refine measure_mono_null (t := ⋃ (B : ℕ) (c : Bool),
    {z : S.Axis × Label | z.1.1 < B ∧ z.2.1 = c ∧ z.2.2.val = u}) ?_
    (measure_iUnion_null fun B ↦ measure_iUnion_null fun c ↦ S.band_null w hu B c u)
  intro z hz
  obtain ⟨B,hB⟩ := exists_nat_gt z.1.1
  exact Set.mem_iUnion.mpr ⟨B,Set.mem_iUnion.mpr ⟨z.2.1,hB,rfl,hz⟩⟩

end Erdos197.Limits.Spectrum

end

/-! ## Shield -/

noncomputable section
namespace Erdos197.Limits.Sampled
open Filter MeasureTheory Topology CompactlySupported Finset
open scoped Classical

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {U : Ultrafilter ℕ} (S : Sampled X)

/-- Around a compact null set one can taper off the tests at arbitrarily
small cost, both for the limiting measure and eventually for the samples. -/
theorem shield (hu : Diverges U) {K : Set X} (hk : IsCompact K)
    (null : S.law hu K = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ G : C_c(X, ℝ), (∀ x ∈ K, G x = 1) ∧ (∀ x, 0 ≤ G x) ∧
      (∫ x, G x ∂S.law hu) ≤ ε := by
  obtain ⟨V,sub,hv,b⟩ := K.exists_isOpen_le_add (S.law hu) (ENNReal.ofReal_pos.mpr he).ne'
  rw [null,zero_add] at b
  obtain ⟨G,one,inc,hG⟩ := bump hk hv sub
  refine ⟨G,one,fun x ↦ (hG x).1,?_⟩
  rw [law,RealRMK.integral_rieszMeasure]
  apply (ENNReal.ofReal_le_ofReal_iff he.le).mp
  exact (RealRMK.le_rieszMeasure_tsupport_subset (S.functional hu) hG inc).trans b

omit [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] in
theorem taper {V : Set X} (hk : IsCompact (closure V)) (F : X → ℝ)
    (hf : Continuous F) (bd : ∀ x, |F x| ≤ 1) (G : C_c(X, ℝ))
    (one : ∀ x ∈ frontier V, G x = 1) (pos : ∀ x, 0 ≤ G x) :
    ∃ H : C_c(X, ℝ), ∀ x, |V.indicator F x - H x| ≤ G x := by
  let f := fun x ↦ F x * (1-G x)
  let h := V.piecewise f (fun _ ↦ 0)
  have cont : Continuous h := by
    apply Continuous.piecewise _ (hf.mul (continuous_const.sub G.continuous)) continuous_const
    intro x hx
    simp [one x hx]
  have supp : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro x hx
    apply subset_closure
    by_contra ne
    exact hx (by simp [h,ne])
  refine ⟨⟨⟨h,cont⟩,supp⟩,fun x ↦ ?_⟩
  change |V.indicator F x - h x| ≤ G x
  by_cases mem : x ∈ V
  · simp [h,mem,f]
    rw [show F x - F x * (1-G x) = F x * G x by ring,abs_mul,abs_of_nonneg (pos x)]
    exact mul_le_of_le_one_left (pos x) (bd x)
  · simpa [h,mem] using pos x

end Erdos197.Limits.Sampled

end

/-! ## Indicator Limit -/

noncomputable section
namespace Erdos197.Limits.Sampled
open Filter MeasureTheory Topology CompactlySupported Finset

variable {X : Type} [TopologicalSpace X] (S : Sampled X)

def average (n : ℕ) (F : X → ℝ) : ℝ :=
  (∑ j ∈ range (n*n), F (S.sample n j)) / n

theorem average_error (n : ℕ) (F : X → ℝ) (H G : C_c(X, ℝ))
    (h : ∀ x, |F x - H x| ≤ G x) :
    |S.average n F - S.sumAt n H| ≤ S.sumAt n G := by
  unfold average sumAt
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ h _)

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {U : Ultrafilter ℕ}

theorem indicator_limit (hu : Diverges U) {V : Set X} (mv : MeasurableSet V)
    (hk : IsCompact (closure V)) (null : S.law hu (frontier V) = 0)
    (F : X → ℝ) (hf : Continuous F) (bd : ∀ x, |F x| ≤ 1) :
    Tendsto (fun n ↦ S.average n (V.indicator F)) (U : Filter ℕ)
      (𝓝 (∫ x in V, F x ∂S.law hu)) := by
  rw [← integral_indicator mv]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have compact : IsCompact (frontier V) := hk.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨G,one,pos,small⟩ := S.shield hu compact null (by positivity : 0 < ε/5)
  obtain ⟨H,h⟩ := taper hk F hf bd G one pos
  have intF : Integrable (V.indicator F) (S.law hu) :=
    (integrable_indicator_iff mv).mpr ((hf.continuousOn.integrableOn_compact hk).mono_set subset_closure)
  have intH : Integrable H (S.law hu) :=
    H.continuous.integrable_of_hasCompactSupport H.hasCompactSupport
  have intG : Integrable G (S.law hu) :=
    G.continuous.integrable_of_hasCompactSupport G.hasCompactSupport
  have err : |(∫ x, V.indicator F x ∂S.law hu) - ∫ x, H x ∂S.law hu| ≤ ε/5 := by
    rw [← integral_sub intF intH,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply le_trans _ small
    exact integral_mono (intF.sub intH).norm intG (fun x ↦ by simpa using h x)
  filter_upwards [(S.law_limit hu G).eventually (gt_mem_nhds
    (show (∫ x, G x ∂S.law hu) < 2*(ε/5) by linarith)),
    Metric.tendsto_nhds.mp (S.law_limit hu H) (ε/5) (by positivity)] with n g hh
  rw [Real.dist_eq] at hh ⊢
  have hn := abs_le.mp (S.average_error n _ H G h)
  obtain ⟨l,r⟩ := abs_le.mp err
  obtain ⟨a,b⟩ := abs_lt.mp hh
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Erdos197.Limits.Sampled

end

/-! ## Complex Limit -/

noncomputable section
namespace Erdos197.Limits.Sampled
open Filter MeasureTheory Topology Finset

variable {X : Type} [TopologicalSpace X] (S : Sampled X)

def cAverage (n : ℕ) (F : X → ℂ) : ℂ :=
  (∑ j ∈ range (n*n), F (S.sample n j)) / (n : ℂ)

theorem cAverage_parts (n : ℕ) (V : Set X) (F : X → ℂ) :
    S.cAverage n (V.indicator F) =
      (S.average n (V.indicator (fun x ↦ (F x).re)) : ℂ) +
      (S.average n (V.indicator (fun x ↦ (F x).im)) : ℂ) * Complex.I := by
  unfold cAverage average
  rw [Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_sum,Complex.ofReal_sum,div_mul_eq_mul_div,← add_div,
    sum_mul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : S.sample n j ∈ V
  · simp only [Set.indicator_of_mem h,Complex.re_add_im]
  · simp [h]

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {U : Ultrafilter ℕ}

theorem complex_limit (hu : Diverges U) {V : Set X} (mv : MeasurableSet V)
    (hk : IsCompact (closure V)) (null : S.law hu (frontier V) = 0)
    (F : X → ℂ) (hf : Continuous F) (bd : ∀ x, ‖F x‖ ≤ 1) :
    Tendsto (fun n ↦ S.cAverage n (V.indicator F)) (U : Filter ℕ)
      (𝓝 (∫ x in V, F x ∂S.law hu)) := by
  have intF : Integrable F ((S.law hu).restrict V) :=
    (hf.continuousOn.integrableOn_compact hk).mono_set subset_closure
  have re := S.indicator_limit hu mv hk null (fun x ↦ (F x).re) (Complex.continuous_re.comp hf)
    (fun x ↦ (Complex.abs_re_le_norm _).trans (bd x))
  have im := S.indicator_limit hu mv hk null (fun x ↦ (F x).im) (Complex.continuous_im.comp hf)
    (fun x ↦ (Complex.abs_im_le_norm _).trans (bd x))
  have a : (∫ x in V, (F x).re ∂S.law hu) = (∫ x in V, F x ∂S.law hu).re := integral_re intF
  have b : (∫ x in V, (F x).im ∂S.law hu) = (∫ x in V, F x ∂S.law hu).im := integral_im intF
  rw [a] at re
  rw [b] at im
  have e := ((Complex.continuous_ofReal.tendsto _).comp re).add
    (((Complex.continuous_ofReal.tendsto _).comp im).mul_const Complex.I)
  rw [Complex.re_add_im] at e
  exact e.congr (fun n ↦ (S.cAverage_parts n V F).symm)

end Erdos197.Limits.Sampled

end

/-! ## Window Limit -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology Finset
open scoped Classical

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    (w : Avoiding) (T : Test)

theorem window_sample {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (S.base.mark (label w)).sample n j ∈ T.window (Fiber S.phase) ↔ T.holds w n j := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  change (T.start : ℝ) < (S.location n j).1 ∧ (S.location n j).1 < T.stop ∧
    w.color j = T.color ∧ (T.lo : ℝ) < (label w n j).2.val ∧
    (label w n j).2.val < T.hi ↔ _
  rw [S.location_time,Int.cast_natCast,lt_div_iff₀ pos,div_lt_iff₀ pos,label_pos w hn]
  rfl

def weight (F : S.Axis → ℂ) (n j : ℕ) : ℂ :=
  if T.holds w n j then F (S.location n j) else 0

variable [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (hu : Diverges U)

theorem window_null : S.joint w hu (frontier (T.window (Fiber S.phase))) = 0 :=
  measure_mono_null (T.endpoints _) (measure_union_null (measure_union_null
    (measure_union_null (S.time_null w hu _) (S.time_null w hu _)) (S.rank_null w hu _))
    (S.rank_null w hu _))

theorem window_limit (F : S.Axis → ℂ) (hf : Continuous F) (bd : ∀ x, ‖F x‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ range (n*n), S.weight w T F n j) / (n : ℂ))
      (U : Filter ℕ)
      (𝓝 (∫ z in T.window (Fiber S.phase), F z.1 ∂S.joint w hu)) := by
  let _ : Countable S.phase := S.small
  apply ((S.base.mark (label w)).complex_limit hu (T.window_open _).measurableSet
    (T.window_compact _) (S.window_null w T hu)
    (fun z ↦ F z.1) (hf.comp continuous_fst) (fun z ↦ bd z.1)).congr'
  filter_upwards [hu 0] with n hn
  have h : 0 < n := by exact_mod_cast hn
  unfold Sampled.cAverage
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases a : T.holds w n j
  · rw [Set.indicator_of_mem ((S.window_sample w T h j).mpr a),weight,if_pos a]
    rfl
  · rw [Set.indicator_of_notMem (mt (S.window_sample w T h j).mp a),weight,if_neg a]

end Erdos197.Limits.Spectrum

end

/-! ## Test Limit -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology Finset
open scoped Classical

def Test.sample (T : Test) (w : Avoiding) (n j : ℕ) : ℂ := if T.holds w n j then 1 else 0

theorem Test.sample_norm (T : Test) (w : Avoiding) (n j : ℕ) :
    ‖T.sample w n j‖ ≤ 1 := by
  unfold sample
  split <;> simp

theorem Test.sample_off (T : Test) (w : Avoiding) {D n j : ℕ} (bound : (T.stop : ℝ) ≤ D)
    (out : D*n ≤ j) : T.sample w n j = 0 := by
  apply if_neg
  intro h
  have b : (D : ℝ)*n ≤ j := by exact_mod_cast out
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg n)).trans b)) h.2.1

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (w : Avoiding) (T : Test) (hu : Diverges U)
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem window_integral (start : 0 ≤ (T.start : ℝ))
    (F : S.Axis → ℂ) (hf : Continuous F) :
    (∫ z in T.window (Fiber S.phase), F z.1 ∂S.joint w hu) =
      ∫ x, (T.prob (S.labels w hu) x : ℂ) * F x ∂(volume.prod μ) := by
  let _ : Countable S.phase := S.small
  let _ : IsFiniteMeasureOnCompacts (S.joint w hu) := by unfold joint; infer_instance
  have intF : IntegrableOn (fun z ↦ F z.1) (T.window (Fiber S.phase)) (S.joint w hu) :=
    ((hf.comp continuous_fst).continuousOn.integrableOn_compact
      (T.window_compact _)).mono_set subset_closure
  rw [← S.recover w hu μ] at intF ⊢
  rw [T.prob_integral _ _ F intF,Measure.restrict_prod_eq_prod_univ]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have ht : x.1 ∉ Set.Ioo (T.start : ℝ) T.stop :=
    fun h ↦ hx ⟨start.trans_lt h.1,Set.mem_univ _⟩
  rw [T.prob_off _ ht,Complex.ofReal_zero,zero_mul]

/-- Convergence of every rational time/colour/order test multiplied by a
continuous bounded function of the additive coordinates. -/
theorem test_limit (start : 0 ≤ (T.start : ℝ)) {D : ℕ} (bound : (T.stop : ℝ) ≤ D)
    (F : S.Axis → ℂ) (hf : Continuous F) (bd : ∀ x, ‖F x‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ range (D*n), T.sample w n j * F (S.location n j)) / (n : ℂ))
      (U : Filter ℕ) (𝓝 (∫ x, (T.prob (S.labels w hu) x : ℂ) * F x ∂(volume.prod μ))) := by
  rw [← S.window_integral w T hu μ start F hf]
  apply (S.window_limit w T hu F hf bd).congr'
  filter_upwards [hu D] with n big
  have le : D ≤ n := by exact_mod_cast big.le
  have eq (j : ℕ) : S.weight w T F n j = T.sample w n j * F (S.location n j) := by
    unfold weight Test.sample
    split <;> simp
  simp only [eq]
  congr 1
  symm
  apply sum_subset (range_mono (Nat.mul_le_mul_right n le))
  intro j _ h
  rw [T.sample_off w bound (le_of_not_gt (mt mem_range.mpr h)),zero_mul]

end Spectrum
end Erdos197.Limits

end

/-! ## Response -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology Finset ZMod
open scoped ComplexConjugate

theorem transform_error (D n : ℕ) (hn : 0 < (n : ℝ)) (θ : ℝ) (A G : ℕ → ℂ)
    (bd : ∀ j, ‖A j‖ ≤ 1) {δ : ℝ}
    (close : ∀ j < D*n, ‖conj (tone ((j : ℝ)*θ)) - G j‖ ≤ δ) :
    ‖transform (D*n) A θ / (n : ℂ) - (∑ j ∈ range (D*n), A j * G j) / (n : ℂ)‖ ≤
      D * δ := by
  rw [transform,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hn]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _j ∈ range (D*n), δ)
  · apply sum_le_sum
    intro j hj
    rw [mul_comm (A j),← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (bd j)).trans (close j (mem_range.mp hj))
  · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
    exact le_of_eq (by ring)

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)

theorem response (hu : Diverges U) (D : ℕ) (θ : Freq)
    (a : ℚ) (g : S.phase) (b : ℝ)
    (cv : Tendsto (fun n : ℕ ↦ (n : ℝ)*(θ n-g.val n-a)) (U : Filter ℕ) (𝓝 b))
    (A : ℕ → ℕ → ℂ) (bd : ∀ n j, ‖A n j‖ ≤ 1) {z : ℂ}
    (lim : Tendsto (fun n : ℕ ↦
      (∑ j ∈ range (D*n), A n j * probe a g b (S.location n j)) / (n : ℂ))
      (U : Filter ℕ) (𝓝 z)) :
    Tendsto (fun n : ℕ ↦ transform (D*n) (A n) (θ n)/(n : ℂ)) (U : Filter ℕ) (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε / (2*((D : ℝ)+1))
  have dp : 0 < δ := by unfold δ; positivity
  have eq : 2*((D : ℝ)+1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hu 0,S.probe_close hu D θ a g b cv dp,
    Metric.tendsto_nhds.mp lim (ε/2) (by positivity)] with n hn h e
  have bnd := transform_error D n hn (θ n) (A n)
    (fun j ↦ probe a g b (S.location n j)) (bd n) h
  rw [← dist_eq_norm] at bnd
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt bnd e).trans_le
    (by linarith))

variable [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
  (w : Avoiding) (T : Test) (hu : Diverges U)
  (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem test_response (start : 0 ≤ (T.start : ℝ)) {D : ℕ} (bound : (T.stop : ℝ) ≤ D)
    (t : ∀ n, ZMod (grid D n)) (a : ℚ) (g : S.phase) (b : ℝ)
    (cv : Tendsto (fun n : ℕ ↦ (n : ℝ)*(frequency t n-g.val n-a)) (U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ dft (T.indicator w n) (t n)/(n : ℂ)) (U : Filter ℕ)
      (𝓝 (∫ x, (T.prob (S.labels w hu) x : ℂ) * probe a g b x ∂(volume.prod μ))) := by
  have lim := S.test_limit w T hu μ start bound (probe a g b) (probe_continuous _ _ _)
    (fun x ↦ (probe_norm _ _ _ x).le)
  apply (S.response hu D (frequency t) a g b cv (T.sample w) (T.sample_norm w) lim).congr
  intro n
  change _ = dft (fun j ↦ T.sample w n j.val) (t n)/(n : ℂ)
  rw [transform_eq (T.sample w n) (t n),transform_cut (T.sample w n) _ (show D*n ≤ grid D n by unfold grid; omega)
    (fun j hj ↦ T.sample_off w bound hj)]
  rfl

end Spectrum
end Erdos197.Limits

end

/-! ## Outside Test -/

section
namespace Erdos197.Limits
open Filter Topology ZMod

variable {U : Ultrafilter ℕ} {w : Avoiding} {D : ℕ}

theorem grid_bound {n : ℕ} (hn : (1 : ℝ) ≤ n) (D : ℕ) :
    (grid D n : ℝ) ≤ (2*(D : ℝ)+1)*n := by
  unfold grid
  push_cast
  linarith

theorem frequency_bounded (t : ∀ n, ZMod (grid D n)) : frequency t ∈ boundedFreq := by
  refine ⟨1,fun n ↦ ?_⟩
  have b := frequency_bounds t n
  rw [abs_of_nonneg b.1]
  exact b.2.le

theorem Spectrum.outside_test (S : Spectrum U Address (listed w)) (hu : Diverges U)
    (T : Test) (t : ∀ n, ZMod (grid D n)) (out : S.outside (frequency t)) :
    Tendsto (fun n : ℕ ↦ dft (T.indicator w n) (t n)/(n : ℂ)) (U : Filter ℕ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  apply Ultrafilter.frequently_iff_eventually.mp
  intro bad
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*(D : ℝ)+1)/ε)
  have hit : ∀ᶠ (n : ℕ) in U, (grid D n : ℝ) ≤
      (k+1 : ℝ)*‖dft (T.indicator w n) (t n)‖ := by
    filter_upwards [hu 1,bad] with n big h
    rw [dist_zero_right,norm_div,Complex.norm_natCast] at h
    have p : 0 < (n : ℝ) := zero_lt_one.trans big
    have b := (le_div_iff₀ p).mp (le_of_not_gt h)
    have e : 2*(D : ℝ)+1 ≤ (k+1 : ℝ)*ε := by linarith [(div_lt_iff₀ ep).mp hk]
    refine (grid_bound big.le D).trans ((mul_le_mul_of_nonneg_right e p.le).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left b (by positivity)
  obtain ⟨g,hg,slow⟩ := capture S T t k hit
  exact out ⟨g,hg⟩ slow

end Erdos197.Limits

end

/-! ## Supported Limit -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology Finset

theorem time_support {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {D : ℕ} {F : ℝ × K → ℂ} (off : ∀ x, x.1 ∉ Set.Ioo (0 : ℝ) D → F x = 0) :
    HasCompactSupport F := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (0 : ℝ)) (b := (D : ℝ))).prod (isCompact_univ : IsCompact (Set.univ : Set K)))
  intro x hx
  have t : x.1 ∈ Set.Ioo (0 : ℝ) D := by
    by_contra h
    exact hx (off _ h)
  exact ⟨⟨t.1.le,t.2.le⟩,Set.mem_univ _⟩

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem supported_limit (hu : Diverges U) (D : ℕ) (F : C(S.Axis, ℂ))
    (off : ∀ x : S.Axis, x.1 ∉ Set.Ioo (0 : ℝ) D → F x = 0) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ range (D*n), F (S.location n j))/(n : ℂ))
      (U : Filter ℕ) (𝓝 (∫ x, F x ∂(volume.prod μ))) := by
  let _ : Countable S.phase := S.small
  have hi : Integrable F (volume.prod μ) :=
    F.continuous.integrable_of_hasCompactSupport (time_support off)
  have e : (∫ x, F x ∂(volume.prod μ)) = ∫ t in (0 : ℝ)..D, ∫ x, F (t,x) ∂μ := by
    rw [integral_prod _ hi,intervalIntegral.integral_of_le (Nat.cast_nonneg D)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have z (x : Fiber S.phase) : F (t,x) = 0 :=
      off _ (fun h ↦ ht ⟨h.1,h.2.le⟩)
    simp only [z,integral_zero]
  rw [e]
  apply (S.spacetime μ hu F (le_refl (0 : ℝ)) (Nat.cast_nonneg D)).congr
  intro n
  rw [cut,cut,zero_mul,Nat.floor_zero,← Nat.cast_mul,Nat.floor_natCast,Nat.Ico_zero_eq_range]

end Spectrum
end Erdos197.Limits

end

/-! ## Grid Limit -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology Finset ZMod

variable {U : Ultrafilter ℕ} {w : Avoiding} {D : ℕ} (S : Spectrum U Address (listed w))
  (P : Profile (Fiber S.phase) D) (hu : Diverges U)
  (t : ∀ n, ZMod (grid D n))

include hu

theorem outside_profile (out : S.outside (frequency t)) :
    Tendsto (fun n : ℕ ↦ dft (S.sampled P n) (t n)/(n : ℂ)) (U : Filter ℕ) (𝓝 0) := by
  apply (S.twist_limit (frequency t) hu (frequency_bounded t) out D P.cfn).congr'
  filter_upwards [hu 0] with n hn
  rw [S.sampled_transform P n hn]
  rfl

variable [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem profile_response (a : ℚ) (g : S.phase) (b : ℝ)
    (cv : Tendsto (fun n : ℕ ↦ (n : ℝ)*(frequency t n-g.val n-a)) (U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ dft (S.sampled P n) (t n)/(n : ℂ)) (U : Filter ℕ)
      (𝓝 (∫ x, P.cfn x * probe a g b x ∂(volume.prod μ))) := by
  let F : C(S.Axis, ℂ) := ⟨fun x ↦ P.cfn x * probe a g b x,
    P.cfn.continuous.mul (probe_continuous _ _ _)⟩
  have off (x : S.Axis) (hx : x.1 ∉ Set.Ioo (0 : ℝ) D) : F x = 0 := by
    change P.cfn x * _ = 0
    rw [P.outside x hx,zero_mul]
  have lim := S.supported_limit μ hu D F off
  apply (S.response hu D (frequency t) a g b cv (fun n j ↦ P.cfn (S.location n j))
    (fun n j ↦ P.norm_le _) lim).congr'
  filter_upwards [hu 0] with n hn
  rw [S.sampled_transform P n hn]
  rfl

variable (T : Test)

theorem response_dichotomy (start : 0 ≤ (T.start : ℝ)) (bound : (T.stop : ℝ) ≤ D) :
    ∃ z : ℂ, Tendsto (fun n : ℕ ↦
      (dft (T.indicator w n) (t n) - dft (S.sampled P n) (t n))/(n : ℂ))
      (U : Filter ℕ) (𝓝 z) ∧
      (z = 0 ∨ ∃ (a : ℚ) (g : S.phase) (b : ℝ),
        z = (∫ x, (T.prob (S.labels w hu) x : ℂ) * probe a g b x ∂(volume.prod μ)) -
          ∫ x, P.cfn x * probe a g b x ∂(volume.prod μ)) := by
  simp only [sub_div]
  by_cases out : S.outside (frequency t)
  · exact ⟨0-0,(S.outside_test hu T t out).sub (S.outside_profile P hu t out),Or.inl (sub_self _)⟩
  unfold outside at out
  push Not at out
  obtain ⟨g,hg⟩ := out
  obtain ⟨a,b,cv⟩ := slow_limit hg
  simp only [Pi.sub_apply] at cv
  exact ⟨_,(S.test_response w T hu μ start bound t a g b cv).sub
    (S.profile_response P hu t μ a g b cv),Or.inr ⟨a,g,b,rfl⟩⟩

end Erdos197.Limits.Spectrum

end

/-! ## Uniform DFT -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology ZMod

variable {U : Ultrafilter ℕ} {w : Avoiding} {D : ℕ}
    (S : Spectrum U Address (listed w))
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (hu : Diverges U) (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] (T : Test) (P : Profile (Fiber S.phase) D)

/-- L¹ approximation of the conditional probabilities controls all
discrete Fourier coefficients, including frequencies varying with n. -/
theorem grid_uniform (start : 0 ≤ (T.start : ℝ)) (bound : (T.stop : ℝ) ≤ D) {ε : ℝ}
    (err : (∫ x, ‖T.prob (S.labels w hu) x - P.fn x‖ ∂((volume : Measure ℝ).prod μ)) < ε) :
    ∀ᶠ (n : ℕ) in U, ∀ t : ZMod (grid D n),
      ‖dft (T.indicator w n) t - dft (S.sampled P n) t‖ ≤ ε*n := by
  let _ : Countable S.phase := S.small
  have ha := T.prob_integrable (S.labels w hu) ((volume : Measure ℝ).prod μ)
  have hb : Integrable P.fn ((volume : Measure ℝ).prod μ) :=
    P.fn.continuous.integrable_of_hasCompactSupport P.compact
  apply uniform_choice
  intro t
  obtain ⟨z,cv,zcase⟩ := S.response_dichotomy P hu t μ T start bound
  have small : ‖z‖ < ε := by
    rcases zcase with e | ⟨a,g,b,e⟩
    · rw [e,norm_zero]
      exact lt_of_le_of_lt (integral_nonneg (fun _ ↦ norm_nonneg _)) err
    · rw [e]
      exact lt_of_le_of_lt (integral_multiplier ha hb
        (probe_continuous a g b).aestronglyMeasurable
        (fun x ↦ (probe_norm a g b x).le)) err
  filter_upwards [hu 0,cv.norm.eventually (gt_mem_nhds small)] with n hn h
  rw [norm_div,Complex.norm_natCast] at h
  exact ((div_lt_iff₀ hn).mp h).le

theorem grid_approx (start : 0 < (T.start : ℝ)) (bound : (T.stop : ℝ) < D)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ Q : Profile (Fiber S.phase) D,
      (∫ x, ‖T.prob (S.labels w hu) x - Q.fn x‖ ∂((volume : Measure ℝ).prod μ)) < ε ∧
      ∀ᶠ (n : ℕ) in U, ∀ t : ZMod (grid D n),
        ‖dft (T.indicator w n) t - dft (S.sampled Q n) t‖ ≤ ε*n := by
  let _ : Countable S.phase := S.small
  let _ : TopologicalSpace.PseudoMetrizableSpace S.Axis :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let _ : IsLocallyFiniteMeasure ((volume : Measure ℝ).prod μ) := by infer_instance
  let _ : ((volume : Measure ℝ).prod μ).WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite _
  obtain ⟨Q,h⟩ := T.approximate (S.labels w hu) ((volume : Measure ℝ).prod μ) start bound (half_pos ep)
  have e := h.trans_lt (half_lt_self ep)
  exact ⟨Q,e,S.grid_uniform hu μ T Q start.le bound.le e⟩

end Erdos197.Limits.Spectrum

end

/-! ## Replace -/

section
namespace Erdos197.Limits
open Finset ZMod
variable {M : ℕ} [NeZero M]

theorem middle_energy (odd : Nat.Coprime 2 M) {g : ZMod M → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∑ t : ZMod M, ‖dft g (-(2*t))‖^2 ≤ (M : ℝ)^2 := by
  have unit : IsUnit (2 : ZMod M) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 M).mpr odd
  let σ := fun t : ZMod M ↦ -(2*t)
  have inj : Function.Injective σ := fun _ _ e ↦ unit.mul_left_cancel (neg_inj.mp e)
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj)
  exact (Equiv.sum_comp e (fun i ↦ ‖dft g i‖^2)).le.trans (energy_le hg)

private theorem pair_energy {u v : ZMod M → ℂ}
    (h : ∑ t, ‖u t‖^2 ≤ (M : ℝ)^2) (k : ∑ t, ‖v t‖^2 ≤ (M : ℝ)^2) :
    ∑ t, ‖u t‖ * ‖v t‖ ≤ (M : ℝ)^2 := by
  have e : 2 * (∑ t, ‖u t‖ * ‖v t‖) ≤ (∑ t, ‖u t‖^2) + (∑ t, ‖v t‖^2) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    linarith [sq_nonneg (‖u t‖ - ‖v t‖)]
  linarith

theorem triples_replace (odd : Nat.Coprime 2 M)
    {f g h a b d : ZMod M → ℂ} {δ : ℝ} (hd : 0 ≤ δ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hb : ∀ x, ‖b x‖ ≤ 1) (hc : ∀ x, ‖d x‖ ≤ 1)
    (ef : ∀ t, ‖dft f t - dft a t‖ ≤ δ)
    (eg : ∀ t, ‖dft g t - dft b t‖ ≤ δ)
    (eh : ∀ t, ‖dft h t - dft d t‖ ≤ δ) :
    ‖triples f g h - triples a b d‖ ≤ 3*δ*M := by
  let u (t : ZMod M) := dft g (-(2*t))
  let v (t : ZMod M) := dft b (-(2*t))
  have E₁ := pair_energy (u := dft f) (v := u) (energy_le hf) (middle_energy odd hg)
  have E₂ := pair_energy (energy_le hf) (energy_le hc)
  have E₃ := pair_energy (u := v) (v := dft d) (middle_energy odd hb) (energy_le hc)
  have pos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  apply (mul_le_mul_iff_right₀ pos).mp
  conv_lhs =>
    lhs
    rw [← Complex.norm_natCast M]
  rw [← norm_mul,mul_sub,triples_fourier,triples_fourier,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  let D (t : ZMod M) := ‖dft f t‖ * ‖u t‖ + ‖dft f t‖ * ‖dft d t‖ + ‖v t‖ * ‖dft d t‖
  apply le_trans (b := δ * ∑ t, D t)
  · rw [mul_sum]
    apply sum_le_sum
    intro t _
    change ‖dft f t * u t * dft h t - dft a t * v t * dft d t‖ ≤ _
    rw [show dft f t * u t * dft h t - dft a t * v t * dft d t =
      (dft h t - dft d t) * (dft f t * u t) +
      (u t - v t) * (dft f t * dft d t) +
      (dft f t - dft a t) * (v t * dft d t) by ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    dsimp only [D]
    rw [mul_add,mul_add]
    simp only [norm_mul]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (eh _) (by positivity))
      (mul_le_mul_of_nonneg_right (eg _) (by positivity)))
      (mul_le_mul_of_nonneg_right (ef _) (by positivity))
  · unfold D
    rw [sum_add_distrib,sum_add_distrib]
    apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add E₁ E₂) E₃) hd).trans
    exact le_of_eq (by ring)

end Erdos197.Limits

end

/-! ## Normalize -/

noncomputable section
namespace Erdos197.Limits
open ZMod

theorem replace_normalized {D n : ℕ} (hn : 1 ≤ (n : ℝ)) {δ : ℝ} (dp : 0 ≤ δ)
    {f g h a b c : ZMod (grid D n) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hb : ∀ x, ‖b x‖ ≤ 1) (hc : ∀ x, ‖c x‖ ≤ 1)
    (ef : ∀ t, ‖dft f t - dft a t‖ ≤ δ*n) (eg : ∀ t, ‖dft g t - dft b t‖ ≤ δ*n)
    (eh : ∀ t, ‖dft h t - dft c t‖ ≤ δ*n) :
    dist (triples f g h / (n : ℂ)^2) (triples a b c / (n : ℂ)^2) ≤
      3*(2*(D : ℝ)+1)*δ := by
  have p := zero_lt_one.trans_le hn
  rw [dist_eq_norm,← sub_div,norm_div,norm_pow,Complex.norm_natCast,
    div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)]
  apply (triples_replace (grid_odd D n) (by positivity) hf hg hb hc ef eg eh).trans
  exact (mul_le_mul_of_nonneg_left (grid_bound hn D)
    (by positivity : 0 ≤ 3*(δ*n))).trans_eq (by ring)

theorem Test.triples_zero {D n : ℕ} (hn : 0 < n) (w : Avoiding) {A B C : Test}
    (ca : A.color = B.color) (cc : C.color = B.color)
    (l : A.hi ≤ B.lo) (r : B.hi ≤ C.lo)
    (a : (A.stop : ℝ) ≤ D) (b : (B.stop : ℝ) ≤ D) (c : (C.stop : ℝ) ≤ D) :
    triples (M := grid D n) (A.indicator w n) (B.indicator w n) (C.indicator w n) = 0 := by
  have cap (s : ℝ) (h : s ≤ D) : 2*s*n ≤ grid D n := by
    unfold grid
    push_cast
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]
  exact Test.zero_count w hn ca cc l r (cap _ a) (cap _ b) (cap _ c)

end Erdos197.Limits

end

/-! ## Factors -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

structure Factor {X : Type} [MeasurableSpace X] (ν : Measure X) (D : ℝ) (A : X → ℝ) : Prop where
  measurable : Measurable A
  int : Integrable A ν
  bound : ∀ x, ‖A x‖ ≤ 1
  mass : (∫ x, ‖A x‖ ∂ν) ≤ D

theorem product_error {a b c p q r : ℝ} (hc : ‖c‖ ≤ 1) (hp : ‖p‖ ≤ 1) :
    ‖a*b*c - p*q*r‖ ≤ ‖a-p‖*‖b‖ + ‖p‖*‖b-q‖ + ‖q‖*‖c-r‖ := by
  rw [show a*b*c - p*q*r = (a-p)*b*c + p*(b-q)*c + p*(q*(c-r)) by ring]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    simp only [norm_mul]
    exact add_le_add (mul_le_of_le_one_right (by positivity) hc)
      (mul_le_of_le_one_right (by positivity) hc)
  rw [norm_mul,norm_mul]
  exact mul_le_of_le_one_left (by positivity) hp

namespace Factor
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
    {ν : Measure X} {D ε : ℝ} {A B C P Q R : X → ℝ}

theorem reflected : Measurable (fun p : X × X ↦ 2 • p.2 - p.1) := by
  simp only [two_smul,sub_eq_add_neg]
  exact (measurable_snd.add measurable_snd).add measurable_fst.neg

theorem triple_int (a : Factor ν D A) (b : Factor ν D B) (c : Factor ν D C) :
    Integrable (fun p : X × X ↦ A p.1 * B p.2 * C (2 • p.2 - p.1)) (ν.prod ν) :=
  (a.int.mul_prod b.int).mul_bdd (c.measurable.comp reflected).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ c.bound _)

theorem section_int (a : Factor ν D A) (c : Factor ν D C) (b : ℝ) (z : X) :
    Integrable (fun x ↦ A x * b * C (2 • z-x)) ν :=
  (a.int.mul_const b).mul_bdd
    (c.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ c.bound _)

variable [ν.IsNegInvariant] [ν.IsAddLeftInvariant]

theorem section_error (a : Factor ν D A) (c : Factor ν D C)
    (p : Factor ν D P) (r : Factor ν D R)
    (ea : (∫ x, ‖A x - P x‖ ∂ν) ≤ ε) (ec : (∫ x, ‖C x - R x‖ ∂ν) ≤ ε)
    (b q : ℝ) (z : X) :
    ‖(∫ x, A x * b * C (2 • z-x) ∂ν) - ∫ x, P x * q * R (2 • z-x) ∂ν‖ ≤
      ε * ‖b‖ + D * ‖b-q‖ + ‖q‖ * ε := by
  rw [← integral_sub (a.section_int c b z) (p.section_int r q z)]
  have u : Integrable (fun x ↦ ‖A x-P x‖*‖b‖) ν := (a.int.sub p.int).norm.mul_const _
  have v : Integrable (fun x ↦ ‖P x‖*‖b-q‖) ν := p.int.norm.mul_const _
  have w : Integrable (fun x ↦ ‖q‖*‖C (2 • z-x)-R (2 • z-x)‖) ν :=
    ((c.int.sub r.int).norm.comp_sub_left (2 • z)).const_mul _
  refine (norm_integral_le_of_norm_le ((u.add v).add w) (Eventually.of_forall
    (fun x ↦ product_error (c.bound _) (p.bound _)))).trans ?_
  erw [integral_add (u.add v) w,integral_add u v]
  rw [integral_mul_const,integral_mul_const,
    integral_const_mul]
  have eq := integral_sub_left_eq_self (fun x ↦ ‖C x - R x‖) ν (2 • z)
  erw [eq]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ea (norm_nonneg _))
    (mul_le_mul_of_nonneg_right p.mass (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left ec (norm_nonneg _))

end Factor
end Erdos197.Limits

end

/-! ## Factor Time -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K] (μ : Measure K) [IsProbabilityMeasure μ] {D : ℕ}

theorem factor_of_time (F : ℝ × K → ℝ) (m : Measurable F)
    (int : Integrable F (volume.prod μ)) (bd : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (off : ∀ x : ℝ × K, x.1 ∉ Set.Ioo (0 : ℝ) D → F x = 0) :
    Factor (volume.prod μ) D F := by
  have b (x : ℝ × K) : ‖F x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (bd x).1]
    exact (bd x).2
  refine ⟨m,int,b,?_⟩
  let V := Set.Ioo (0 : ℝ) D ×ˢ (Set.univ : Set K)
  have e : (∫ x in V, ‖F x‖ ∂(volume.prod μ)) = ∫ x, ‖F x‖ ∂(volume.prod μ) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [off x (fun h ↦ hx ⟨h,Set.mem_univ _⟩),norm_zero]
  rw [← e]
  have v : ((volume : Measure ℝ).prod μ) V = ENNReal.ofReal D := by
    unfold V
    rw [Measure.prod_prod,Real.volume_Ioo,measure_univ,mul_one,sub_zero]
  let _ : IsFiniteMeasure (((volume : Measure ℝ).prod μ).restrict V) := by
    constructor
    rw [Measure.restrict_apply_univ,v]
    exact ENNReal.ofReal_lt_top
  have hi : Integrable (fun x ↦ ‖F x‖) (((volume : Measure ℝ).prod μ).restrict V) := int.norm.integrableOn
  apply (integral_mono hi (integrable_const (1 : ℝ)) (fun x ↦ b x)).trans
  rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,v,ENNReal.toReal_ofReal (Nat.cast_nonneg _)]

variable [TopologicalSpace K] [T2Space K] [CompactSpace K] [SecondCountableTopology K] [BorelSpace K]

theorem Test.prob_factor (T : Test) (κ : Kernel (ℝ × K) Label) [IsMarkovKernel κ]
    (start : 0 ≤ (T.start : ℝ)) (bound : (T.stop : ℝ) ≤ D) :
    Factor (volume.prod μ) D (T.prob κ) := by
  apply factor_of_time μ _ (T.prob_measurable κ)
    (T.prob_integrable κ _) (T.prob_bounds κ)
  intro x hx
  exact T.prob_off κ (fun h ↦ hx ⟨start.trans_lt h.1,h.2.trans_le bound⟩)

theorem Profile.factor (P : Profile K D) : Factor (volume.prod μ) D P.fn :=
  factor_of_time μ _ P.fn.continuous.measurable
    (P.fn.continuous.integrable_of_hasCompactSupport P.compact) P.bounds P.off

end Erdos197.Limits

end

/-! ## Grid Reflection -/

noncomputable section
namespace Erdos197.Limits
open Finset ZMod

theorem short_sum {m M : ℕ} [NeZero M] (le : m ≤ M) (F : ZMod M → ℂ)
    (off : ∀ x, m ≤ x.val → F x = 0) :
    ∑ x, F x = ∑ j ∈ range m, F (j : ZMod M) := by
  have e : ∑ x, F x = ∑ j ∈ range M, F (j : ZMod M) := by
    symm
    refine sum_bij (fun j _ ↦ (j : ZMod M)) (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj k hk eq
      have a := congrArg ZMod.val eq
      rwa [val_natCast_of_lt (mem_range.mp hj),val_natCast_of_lt (mem_range.mp hk)] at a
    intro x _
    exact ⟨x.val,mem_range.mpr x.val_lt,natCast_zmod_val x⟩
  rw [e]
  symm
  apply sum_subset (range_mono le)
  intro j hj ne
  apply off
  rw [val_natCast_of_lt (mem_range.mp hj)]
  exact le_of_not_gt (mt mem_range.mpr ne)

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    {D n : ℕ} (P Q R : Profile (Fiber S.phase) D)

theorem reflect_grid (pos : 0 < (n : ℝ)) (x z : ℕ) (hx : x < D*n) (hz : z < D*n) :
    S.sampled R n (2*(z : ZMod (grid D n))-x) =
      R.cfn (2 • S.location n z - S.location n x) := by
  let y := 2*(z : ZMod (grid D n))-x
  have hm : 2*(D*n) < grid D n := by unfold grid; omega
  rw [← S.location_reflect]
  change R.cfn (S.location n y.val) = _
  by_cases le : x ≤ 2*z
  · have e : ((2*z-x : ℕ) : ZMod (grid D n)) = y := by
      rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat]
    have v : y.val = 2*z-x := by
      rw [← e,val_natCast_of_lt (by omega : 2*z-x < grid D n)]
    rw [v,Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat]
  have big : D*n ≤ y.val := by
    by_contra! bad
    have xx : (x : ZMod (grid D n)).val = x := val_natCast_of_lt (by omega)
    have zz : (z : ZMod (grid D n)).val = z := val_natCast_of_lt (by omega)
    have eq := Test.ordinary_ap (M := grid D n) (i := (x : ZMod (grid D n)))
      (z := (z : ZMod (grid D n))) (j := y)
      (by rw [xx]; omega) (by rw [zz]; omega) (by omega) rfl
    omega
  rw [S.sampled_off R n y.val pos big]
  symm
  apply R.outside
  intro h
  have p := h.1
  rw [S.location_time,lt_div_iff₀ pos,zero_mul] at p
  have a : (0 : ℤ) < 2*(z : ℤ)-x := by exact_mod_cast p
  omega

theorem triples_sampled (pos : 0 < (n : ℝ)) :
    triples (S.sampled P n) (S.sampled Q n) (S.sampled R n) =
      ∑ x ∈ range (D*n), ∑ z ∈ range (D*n),
        P.cfn (S.location n x) * Q.cfn (S.location n z) *
          R.cfn (2 • S.location n z - S.location n x) := by
  have le : D*n ≤ grid D n := by unfold grid; omega
  unfold triples
  rw [short_sum le _ (by
    intro x hx
    apply sum_eq_zero
    intro z _
    rw [sampled,S.sampled_off P n _ pos hx,zero_mul,zero_mul])]
  apply sum_congr rfl
  intro x hx
  rw [short_sum le _ (by
    intro z hz
    have b : S.sampled Q n z = 0 := S.sampled_off Q n _ pos hz
    rw [b,mul_zero,zero_mul])]
  apply sum_congr rfl
  intro z hz
  rw [S.reflect_grid R pos x z (mem_range.mp hx) (mem_range.mp hz),sampled,sampled,
    val_natCast_of_lt ((mem_range.mp hx).trans_le le),
    val_natCast_of_lt ((mem_range.mp hz).trans_le le)]

end Spectrum
end Erdos197.Limits

end

/-! ## Parameter -/

section
namespace Erdos197.Limits
open Filter Topology

/-- A common local oscillation bound permits uniform passage to the
limit on compact parameter sets, for an arbitrary nontrivial filter. -/
theorem uniform_param {X : Type} [TopologicalSpace X] {l : Filter ℕ} [NeBot l]
    (F : ℕ → X → ℂ) (A : X → ℂ) (cv : ∀ x, Tendsto (fun n ↦ F n x) l (𝓝 (A x)))
    (osc : ∀ ε : ℝ, 0 < ε → ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∀ n, dist (F n y) (F n x) ≤ ε) :
    Continuous A ∧ ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, ∀ x ∈ K, dist (F n x) (A x) ≤ ε := by
  have pass (x y : X) (ε : ℝ) (h : ∀ n, dist (F n y) (F n x) ≤ ε) :
      dist (A y) (A x) ≤ ε :=
    le_of_tendsto ((cv y).dist (cv x)) (Eventually.of_forall h)
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨V,hv,mem,b⟩ := osc (ε/2) (half_pos ep) x
    filter_upwards [hv.mem_nhds mem] with y hy
    exact lt_of_le_of_lt (pass x y _ (b y hy)) (half_lt_self ep)
  intro K hk ε ep
  have p : 0 < ε/3 := by linarith
  choose V op mem b using osc (ε/3) p
  have cover : K ⊆ ⋃ i, V i := fun x _ ↦ Set.mem_iUnion.mpr ⟨x,mem x⟩
  obtain ⟨t,sub⟩ := hk.elim_finite_subcover V op cover
  have near (i : t) := Metric.tendsto_nhds.mp (cv i.val) (ε/3) p
  filter_upwards [eventually_all.mpr near] with n hn
  intro y hy
  obtain ⟨x,hx,e⟩ := Set.mem_iUnion₂.mp (sub hy)
  have a : dist (F n x) (A x) < ε/3 := hn ⟨x,hx⟩
  have d := pass x y _ (b x y e)
  rw [dist_comm] at d
  linarith [dist_triangle (F n y) (F n x) (A y),
    dist_triangle (F n x) (A x) (A y),b x y e n]

end Erdos197.Limits

end

/-! ## Inner Sum -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology Finset

theorem mean_dist (D n : ℕ) (F G : ℕ → ℂ) {δ : ℝ} (dp : 0 < δ)
    (close : ∀ j < D*n, dist (F j) (G j) ≤ δ) :
    dist ((∑ j ∈ range (D*n), F j)/(n : ℂ)) ((∑ j ∈ range (D*n), G j)/(n : ℂ)) ≤ D*δ := by
  by_cases z : n = 0
  · subst n
    simp
    positivity
  have hn : 0 < (n : ℝ) := by positivity
  rw [dist_eq_norm,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hn]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _j ∈ range (D*n), δ)
  · apply sum_le_sum
    intro j hj
    rw [← dist_eq_norm]
    exact close j (mem_range.mp hj)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)

def slab (D : ℕ) : Set S.Axis := Set.Icc (0 : ℝ) D ×ˢ Set.univ

theorem slab_compact (D : ℕ) : IsCompact (S.slab D) :=
  isCompact_Icc.prod isCompact_univ

theorem location_mem {D n j : ℕ} (h : j < D*n) : S.location n j ∈ S.slab D := by
  have p : 0 < (n : ℝ) := by
    have : 0 < n := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    exact_mod_cast this
  refine ⟨?_,Set.mem_univ _⟩
  rw [Set.mem_Icc,S.location_time,Int.cast_natCast]
  exact ⟨by positivity,(div_le_iff₀ p).mpr (by exact_mod_cast h.le)⟩

def innerSum (D : ℕ) (F : S.Axis × S.Axis → ℂ) (n : ℕ) (x : S.Axis) :=
  (∑ j ∈ range (D*n), F (x,S.location n j))/(n : ℂ)

theorem inner_osc (D : ℕ) (F : C(S.Axis × S.Axis, ℂ)) (ε : ℝ) (ep : 0 < ε) (x : S.Axis) :
    ∃ V : Set S.Axis, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, ∀ n,
      dist (S.innerSum D F n y) (S.innerSum D F n x) ≤ ε := by
  let _ : CompactSpace ↥(S.slab D) := isCompact_iff_compactSpace.mp (S.slab_compact D)
  let f : C(S.Axis × ↥(S.slab D), ℂ) :=
    ⟨fun p ↦ F (p.1,p.2.val),F.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let G := f.curry
  let δ := ε/((D : ℝ)+1)
  have dp : 0 < δ := by unfold δ; positivity
  have eq : ((D : ℝ)+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨G ⁻¹' Metric.ball (G x) δ,Metric.isOpen_ball.preimage G.continuous,
    Metric.mem_ball_self dp,?_⟩
  intro y hy n
  have d : dist (G y) (G x) < δ := hy
  rw [dist_eq_norm] at d
  unfold innerSum
  refine (mean_dist _ _ _ _ dp ?_).trans (by linarith)
  intro j hj
  rw [dist_eq_norm]
  exact ((G y - G x).norm_coe_le_norm ⟨S.location n j,S.location_mem hj⟩).trans d.le

end Spectrum
end Erdos197.Limits

end

/-! ## Pair Limit -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology Finset

variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} (S : Spectrum U ι f)
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Product equidistribution for two independently summed indices, even
when the test function depends on both indices at once. -/
theorem pair_limit (hu : Diverges U) (D : ℕ) (F : C(S.Axis × S.Axis, ℂ))
    (left : ∀ x y : S.Axis, x.1 ∉ Set.Ioo (0 : ℝ) D → F (x,y) = 0)
    (right : ∀ x y : S.Axis, y.1 ∉ Set.Ioo (0 : ℝ) D → F (x,y) = 0) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ range (D*n), ∑ j ∈ range (D*n), F (S.location n i,S.location n j))/(n : ℂ)^2)
      (U : Filter ℕ) (𝓝 (∫ x, ∫ y, F (x,y) ∂(volume.prod μ) ∂(volume.prod μ))) := by
  let A := fun x ↦ ∫ y, F (x,y) ∂(volume.prod μ)
  have cv (x : S.Axis) : Tendsto (fun n ↦ S.innerSum D F n x) (U : Filter ℕ) (𝓝 (A x)) :=
    S.supported_limit μ hu D ⟨fun y ↦ F (x,y),F.continuous.comp
      (continuous_const.prodMk continuous_id)⟩ (right x)
  obtain ⟨cont,uni⟩ := uniform_param _ A cv (S.inner_osc D F)
  have off (x : S.Axis) (hx : x.1 ∉ Set.Ioo (0 : ℝ) D) : A x = 0 := by
    unfold A
    simp only [fun y ↦ left x y hx,integral_zero]
  have main := S.supported_limit μ hu D ⟨A,cont⟩ off
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε/(2*((D : ℝ)+1))
  have dp : 0 < δ := by unfold δ; positivity
  have eq : 2*((D : ℝ)+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [uni _ (S.slab_compact D) δ dp,
    Metric.tendsto_nhds.mp main (ε/2) (half_pos ep)] with n h e
  have err := mean_dist D n (fun i ↦ S.innerSum D F n (S.location n i))
    (fun i ↦ A (S.location n i)) dp (fun _ hi ↦ h _ (S.location_mem hi))
  have goal := lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt err e).trans_le
    (by linarith : (D : ℝ)*δ + ε/2 ≤ ε))
  unfold innerSum at goal
  rw [← sum_div,div_div,← pow_two] at goal
  exact goal

end Erdos197.Limits.Spectrum

end

/-! ## Continuous Count -/

noncomputable section
namespace Erdos197.Limits
open Filter Topology MeasureTheory

/-- The limiting trilinear form, in the first and middle coordinates. -/
def progression {X : Type} [AddCommGroup X] [MeasurableSpace X]
    (ν : Measure X) (A B C : X → ℝ) : ℝ :=
  ∫ x, ∫ z, A x * B z * C (2 • z-x) ∂ν ∂ν

namespace Spectrum
variable {U : Ultrafilter ℕ} {ι : Type} {f : ι → Freq} {D : ℕ} (S : Spectrum U ι f)
  [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
  (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem continuous_count (hu : Diverges U) (P Q R : Profile (Fiber S.phase) D) :
    Tendsto (fun n : ℕ ↦ triples (S.sampled P n) (S.sampled Q n) (S.sampled R n) /
      (n : ℂ)^2) (U : Filter ℕ)
      (𝓝 (progression (volume.prod μ) P.fn Q.fn R.fn : ℂ)) := by
  let F : C(S.Axis × S.Axis, ℂ) := ⟨fun x ↦
    P.cfn x.1 * Q.cfn x.2 * R.cfn (2 • x.2 - x.1),
    ((P.cfn.continuous.comp continuous_fst).mul
      (Q.cfn.continuous.comp continuous_snd)).mul
      (R.cfn.continuous.comp ((continuous_snd.const_smul (2 : ℕ)).sub continuous_fst))⟩
  have left (x y : S.Axis) (h : x.1 ∉ Set.Ioo (0 : ℝ) D) : F (x,y) = 0 := by
    change P.cfn x * _ * _ = 0
    rw [P.outside x h,zero_mul,zero_mul]
  have right (x y : S.Axis) (h : y.1 ∉ Set.Ioo (0 : ℝ) D) : F (x,y) = 0 := by
    change _ * Q.cfn y * _ = 0
    rw [Q.outside y h,mul_zero,zero_mul]
  have eq : (∫ x, ∫ y, F (x,y) ∂(volume.prod μ) ∂(volume.prod μ)) =
      (progression (volume.prod μ) P.fn Q.fn R.fn : ℂ) := by
    simp only [F,Profile.cfn,ContinuousMap.coe_mk,← Complex.ofReal_mul,
      integral_complex_ofReal,progression]
  rw [← eq]
  apply (S.pair_limit μ hu D F left right).congr'
  filter_upwards [hu 0] with n pos
  rw [S.triples_sampled P Q R pos]
  rfl

end Spectrum
end Erdos197.Limits

end

/-! ## Progression Error -/

noncomputable section
namespace Erdos197.Limits.Factor
open MeasureTheory Filter

variable {X : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
    {ν : Measure X} [SFinite ν] [ν.IsNegInvariant] [ν.IsAddLeftInvariant]
    {D ε : ℝ} {A B C P Q R : X → ℝ}

theorem progression_error (dp : 0 ≤ D) (ep : 0 ≤ ε)
    (a : Factor ν D A) (b : Factor ν D B) (c : Factor ν D C)
    (p : Factor ν D P) (q : Factor ν D Q) (r : Factor ν D R)
    (ea : (∫ x, ‖A x - P x‖ ∂ν) ≤ ε) (eb : (∫ x, ‖B x - Q x‖ ∂ν) ≤ ε)
    (ec : (∫ x, ‖C x - R x‖ ∂ν) ≤ ε) :
    ‖progression ν A B C - progression ν P Q R‖ ≤ 3*D*ε := by
  have intA := a.triple_int b c
  have intP := p.triple_int q r
  unfold progression
  rw [integral_integral_swap (f := fun x z ↦ A x * B z * C (2 • z-x)) intA,
    integral_integral_swap (f := fun x z ↦ P x * Q z * R (2 • z-x)) intP,
    ← integral_sub intA.integral_prod_right intP.integral_prod_right]
  have u : Integrable (fun z ↦ ε * ‖B z‖) ν := b.int.norm.const_mul _
  have v : Integrable (fun z ↦ D * ‖B z-Q z‖) ν := (b.int.sub q.int).norm.const_mul _
  have w : Integrable (fun z ↦ ‖Q z‖*ε) ν := q.int.norm.mul_const _
  refine (norm_integral_le_of_norm_le ((u.add v).add w) (Eventually.of_forall
    (fun z ↦ a.section_error c p r ea ec (B z) (Q z) z))).trans ?_
  erw [integral_add (u.add v) w,integral_add u v]
  rw [integral_const_mul,integral_const_mul,
    integral_mul_const]
  linarith [mul_le_mul_of_nonneg_left b.mass ep,
    mul_le_mul_of_nonneg_left eb dp,mul_le_mul_of_nonneg_right q.mass ep]

end Erdos197.Limits.Factor

end

/-! ## Count Limit -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology

variable {U : Ultrafilter ℕ} {w : Avoiding} {D : ℕ}
    (S : Spectrum U Address (listed w))
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (hu : Diverges U) (μ : Measure (Fiber S.phase)) [IsProbabilityMeasure μ]
    [μ.IsAddHaarMeasure]

/-- Joint counting on the additive limit, including the exact dependency
between the first term, midpoint and last term. -/
theorem count_limit (A B C : Test)
    (a : 0 < (A.start : ℝ)) (b : 0 < (B.start : ℝ)) (c : 0 < (C.start : ℝ))
    (a' : (A.stop : ℝ) < D) (b' : (B.stop : ℝ) < D) (c' : (C.stop : ℝ) < D) :
    Tendsto (fun n : ℕ ↦ triples (M := grid D n)
      (A.indicator w n) (B.indicator w n) (C.indicator w n) / (n : ℂ)^2)
      (U : Filter ℕ)
      (𝓝 (progression (volume.prod μ) (A.prob (S.labels w hu)) (B.prob (S.labels w hu))
        (C.prob (S.labels w hu)) : ℂ)) := by
  let _ : Countable S.phase := S.small
  let _ : TopologicalSpace.PseudoMetrizableSpace S.Axis :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  let _ : ((volume : Measure ℝ).prod μ).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let _ : ((volume : Measure ℝ).prod μ).IsAddHaarMeasure := by infer_instance
  let _ : ((volume : Measure ℝ).prod μ).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  have fA := A.prob_factor μ (S.labels w hu) a.le a'.le
  have fB := B.prob_factor μ (S.labels w hu) b.le b'.le
  have fC := C.prob_factor μ (S.labels w hu) c.le c'.le
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε/(18*(D : ℝ)+6)
  have dp : 0 < δ := by unfold δ; positivity
  have eq : (18*(D : ℝ)+6)*δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨P,pa,na⟩ := S.grid_approx hu μ A a a' dp
  obtain ⟨Q,pb,nb⟩ := S.grid_approx hu μ B b b' dp
  obtain ⟨R,pc,nc⟩ := S.grid_approx hu μ C c c' dp
  have err := Factor.progression_error (Nat.cast_nonneg D) dp.le fA fB fC
    (P.factor μ) (Q.factor μ) (R.factor μ) pa.le pb.le pc.le
  have last : dist (progression (volume.prod μ) P.fn Q.fn R.fn : ℂ)
      (progression (volume.prod μ) (A.prob (S.labels w hu)) (B.prob (S.labels w hu))
        (C.prob (S.labels w hu)) : ℂ) ≤ 3*D*δ := by
    rw [dist_comm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real]
    exact err
  filter_upwards [hu 1,na,nb,nc,Metric.tendsto_nhds.mp (S.continuous_count μ hu P Q R)
    (ε/2) (half_pos ep)] with n hn h₁ h₂ h₃ mid
  have first := replace_normalized hn.le dp.le (A.norm_le w n) (B.norm_le w n)
    (b := S.sampled Q n) (c := S.sampled R n)
    (fun _ ↦ Q.norm_le _) (fun _ ↦ R.norm_le _) h₁ h₂ h₃
  have tail := (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le mid last)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt first tail).trans_le
    (by linarith))

theorem ordered_zero (A B C : Test)
    (a : 0 < (A.start : ℝ)) (b : 0 < (B.start : ℝ)) (c : 0 < (C.start : ℝ))
    (ca : A.color = B.color) (cc : C.color = B.color)
    (l : A.hi ≤ B.lo) (r : B.hi ≤ C.lo) :
    progression (volume.prod μ) (A.prob (S.labels w hu)) (B.prob (S.labels w hu))
      (C.prob (S.labels w hu)) = 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (A.stop : ℝ) (max (B.stop : ℝ) (C.stop : ℝ)))
  obtain ⟨a',h⟩ := max_lt_iff.mp hk
  obtain ⟨b',c'⟩ := max_lt_iff.mp h
  have cv := S.count_limit hu μ A B C a b c a' b' c'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  apply tendsto_nhds_unique cv
  apply tendsto_const_nhds.congr'
  filter_upwards [hu 0] with n hn
  have pos : 0 < n := by exact_mod_cast hn
  rw [Test.triples_zero pos w ca cc l r a'.le b'.le c'.le,zero_div]

end Erdos197.Limits.Spectrum

end
