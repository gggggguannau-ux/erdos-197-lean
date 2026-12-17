import Classification
import DiscreteDrift
import FixedEnds
import TripleCounts

/-! ## Square Extract -/

noncomputable section
namespace Erdos197.Limits
open Filter Topology

def SquareLimit (u : ℕ → ℕ) (U : Ultrafilter ℕ) : Prop :=
  ∃ W : ℕ → Wave, Tendsto (fun n ↦ (W n).rate) (U : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n:ℝ)*(W n).rate) (U : Filter ℕ) atTop ∧
    ∀ᶠ n : ℕ in U, 65536 * ((W n).errors u n).card ≤ n

theorem square_extract (u : ℕ → ℕ) (h : ∀ U, Diverges U → SquareLimit u U) :
    SquareApprox u := by
  intro s hs
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  let U := V.map s
  have hv : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Diverges U := by
    intro x
    have ht : Tendsto (fun j ↦ (s j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop
    exact (ht.eventually (eventually_gt_atTop x)).filter_mono hv
  obtain ⟨W,l,r,e⟩ := h U hu
  let Good (i j : ℕ) := (W (s j)).rate < tolerance i ∧
    (i:ℝ) ≤ (s j:ℝ)*(W (s j)).rate ∧
    65536 * ((W (s j)).errors u (s j)).card ≤ s j
  have pick (i b : ℕ) : ∃ j > b, Good i j := by
    have g := (l.eventually (gt_mem_nhds (tolerance_pos i))).and
      ((tendsto_atTop.mp r (i:ℝ)).and e)
    have a : ∀ᶠ j : ℕ in V, Good i j := g
    exact (((eventually_gt_atTop b).filter_mono hv).and a).exists
  choose f b m using pick
  let t : ℕ → ℕ := Nat.rec (f 0 0) (fun i j ↦ f (i+1) j)
  have inc : StrictMono t := strictMono_nat_of_lt_succ fun i ↦ b (i+1) (t i)
  have ok (i) : Good i (t i) := by
    cases i with
    | zero => exact m 0 0
    | succ j => exact m (j+1) (t j)
  refine ⟨t,fun i ↦ W (s (t i)),inc,?_,?_,Eventually.of_forall fun i ↦ (ok i).2.2⟩
  · have a : Tendsto tolerance atTop (𝓝 0) := by
      have c := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
      change Tendsto (fun n : ℕ ↦ 1 / ((n:ℝ)+1)) atTop (𝓝 0)
      simpa [Function.comp_def] using c.comp (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
      (fun i ↦ (W (s (t i))).nonneg) (fun i ↦ (ok i).1.le)
  exact tendsto_atTop_mono (fun i ↦ (ok i).2.1) tendsto_natCast_atTop_atTop

end Erdos197.Limits

end

/-! ## Residual -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [Countable S.phase] (g : S.phase) (v : ℝ) (r : ℚ)

def residual (n : ℕ) : ℝ := g.val n - r - speed g*v/n

theorem residual_zero (hu : Diverges U) (a : (r:ℝ) = S.standard g) :
    Tendsto (S.residual g v r) (U : Filter ℕ) (𝓝 0) := by
  have y := (S.tendsto_standard g).sub (show Tendsto (fun _ : ℕ ↦ (r:ℝ)) (U : Filter ℕ)
    (𝓝 (r:ℝ)) from tendsto_const_nhds)
  have z : Tendsto (fun n : ℕ ↦ speed g*v/n) (U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu.infinity
  have k := y.sub z
  rw [← a,sub_self,sub_zero] at k
  exact k

theorem residual_grows (hu : Diverges U) (p : 0 < speed g) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)*(2*|S.residual g v r n|)) (U : Filter ℕ) atTop := by
  have ne : g ≠ 0 := fun e ↦ by rw [e,map_zero] at p; exact lt_irrefl _ p
  refine tendsto_atTop.mpr fun C ↦ ?_
  filter_upwards [hu 0,S.far hu g (-r) (.inl ne) 0 (C+|speed g*v|)] with n np y
  rw [Rat.cast_neg,Int.cast_zero,sub_zero,← sub_eq_add_neg] at y
  let z := (n:ℝ)*(g.val n-r)
  have a : (n:ℝ)*S.residual g v r n = z-speed g*v := by
    rw [residual,mul_sub,mul_div_cancel₀ _ np.ne']
  have e := abs_sub_abs_le_abs_sub z (speed g*v)
  rw [← a,abs_mul (n:ℝ) (S.residual g v r n),abs_of_pos np] at e
  change C + |speed g*v| < |z| at y
  linarith [mul_nonneg np.le (abs_nonneg (S.residual g v r n))]

theorem signal_location (s : Bool) (n j : ℕ) :
    signal g v r s (S.location n j) =
      ((S.residual g v r n*j : ℝ) : UnitAddCircle) - turn s := by
  rw [signal,S.location_phase,S.location_residue,S.location_time,Int.cast_natCast,
    ← AddCircle.coe_sub,← AddCircle.coe_sub,residual]
  rw [show (j:ℝ) * g.val n - j * (r:ℝ) - speed g * (v * (j / (n:ℝ))) =
    (g.val n - (r:ℝ) - speed g * v / n) * j by ring]

theorem residual_twice (n : ℕ) :
    S.residual (2 • g) v (2*r) n = 2*S.residual g v r n := by
  rw [residual,residual,two_smul,map_add,Rat.cast_mul,Rat.cast_ofNat]
  change g.val n+g.val n - 2*(r:ℝ) - _ = _
  ring

end Erdos197.Limits.Spectrum

end

/-! ## Floor Arc -/

noncomputable section
namespace Erdos197.Limits

def bit (s : Bool) : ℕ := if s then 0 else 1

theorem turn_not (s : Bool) : turn (!s) = turn s + ((1/2:ℝ) : UnitAddCircle) := by
  cases s
  · exact half_turn_twice.symm
  exact (zero_add _).symm

theorem turn_sum (s : Bool) : turn s + turn (!s) = ((1/2:ℝ) : UnitAddCircle) := by
  cases s <;> simp [turn]

theorem arc_reflect {z : UnitAddCircle} {s : Bool} (h : -z-turn s ∈ halfArc) :
    z-turn (!s) ∈ halfArc := by
  obtain ⟨x,i,e⟩ := h
  have j : (1/2:ℝ)-x ∈ Set.Ioo 0 (1/2) := ⟨by linarith [i.2],by linarith [i.1]⟩
  refine ⟨_,j,?_⟩
  change (x : UnitAddCircle) = _ at e
  change ((1/2-x : ℝ) : UnitAddCircle) = _
  rw [AddCircle.coe_sub,e]
  have t : ((1/2:ℝ) : UnitAddCircle) + turn s = -turn (!s) := by
    rw [eq_neg_iff_add_eq_zero,add_assoc,turn_sum,half_turn_twice]
  rw [show ((1/2:ℝ) : UnitAddCircle) - (-z-turn s) =
    z+(((1/2:ℝ) : UnitAddCircle)+turn s) by abel,t,sub_eq_add_neg]

theorem arc_parity {x : ℝ} (p : 0 ≤ x) {s : Bool}
    (i : (x : UnitAddCircle)-turn s ∈ halfArc) :
    ⌊2*x⌋₊ % 2 = bit s := by
  obtain ⟨t,b,e⟩ := i
  have k : turn s = (((bit s : ℝ)/2 : ℝ) : UnitAddCircle) := by
    cases s <;> simp [turn,bit]
  have eq : ((x - (bit s : ℝ)/2 - t : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_sub,← k,← e,sub_self]
  obtain ⟨n,m⟩ := (AddCircle.coe_eq_zero_iff 1).mp eq
  rw [zsmul_eq_mul,mul_one] at m
  have a : bit s < 2 := by cases s <;> decide
  have c : (bit s : ℝ) ≤ 1 := by exact_mod_cast (show bit s ≤ 1 by omega)
  have hn : 0 ≤ n := by
    by_contra! neg
    have h : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [b.2]
  have g : ⌊2*x⌋₊ = 2*n.toNat+bit s := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    have h : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
    push_cast
    constructor <;> linarith [b.1,b.2]
  rw [g]
  omega

theorem signed_parity {x : ℝ} (p : 0 ≤ x) {s : Bool} {b : Bool}
    (i : ((if b then x else -x : ℝ) : UnitAddCircle)-turn s ∈ halfArc) :
    ⌊2*x⌋₊ % 2 = bit (if b then s else !s) := by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,AddCircle.coe_neg] at i
    exact arc_parity p (arc_reflect i)
  exact arc_parity p i

end Erdos197.Limits

end

/-! ## Encode Wave -/

noncomputable section
namespace Erdos197.Limits
open Filter

def adjustment (x : ℝ) (s : Bool) := if 0 ≤ x then bit s else bit (!s)

theorem adjusted_parity (x : ℝ) (j : ℕ) (s l : Bool)
    (i : ((x*j : ℝ) : UnitAddCircle)-turn s-turn l ∈ halfArc) :
    (⌊2*|x| * j⌋₊ + adjustment x s) % 2 = bit l := by
  rw [mul_assoc]
  have p : 0 ≤ |x| * (j:ℝ) := by positivity
  have h : ((if decide (0 ≤ x) then |x| * j else -(|x| * j) : ℝ) : UnitAddCircle) =
      ((x*j : ℝ) : UnitAddCircle) := by
    by_cases b : 0 ≤ x
    · simp [b,abs_of_nonneg b]
    simp [b,abs_of_neg (not_le.mp b)]
  cases l
  · have n : ((x*j : ℝ) : UnitAddCircle)-turn (!s) ∈ halfArc := by
      rw [turn_not,← sub_sub]
      exact i
    rw [← h] at n
    rw [Nat.add_mod,signed_parity p n]
    by_cases b : 0 ≤ x <;> cases s <;> simp [adjustment,bit,b]
  rw [show turn true = 0 from rfl,sub_zero,← h] at i
  rw [Nat.add_mod,signed_parity p i]
  by_cases b : 0 ≤ x <;> cases s <;> simp [adjustment,bit,b]

def encodeWave (m : ℕ) [NeZero m] (b : ZMod m) (x : ℝ) (s : Bool → Bool) : Wave where
  m := m
  r := b.val
  pos := NeZero.pos m
  residue := ZMod.val_lt b
  rate := 2*|x|
  nonneg := by positivity
  sign := fun c ↦ adjustment x (s c)

theorem wave_at (m : ℕ) [NeZero m] (b : ZMod m) (x : ℝ) (s : Bool → Bool)
    (j : ℕ) (l : Bool) (h : (if (j : ZMod m) = b then
      ((x*j : ℝ) : UnitAddCircle)-turn (s true) else
      ((2*x*j : ℝ) : UnitAddCircle)-turn (s false))-turn l ∈ halfArc) :
    (encodeWave m b x s).value j = bit l := by
  have eq : j % m = b.val ↔ (j : ZMod m) = b := by
    rw [← ZMod.val_natCast,(ZMod.val_injective m).eq_iff]
  by_cases p : (j : ZMod m) = b
  · have k : (encodeWave m b x s).branch j = true := decide_eq_true (eq.mpr p)
    rw [Wave.value,k]
    rw [if_pos p] at h
    exact adjusted_parity x j (s true) l h
  have k : (encodeWave m b x s).branch j = false := decide_eq_false (mt eq.mp p)
  rw [Wave.value,k]
  rw [if_neg p] at h
  change (⌊2*(2*|x|)*j⌋₊ + adjustment x (s false)) % 2 = bit l
  have a : adjustment (2*x) (s false) = adjustment x (s false) := by
    simp only [adjustment,show 0 ≤ 2*x ↔ 0 ≤ x by constructor <;> intro i <;> linarith]
  have v := adjusted_parity (2*x) j (s false) l h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),a] at v
  exact v

end Erdos197.Limits

end

/-! ## Sample Good -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology Finset

open scoped Classical in
theorem Sampled.mem_visit {X : Type} [TopologicalSpace X] {S : Sampled X}
    {K : Set X} {j n : ℕ} :
    j ∈ S.visit n K ↔ j < n*n ∧ S.sample n j ∈ K := by
  simp only [visit,mem_filter,mem_range]

theorem Sampled.visit_null {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Ultrafilter ℕ} (S : Sampled X) (hu : Diverges U) {K : Set X}
    (k : IsCompact K) (z : S.law hu K = 0) :
    ∀ᶠ n : ℕ in U, 65536 * (S.visit n K).card ≤ n := by
  obtain ⟨G,f,g,h⟩ := S.shield hu k z (by norm_num : (0:ℝ) < 1/131072)
  filter_upwards [hu 0,(S.law_limit hu G).eventually
    (gt_mem_nhds (show (∫ x, G x ∂S.law hu) < 1/65536 by linarith))] with n p l
  have a := (S.visit_le_sumAt n f g).trans_lt l
  have y : 65536*((S.visit n K).card : ℝ) ≤ n := by
    have b := (div_lt_iff₀ p).mp a
    linarith
  exact_mod_cast y

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)]
    (hu : Diverges U)

theorem sample_good {F : S.Axis → UnitAddCircle} (cf : Continuous F)
    (ok : ∀ᵐ x ∂S.joint w hu, F x.1 - turn x.2.1 ∈ halfArc)
    (W : ℕ → Wave)
    (rule : ∀ n j : ℕ, F (S.location n j) - turn (w.color j) ∈ halfArc →
      (W n).value j = bit (w.color j)) :
    ∀ᶠ n : ℕ in U, 65536 * ((W n).errors (bit ∘ w.color) n).card ≤ n := by
  let _ : Countable S.phase := S.small
  let M := S.base.mark (label w)
  let B := {x : S.Axis × Label | F x.1 - turn x.2.1 ∉ halfArc}
  let K := ((Set.Icc (0:ℝ) 1 ×ˢ (Set.univ : Set (Fiber S.phase))) ×ˢ
    (Set.univ : Set Label)) ∩ B
  have ct : Continuous turn := continuous_of_discreteTopology
  have cb : IsClosed B := (open_halfArc.preimage ((cf.comp continuous_fst).sub
    (ct.comp (continuous_fst.comp continuous_snd)))).isClosed_compl
  have ck : IsCompact K := ((isCompact_Icc.prod isCompact_univ).prod
    isCompact_univ).inter_right cb
  have z : M.law hu K = 0 := measure_mono_null Set.inter_subset_right (ae_iff.mp ok)
  filter_upwards [hu 0,M.visit_null hu ck z] with n p h
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) h
  intro j i
  obtain ⟨m,b⟩ := Wave.mem_errors.mp i
  apply Sampled.mem_visit.mpr
  have t : (j:ℝ) < n := by exact_mod_cast m
  refine ⟨m.trans_le (Nat.le_mul_of_pos_right n (by omega)),?_,?_⟩
  · refine ⟨?_,Set.mem_univ _⟩
    refine ⟨?_,Set.mem_univ _⟩
    change (S.location n j).1 ∈ Set.Icc (0:ℝ) 1
    rw [S.location_time,Int.cast_natCast]
    exact ⟨by positivity,div_le_one_of_le₀ t.le p.le⟩
  exact fun e ↦ b (rule n j e)

end Spectrum
end Erdos197.Limits

end

/-! ## Finite Wave -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory Filter Topology

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [Countable S.phase] (g : S.phase) (v : ℝ) (r : ℚ)
    {m : ℕ} [NeZero m] (b : ZMod m) (s : Bool → Bool)

theorem signs_location (n j : ℕ) :
    signs m b g v r s (S.location n j) =
      if (j : ZMod m) = b then
        ((S.residual g v r n*j : ℝ) : UnitAddCircle)-turn (s true)
      else ((2*S.residual g v r n*j : ℝ) : UnitAddCircle)-turn (s false) := by
  have e : residueMap m (S.location n j).2.1 = (j : ZMod m) := by
    change residueMap m ((j : ℤ) • generator) = _
    rw [natCast_zsmul,map_nsmul,residue_generator,nsmul_eq_mul,mul_one]
  rw [signs,e,S.signal_location,S.signal_location,S.residual_twice]

variable [MeasurableSpace (Fiber S.phase)] [BorelSpace (Fiber S.phase)] (hu : Diverges U)

theorem finite_wave
    (ok : ∀ᵐ x ∂S.joint w hu, signs m b g v r s x.1 - turn x.2.1 ∈ halfArc) :
    ∀ᶠ n : ℕ in U, 65536 *
      ((encodeWave m b (S.residual g v r n) s).errors (bit ∘ w.color) n).card ≤ n := by
  apply S.sample_good hu (signs_continuous _ _ _ _ _ _) ok
    (fun n ↦ encodeWave m b (S.residual g v r n) s)
  intro n j i
  rw [S.signs_location] at i
  exact wave_at m b _ s j _ i

end Erdos197.Limits.Spectrum

end

/-! ## Conclusion -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

include S hu μ π in
theorem Spectrum.to_square : SquareLimit (bit ∘ w.color) U := by
  let _ : Countable S.phase := S.small
  obtain ⟨W,h⟩ := S.sections hu (μ.prod π)
  obtain ⟨g,v,r,m,i,b,s,p,a,ok⟩ := S.classified hu μ π h
  refine ⟨fun n ↦ encodeWave m b (S.residual g v r n) s,?_,S.residual_grows g v r hu p,
    S.finite_wave g v r b s hu ok⟩
  have e := (S.residual_zero g v r hu a).abs.const_mul (2:ℝ)
  rw [abs_zero,mul_zero] at e
  exact e

end Erdos197.Limits

namespace Erdos197
open MeasureTheory Limits

theorem Avoiding.approx (w : Avoiding) : SquareApprox (bit ∘ w.color) := by
  apply square_extract
  intro U hu
  let S := Limits.select U w
  let _ : Countable S.phase := S.small
  let _ : MeasurableSpace Residues := borel _
  let _ : BorelSpace Residues := ⟨rfl⟩
  let _ : MeasurableSpace (Phases S.phase) := borel _
  let _ : BorelSpace (Phases S.phase) := ⟨rfl⟩
  let μ := haarLaw Residues
  let π := haarLaw (Phases S.phase)
  let _ : μ.IsAddHaarMeasure := by unfold μ haarLaw; infer_instance
  let _ : π.IsAddHaarMeasure := by unfold π haarLaw; infer_instance
  exact S.to_square hu μ π

/-- No partition into two sets admits enumerations of both sets avoiding all
monotone three-term arithmetic progressions. -/
theorem erdos197 : ¬ Question := by
  intro h
  obtain ⟨w⟩ := question_iff_ranks.mp h
  exact no_square_approx _ w.approx

end Erdos197

end

/-- The negative answer, stated with all quantifiers over the two sets and their enumerations. -/
theorem Erdos197.erdos_197 :
    ¬ ∃ A B : Set ℕ, IsCompl A B ∧
      (∃ f : ℕ ≃ A, ¬HasMonotoneAP (Subtype.val ∘ f) 3) ∧
      (∃ g : ℕ ≃ B, ¬HasMonotoneAP (Subtype.val ∘ g) 3) :=
  Erdos197.erdos197

#print axioms Erdos197.erdos_197

/-- Any two colours and any positions injective within a colour give an ordered
monochromatic progression. This includes finite or empty colour classes. -/
theorem Erdos197.any_ranks (c : ℕ → Bool) (p : ℕ → ℕ)
    (hinj : ∀ {x y}, c x = c y → p x = p y → x = y) :
    ∃ x z y, c x = c z ∧ c y = c z ∧ x + y = 2 * z ∧ p x < p z ∧ p z < p y := by
  by_contra h
  let w : Erdos197.Avoiding :=
    ⟨c, p, hinj, fun {x z y} hx hy eq u v ↦ h ⟨x, z, y, hx, hy, eq, u, v⟩⟩
  exact Erdos197.no_square_approx _ w.approx

#print axioms Erdos197.any_ranks
