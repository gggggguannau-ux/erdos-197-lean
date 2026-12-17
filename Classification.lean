import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Topology.Piecewise
import RankOrder
import Rationality
import TimeBalance
import WidthClasses

/-! ## First Return -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A : Set Residues} {x y : Residues}

def again (A : Set Residues) (n : ℕ) := {p | p ∈ A ∧ n • generator+p ∈ A}

theorem first_return (ma : MeasurableSet A) (pos : μ A ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ μ (again A n) ≠ 0 ∧
      ∀ᵐ p ∂μ, p ∈ A → ∀ i : ℕ, 0 < i → i < n → i • generator+p ∉ A := by
  classical
  let f := (generator+·)
  have it (n : ℕ) : f^[n] = (fun p ↦ n • generator+p) := by
    funext p
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change generator + f^[n] p = _
      rw [ih,succ_nsmul]
      abel
  have g : ∃ n, 0 < n ∧ μ (again A n) ≠ 0 := by
    have h : MeasurePreserving f μ μ := measurePreserving_add_left μ generator
    obtain ⟨n,b,m⟩ := h.conservative.exists_gt_measure_inter_ne_zero ma.nullMeasurableSet pos 0
    rw [it] at m
    exact ⟨n,b,m⟩
  let n := Nat.find g
  have a (i : ℕ) : ∀ᵐ p ∂μ, p ∈ A → 0 < i → i < n → i • generator+p ∉ A := by
    by_cases e : 0 < i ∧ i < n
    · have v : μ (again A i) = 0 :=
        Classical.byContradiction fun b ↦ Nat.find_min g e.2 ⟨e.1,b⟩
      apply ae_iff.mpr
      apply measure_mono_null _ v
      intro p t
      push Not at t
      exact ⟨t.1,t.2.2.2⟩
    exact Eventually.of_forall fun _ _ l u ↦ (e ⟨l,u⟩).elim
  exact ⟨n,(Nat.find_spec g).1,(Nat.find_spec g).2,
    (ae_all_iff.mpr a).mono fun _ h b i ↦ h i b⟩

theorem Reflects.period (h : Reflects μ A) (ma : MeasurableSet A) (pos : μ A ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ μ (again A n) ≠ 0 ∧ IsShift μ A ((2*n) • generator) ∧
      ∀ᵐ p ∂μ, p ∈ again A n → ∀ j : ℕ, j < 2*n → (j • generator+p ∈ A ↔ j = 0 ∨ j = n) := by
  obtain ⟨n,l,b,t⟩ := first_return ma pos
  obtain ⟨p,i,j⟩ := nonempty_of_measure_ne_zero b
  have m := h.diff j i
  rw [add_sub_cancel_right,smul_smul] at m
  refine ⟨n,l,b,m,?_⟩
  filter_upwards [t,(measurePreserving_add_left μ (n • generator)).quasiMeasurePreserving.ae t]
    with q a f
  intro w k u
  constructor
  · intro v
    by_contra! e
    rcases lt_or_gt_of_ne e.2 with lt|gt
    · exact a w.1 k (by omega) lt v
    apply f w.2 (k-n) (by omega) (by omega)
    rwa [← add_assoc,← add_smul,Nat.sub_add_cancel gt.le]
  rintro (rfl|rfl)
  · simpa using w.1
  exact w.2

end Erdos197.Limits

end

/-! ## Period Closure -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A : Set Residues} {x y : Residues}

omit [MeasurableSpace Residues] [BorelSpace Residues] in
theorem generate_residues (x : Residues) :
    x ∈ closure (Set.range (fun n : ℕ ↦ n • generator)) := by
  rw [← saturation_eq isClosed_closure.isCompact]
  apply Set.mem_iInter.mpr
  intro n
  let r := residueMap n.factorial x
  refine ⟨r.val • generator,subset_closure ⟨r.val,rfl⟩,?_⟩
  rw [map_nsmul,residue_generator,nsmul_eq_mul,mul_one]
  simp [r]

omit [IsProbabilityMeasure μ] in
theorem IsShift.multiple (h : IsShift μ A x) (n : ℕ) : IsShift μ A (n • x) := by
  induction n with
  | zero => simp [IsShift]
  | succ n ih =>
    unfold IsShift at h ih ⊢
    filter_upwards [h,(measurePreserving_add_left μ x).quasiMeasurePreserving.ae ih] with p a b
    rw [succ_nsmul,add_assoc]
    exact b.trans a

theorem IsShift.limit (ma : MeasurableSet A) {R : Set Residues}
    (s : ∀ y ∈ R, IsShift μ A y) (m : x ∈ closure R) : IsShift μ A x := by
  have z : μ {p | p ∈ A ∧ x+p ∉ A} = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ENNReal.le_of_forall_pos_le_add
    intro ε ep _
    rw [zero_add]
    have sm := small_shift ma (measure_ne_top μ A) (show (0:ℝ) < ε by exact_mod_cast ep)
    rw [ENNReal.ofReal_coe_nnreal] at sm
    have cv : Tendsto (fun y ↦ x-y) (𝓝 x) (𝓝 0) := by
      have t : Tendsto (fun y ↦ x-y) (𝓝 x) (𝓝 (x-x)) :=
        (continuous_const.sub continuous_id).tendsto x
      rwa [sub_self] at t
    obtain ⟨y,i,t⟩ := ((mem_closure_iff_frequently.mp m).and_eventually (cv.eventually sm)).exists
    let C := {p | p ∈ A ∧ x+p ∉ A}
    let V := {p | p ∈ A ∧ x-y+p ∉ A}
    have b : C =ᵐ[μ] (y+·) ⁻¹' V := by
      filter_upwards [s y i] with p u
      apply propext
      change (p ∈ A ∧ x+p ∉ A) ↔ y+p ∈ A ∧ x-y+(y+p) ∉ A
      rw [u,← add_assoc,sub_add_cancel]
    have mv : MeasurableSet V := ma.inter ((measurable_const_add _) ma.compl)
    exact (measure_congr b).trans_le (((measurePreserving_add_left μ y).measure_preimage
      mv.nullMeasurableSet).trans_le t)
  have sub : A ≤ᵐ[μ] (x+·) ⁻¹' A := by
    apply ae_le_set.mpr
    exact z
  have eq := ae_eq_of_ae_subset_of_measure_ge sub
    ((measurePreserving_add_left μ x).measure_preimage ma.nullMeasurableSet).le
    ma.nullMeasurableSet (measure_ne_top _ _)
  exact eq.mono fun _ t ↦ (Iff.of_eq t).symm

theorem IsShift.rescale (ma : MeasurableSet A) {n : ℕ} (h : IsShift μ A (n • generator))
    (x : Residues) : IsShift μ A (n • x) := by
  have c : Continuous (fun y : Residues ↦ n • y) := continuous_const_smul n
  have m := image_closure_subset_closure_image c (Set.mem_image_of_mem _ (generate_residues x))
  refine IsShift.limit ma ?_ m
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  change IsShift μ A (n • (j • generator))
  rw [smul_comm]
  exact h.multiple j

end Erdos197.Limits

end

/-! ## One Class -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology

variable [MeasurableSpace Residues] [BorelSpace Residues]
    {μ : Measure Residues} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A : Set Residues} {x y : Residues}

variable (m : ℕ) [NeZero m]

theorem period_sample (ma : MeasurableSet A) (h : IsShift μ A (m • generator)) :
    ∀ᵐ p ∂μ, ∀ᵐ x ∂μ, x+p ∈ A ↔ (residueMap m x).val • generator+p ∈ A := by
  let F : Residues → Residues := fun x ↦ (residueMap m x).val • generator
  have cf : Continuous F :=
    (continuous_of_discreteTopology (f := fun r : ZMod m ↦ r.val • generator)).comp
      (residue_continuous m)
  have w : MeasurableSet {t : Residues × Residues | t.1+t.2 ∈ A ↔ F t.1+t.2 ∈ A} :=
    MeasurableSet.iff ((continuous_fst.add continuous_snd).measurable ma)
      (((cf.comp continuous_fst).add continuous_snd).measurable ma)
  apply (Measure.ae_ae_comm w).mp
  apply Eventually.of_forall
  intro x
  obtain ⟨z,i⟩ := (rescale_range m (residueMap m x).val x).mp (by simp)
  have t : F x + m • z = x := i
  filter_upwards [(measurePreserving_add_left μ (F x)).quasiMeasurePreserving.ae
    (h.rescale ma z)] with p j
  rw [show x+p = m • z+(F x+p) by rw [← add_assoc,add_comm (m • z),t]]
  exact j

omit [MeasurableSpace Residues] [BorelSpace Residues] in
theorem half_mod (n : ℕ) [NeZero n] [NeZero (2*n)] (x : Residues) :
    ((residueMap (2*n) x).val = 0 ∨ (residueMap (2*n) x).val = n) ↔ residueMap n x = 0 := by
  let r := (residueMap (2*n) x).val
  have b : r < 2*n := ZMod.val_lt _
  have e : residueMap (2*n) x = residueMap (2*n) (r • generator) := by
    rw [map_nsmul,residue_generator,nsmul_eq_mul,mul_one]
    simp [r]
  have f := residue_refine (dvd_mul_left n 2) e
  rw [map_nsmul,residue_generator,nsmul_eq_mul,mul_one] at f
  rw [f,ZMod.natCast_eq_zero_iff]
  change (r = 0 ∨ r = n) ↔ n ∣ r
  constructor
  · rintro (a|a) <;> simp [a]
  rintro ⟨j,hj⟩
  have t : j < 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
    rw [← hj,mul_comm n 2]
    exact b
  have a : j = 0 ∨ j = 1 := by omega
  rcases a with rfl|rfl
  · exact .inl (by simpa only [mul_zero] using hj)
  exact .inr (by simpa only [mul_one] using hj)

theorem Reflects.one_class (h : Reflects μ A) (ma : MeasurableSet A) (pos : μ A ≠ 0) :
    ∃ (n : ℕ) (_i : NeZero n) (r : ZMod n), A =ᵐ[μ] {x | residueMap n x = r} := by
  obtain ⟨n,b,u,p,l⟩ := h.period ma pos
  let _ : NeZero n := ⟨b.ne'⟩
  obtain ⟨y,i,d,t⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae u
    (ae_restrict_of_ae (l.and (period_sample _ ma p)))
  have a : ∀ᵐ x ∂μ, x+y ∈ A ↔ residueMap n x = 0 := by
    filter_upwards [t] with x k
    exact k.trans ((d i _ (ZMod.val_lt _)).trans (half_mod n x))
  refine ⟨n,inferInstance,residueMap n y,?_⟩
  filter_upwards [(measurePreserving_add_right μ (-y)).quasiMeasurePreserving.ae a] with z j
  rw [neg_add_cancel_right,map_add,map_neg,← sub_eq_add_neg,sub_eq_zero] at j
  exact propext j

end Erdos197.Limits

end

/-! ## One Residue -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem one_residue {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W) (c : Bool) :
    let _ : Countable S.phase := S.small
    ∃ (g : S.phase) (v : ℝ) (r : ℚ) (n : ℕ) (_i : NeZero n) (j : ZMod n),
      0 < speed g ∧ (r : ℝ) = S.standard g ∧
      ∀ᵐ p ∂μ, (residueMap n p = j → ∃ a, MovingColour (S.labels w hu) π W c p g a v) ∧
        (residueMap n p ≠ j → ∃ a, MovingColour (S.labels w hu) π W c p (2 • g) a v) := by
  intro small
  obtain ⟨D,G,v,f,m,_⟩ := S.directions hu μ π h c
  obtain ⟨q,i,t⟩ := f.largest
  let A := {p | p ∈ D ∧ G p = G q}
  have a : MeasurableSet A := f.meas _
  have good := S.rational_directions hu μ π h
  have l := f.two i t
  have y (p) (d : p ∈ D) (e : G p = G q ∨ (G p = 2 • G q ∧ G (2 • q-p) = 2 • G q))
      (z : p ∉ A) : ∃ a, MovingColour (S.labels w hu) π W c p (2 • G q) a v := by
    rw [← (e.resolve_left (fun b ↦ z ⟨d,b⟩)).1]
    exact m p d
  by_cases z : μ A = 0
  · have off : ∀ᵐ p ∂μ, p ∉ A := by simpa [ae_iff] using z
    obtain ⟨p,d,e,b,k⟩ := (f.full.and (l.and (off.and good))).exists
    obtain ⟨a',x⟩ := y p d e b
    obtain ⟨r,s⟩ := k _ _ _ _ x
    refine ⟨_,v,r,1,inferInstance,0,x.motion.pos,s,?_⟩
    filter_upwards [f.full,l,off] with p' d' e' b'
    exact ⟨fun _ ↦ y p' d' e' b',fun no ↦ (no (Subsingleton.elim _ _)).elim⟩
  obtain ⟨n,j,b,u⟩ := (f.reflects q t).one_class a z
  obtain ⟨p,⟨d,e⟩,k⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae z (ae_restrict_of_ae good)
  obtain ⟨a',x⟩ := m p d
  rw [e] at x
  obtain ⟨r,s⟩ := k _ _ _ _ x
  refine ⟨_,v,r,n,j,b,x.motion.pos,s,?_⟩
  filter_upwards [f.full,l,u] with p' d' e' a''
  have eq : p' ∈ A ↔ residueMap n p' = b := Iff.of_eq a''
  refine ⟨?_,fun no ↦ y p' d' e' (fun i ↦ no (eq.mp i))⟩
  intro h'
  rw [← (eq.mpr h').2]
  exact m p' d'

end Erdos197.Limits.Spectrum

end

/-! ## Kernel Path -/

noncomputable section
namespace Erdos197.Limits.Spectrum

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))

theorem read_rate {r : ℚ} {g : S.phase} (u : (r : ℝ) = S.standard g)
    {p : Residues} {d : Phases S.phase} (m : (p,d) ∈ S.offsets) :
    evaluate g d = evaluate r p := by
  let A := {x : Fiber S.phase | evaluate g x.2 = evaluate r x.1}
  have ca : IsClosed A := isClosed_eq ((evaluate_continuous g).comp continuous_snd)
    ((evaluate_continuous r).comp continuous_fst)
  have sub : ↑(AddSubgroup.zmultiples (generator,toPhase S.standard)) ⊆ A := by
    rintro _ ⟨n,rfl⟩
    change evaluate g (n • toPhase S.standard) = evaluate r (n • generator)
    rw [map_zsmul,map_zsmul]
    change n • (S.standard g : UnitAddCircle) = n • ((r : ℝ) : UnitAddCircle)
    rw [u]
  exact (show (p,d) ∈ A from closure_minimal sub ca m)

theorem in_offsets {p : Residues} {d : Phases S.phase} {c : Bool}
    (m : (p,d) ∈ S.allowed c) : (p,d) ∈ S.offsets := by
  rw [← SetLike.mem_coe,S.all_offsets c]
  exact .inl m

theorem kernel_path {g : S.phase} {r : ℚ} (u : (r : ℝ) = S.standard g)
    {d : Phases S.phase} (m : (0,d) ∈ S.offsets) :
    ∃ J : ℝ →+ Phases S.phase, Continuous J ∧
      (∀ t, evaluate g (J t) = 0) ∧ d ∈ closure (Set.range J) := by
  obtain ⟨L,_,one⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule ℚ ℝ) →ₗ[ℚ] ℚ) (show (1 : ℝ) ∉ (⊥ : Submodule ℚ ℝ) by simp) 1
  let B : S.phase →+ ℝ :=
    { toFun := fun i ↦ S.standard i - (L (S.standard i) : ℝ)
      map_zero' := by simp
      map_add' := by intros; simp only [map_add,Rat.cast_add]; abel }
  have z : B g = 0 := by
    have a : L (r : ℝ) = r := by
      simpa [one] using L.map_smul r (1:ℝ)
    change S.standard g - (L (S.standard g) : ℝ) = 0
    rw [← u,a,sub_self]
  let J := winding B
  refine ⟨J,winding_continuous _,fun t ↦ ?_,?_⟩
  · rw [show J = winding B from rfl,winding_eval,z,zero_mul,AddCircle.coe_zero]
  have mem : (0,d) ∈ (AddSubgroup.zmultiples ((0 : Residues),J 1)).topologicalClosure := by
    apply orbit_member
    intro a i v
    change melody (evaluate a (0 : Residues) + evaluate i (winding B 1)) = 1 at v
    rw [map_zero,zero_add,winding_eval,mul_one] at v
    have l := melody_inj (v.trans (show melody 0 = 1 by simp).symm)
    obtain ⟨n,f⟩ := (AddCircle.coe_eq_zero_iff 1).mp l
    rw [zsmul_eq_mul,mul_one] at f
    change (n : ℝ) = S.standard i - (L (S.standard i) : ℝ) at f
    have eq : (((n : ℚ) + L (S.standard i) : ℚ) : ℝ) = S.standard i := by
      push_cast
      linarith
    have ev := S.read_rate eq m
    change melody (evaluate a (0 : Residues) + evaluate i d) = 1
    rw [ev,map_zero,map_zero,add_zero]
    simp
  have sub : (AddSubgroup.zmultiples ((0 : Residues),J 1) : Set (Fiber S.phase)) ⊆
      Prod.snd ⁻¹' closure (Set.range J) := by
    rintro _ ⟨n,rfl⟩
    apply subset_closure
    exact ⟨n • (1:ℝ),map_zsmul J _ _⟩
  exact (show (0,d) ∈ Prod.snd ⁻¹' closure (Set.range J) from
    closure_minimal sub (isClosed_closure.preimage continuous_snd) mem)

end Erdos197.Limits.Spectrum

end

/-! ## Half Shift -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

def turn (s : Bool) : UnitAddCircle := if s then 0 else ((1/2:ℝ) : UnitAddCircle)

theorem half_turn_twice : ((1/2:ℝ) : UnitAddCircle) + ((1/2:ℝ) : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_add,show (1:ℝ)/2+1/2 = 1 by norm_num,AddCircle.coe_period]

theorem two_ends {z a : UnitAddCircle}
    (l : ∀ x : ℝ, z-a = (x : UnitAddCircle) → x ∈ Set.Ioo (1/2) 1 → False)
    (r : ∀ x : ℝ, z-(a+((1/2:ℝ) : UnitAddCircle)) = (x : UnitAddCircle) →
      x ∈ Set.Ioo (1/2) 1 → False) : ∃ s : Bool, a = z+turn s := by
  obtain ⟨x,p,q,e⟩ := circle_lift (z-a)
  rcases p.eq_or_lt with h|h
  · subst x
    rw [AddCircle.coe_zero] at e
    exact ⟨true,by simpa [turn] using (sub_eq_zero.mp e.symm).symm⟩
  rcases lt_trichotomy x (1/2) with t|t|t
  · exfalso
    refine r (x+1/2) ?_ ⟨by linarith,by linarith⟩
    rw [← sub_sub,← e,AddCircle.coe_add]
    have w : -((1/2:ℝ) : UnitAddCircle) = ((1/2:ℝ) : UnitAddCircle) :=
      neg_eq_of_add_eq_zero_right half_turn_twice
    rw [sub_eq_add_neg,w]
  · subst x
    refine ⟨false,?_⟩
    have n := sub_eq_iff_eq_add.mp e.symm
    rw [n,show turn false = ((1/2:ℝ) : UnitAddCircle) from rfl,
      add_right_comm,half_turn_twice,zero_add]
  exact (l x e.symm ⟨t,q⟩).elim

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

omit [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] in
theorem phase_end [Countable S.phase] {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W)
    (p : Residues) {c : Bool}
    (cross : ∀ i d, (p,d) ∈ S.allowed i → Cross (S.labels w hu) π i p p d)
    {g : S.phase} {a v : ℝ} {r : ℚ} (u : (r : ℝ) = S.standard g)
    (x : MovingColour (S.labels w hu) π W c p g a v)
    (y : ∃ j b u, MovingColour (S.labels w hu) π W (!c) p j b u) :
    ∃ s, (a : UnitAddCircle) = evaluate r p+turn s := by
  obtain ⟨j,b,v',y⟩ := y
  obtain ⟨eq,ab⟩ := x.opposite y h
  subst j
  obtain ⟨A,R,f⟩ := x.frame h
  obtain ⟨B,T,t⟩ := y.frame h
  obtain ⟨d,i⟩ := S.allowed_residue c p
  obtain ⟨d',i'⟩ := S.allowed_residue (!c) p
  apply two_ends
  · intro k e m
    refine f.stripe.excludes_high f.order ((cross c d i).aligned f f rfl) ?_ m
    rwa [S.read_rate u (S.in_offsets i)]
  intro k e m
  refine t.stripe.excludes_high t.order ((cross (!c) d' i').aligned t t rfl) ?_ m
  rwa [S.read_rate u (S.in_offsets i'),ab]

end Spectrum
end Erdos197.Limits

end

/-! ## Closed Ranks -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Line

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    {g : H} {a : UnitAddCircle} {k : Phases H} {x y : ℝ}
    {A : Set (Phases H)} {R : Phases H → ℝ}
    {d D : Phases H} {c u : ℝ}
    {B : Set (Phases H)} {T : Phases H → ℝ}

variable [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

theorem closed_ranks (o : PhaseOrder B T) {V : Set (Phases H)}
    (r : ∀ b ∈ V, RanksBelow μ A B R T b) (m : d ∈ closure V) :
    RanksBelow μ A B R T d := by
  have dom (a : Phases H) : μ.map (fun x ↦ x+x-a) ≤ μ := by
    simpa only [two_smul] using (twice_phase_map μ a).le
  have cut (q : ℚ) : ∀ᵐ x ∂μ, ¬((x ∈ A ∧ R x < q) ∧
      (x+x-d ∈ B ∧ (q:ℝ) < T (x+x-d))) := by
    let C := {k | k ∈ B ∧ (q:ℝ) < T k}
    let L := {k | k ∈ A ∧ R k < q}
    have mc : MeasurableSet C := o.meas.inter (measurableSet_lt measurable_const o.rank)
    have a (b) (i : b ∈ V) : μ {x | x ∈ L ∧ x+x-b ∈ C} = 0 := by
      have h := r b i
      unfold RanksBelow at h
      simp only [two_smul] at h
      apply measure_mono_null _ (ae_iff.mp h)
      intro x t f
      exact (f t.1.1 t.2.1).not_gt (t.1.2.trans t.2.2)
    have e := closed_offsets mc (measure_ne_top μ _) dom a m
    exact ae_iff.mpr (measure_mono_null (fun _ t ↦ Classical.byContradiction t) e)
  unfold RanksBelow
  simp only [two_smul]
  filter_upwards [ae_all_iff.mpr cut] with k h
  intro i j
  by_contra! lt
  obtain ⟨q,l,u⟩ := exists_rat_btwn lt
  exact h q ⟨⟨i,l⟩,j,u⟩

theorem Striped.adjust_closure (s : Striped μ B T g a) (o : PhaseOrder B T)
    {J : ℝ →+ Phases H} (cj : Continuous J) (e : ∀ t, evaluate g (J t) = 0)
    (r : RanksBelow μ A B R T d) (m : D-d ∈ closure (Set.range J)) :
    RanksBelow μ A B R T D := by
  have v : D ∈ closure ((fun b ↦ d+b) '' Set.range J) := by
    have i := image_closure_subset_closure_image (show Continuous (fun b ↦ d+b) from continuous_const.add continuous_id)
      (Set.mem_image_of_mem (fun b ↦ d+b) m)
    simpa only [show d+(D-d) = D by abel] using i
  refine closed_ranks o ?_ v
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  let K : ℝ →+ Phases H :=
    { toFun := fun x ↦ J (t*x)
      map_zero' := by rw [mul_zero,map_zero]
      map_add' := by intros; rw [mul_add,map_add] }
  have ck : Continuous K := cj.comp (continuous_const.mul continuous_id)
  have q := s.parallel_rank o ck (fun x ↦ e (t*x))
  have h := (twice_preserving μ (d+J t)).quasiMeasurePreserving.ae q
  unfold RanksBelow at r ⊢
  filter_upwards [r,h] with k l b
  intro i j
  have z := b j
  rw [show K 1 = J t by change J (t*1) = _; rw [mul_one],
    show 2 • k-(d+J t)+J t = 2 • k-d by abel] at z
  exact z.2.symm.trans_le (l i z.1)

end Erdos197.Limits

end

/-! ## Compare Centered -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

variable [Countable S.phase] {p q : Residues} {c : Bool} {g : S.phase}
    {a b v : ℝ} {r : ℚ} {A B : Set (Phases S.phase)} {R T : Phases S.phase → ℝ}
    {d f : Phases S.phase}

theorem compare_centered (u : (r : ℝ) = S.standard g)
    (x : Frame (S.labels w hu) π c p g a v A R)
    (y : Frame (S.labels w hu) π c q g b v B T)
    (cross : ∀ j, (2 • p-q,j) ∈ S.allowed c → Cross (S.labels w hu) π c p q j)
    (h : (p,d) ∈ S.offsets) (k : (q,f) ∈ S.offsets) :
    RanksBelow π A B R T (2 • d-f) := by
  obtain ⟨j,i⟩ := S.choose_offset c p q
  have m : (0,2 • d-f-j) ∈ S.offsets := by
    have z := S.offsets.sub_mem (S.offsets.sub_mem (S.offsets.nsmul_mem h 2) k)
      (S.in_offsets i)
    change (2 • p-q-(2 • p-q),2 • d-f-j) ∈ S.offsets at z
    rwa [sub_self] at z
  obtain ⟨J,cj,e,m⟩ := S.kernel_path u m
  exact y.stripe.adjust_closure y.order cj e ((cross j i).aligned x y rfl) m

omit [IsProbabilityMeasure π] in
theorem centered_support (u : (r : ℝ) = S.standard g)
    (x : Frame (S.labels w hu) π c p g a v A R)
    (h : (p,d) ∈ S.offsets)
    {s : Bool} (t : (a : UnitAddCircle) = evaluate r p+turn s) :
    ∀ᵐ k ∂π, k+d ∈ A ↔ k ∈ stripeSet g (turn s) := by
  filter_upwards [(measurePreserving_add_right π d).quasiMeasurePreserving.ae
    x.stripe.support] with k l
  refine (Iff.of_eq l).trans ?_
  change evaluate g (k+d)-(a : UnitAddCircle) ∈ halfArc ↔ evaluate g k-turn s ∈ halfArc
  rw [map_add,S.read_rate u h,t,add_comm (evaluate r p),add_sub_add_right_eq_sub]

end Erdos197.Limits.Spectrum

end

/-! ## Double Event -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter Topology

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A : Set (Phases H)}

theorem double_event (m : MeasurableSet A) (nz : μ A ≠ 0)
    (e : ∀ᵐ k ∂μ, 2 • k ∈ A ↔ k ∈ A) : ∀ᵐ k ∂μ, k ∈ A := by
  have db : MeasurePreserving (fun k : Phases H ↦ 2 • k) μ μ := by
    simpa only [sub_zero] using twice_preserving μ 0
  let V (v : ℝ) := {k | k ∈ A ∧ flow v + k ∉ A}
  have step (v : ℝ) : μ (V (2*v)) = μ (V v) := by
    have mv : MeasurableSet (V (2*v)) :=
      m.inter ((measurable_const_add _) m.compl)
    rw [← db.measure_preimage mv.nullMeasurableSet]
    apply measure_congr
    filter_upwards [e,(measurePreserving_add_left μ (flow v)).quasiMeasurePreserving.ae e]
      with k t u
    apply propext
    change (2 • k ∈ A ∧ flow (2*v) + 2 • k ∉ A) ↔ k ∈ A ∧ flow v + k ∉ A
    rw [two_mul,map_add,show flow v + flow v = 2 • (flow v : Phases H) by rw [two_smul],
      ← smul_add,t,u]
  have miss (v : ℝ) : μ (V v) = 0 := by
    have r (n : ℕ) : μ (V v) = μ (V ((1/2:ℝ)^n*v)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih,← step ((1/2:ℝ)^(n+1)*v),pow_succ]
        rw [show 2*((1/2:ℝ)^n*(1/2)*v) = (1/2:ℝ)^n*v by ring]
    have cv : Tendsto (fun n : ℕ ↦ flow (H := H) ((1/2:ℝ)^n*v)) atTop (𝓝 0) := by
      have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).mul_const v
      simpa only [Function.comp_def,zero_mul,map_zero] using
        ((flow_continuous (H := H)).tendsto _).comp t
    apply nonpos_iff_eq_zero.mp
    apply ENNReal.le_of_forall_pos_le_add
    intro ε ep _
    rw [zero_add]
    have sm := small_shift m (measure_ne_top μ A) (show (0:ℝ) < ε by exact_mod_cast ep)
    rw [ENNReal.ofReal_coe_nnreal] at sm
    obtain ⟨n,t⟩ := (cv.eventually sm).exists
    exact (r n).trans_le t
  let F := A.indicator (fun _ ↦ (1:ℂ))
  have i : Integrable F μ := (integrable_const _).indicator m
  have bd : ∀ᵐ k ∂μ, ‖F k‖ ≤ 1 :=
    Eventually.of_forall fun k ↦ by by_cases h : k ∈ A <;> simp [F,h]
  have inv (v : ℝ) : ∀ᵐ k ∂μ, F (k + flow v) = F k := by
    have n (w : ℝ) : ∀ᵐ k ∂μ, k ∈ A → flow w+k ∈ A := by
      simpa only [ae_iff,not_forall,exists_prop,V] using miss w
    filter_upwards [n v,(measurePreserving_add_left μ (flow v)).quasiMeasurePreserving.ae
      (n (-v))] with k a b
    rw [map_neg,neg_add_cancel_left] at b
    have s : k+flow v ∈ A ↔ k ∈ A := by rw [add_comm]; exact ⟨b,a⟩
    by_cases j : k ∈ A <;> simp [F,s,j]
  have f := flow_invariant i bd zero_lt_one inv
  obtain ⟨x,hx,t⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae nz (ae_restrict_of_ae f)
  filter_upwards [f] with y w
  by_contra ne
  have g := w.trans t.symm
  simp [F,hx,ne] at g

end Erdos197.Limits

end

/-! ## Double Clash -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {μ : Measure (Phases H)} [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    {A B : Set (Phases H)} {R T : Phases H → ℝ} {d f : Phases H}

theorem doubled_clash (m : MeasurableSet A) (mr : Measurable R) (mt : Measurable T)
    (v : Varies μ A R) (cov : ∀ᵐ k ∂μ, k ∈ A ∨ k ∈ B)
    (aa : RanksBelow μ A A R R 0) (ab : RanksBelow μ A B R T 0)
    (ba : RanksBelow μ B A T R 0) (bb : RanksBelow μ B B T T 0) : False := by
  classical
  let F := fun k ↦ if k ∈ A then R k else T k
  have mf : Measurable F := Measurable.ite m mr mt
  have db : MeasurePreserving (fun k : Phases H ↦ 2 • k) μ μ := by
    simpa only [sub_zero] using twice_preserving μ 0
  have eq : ∀ᵐ k ∂μ, F (2 • k) = F k := by
    refine preserving_eq_of_le db mf ?_
    unfold RanksBelow at aa ab ba bb
    simp only [sub_zero] at aa ab ba bb
    filter_upwards [aa,ab,ba,bb,cov,db.quasiMeasurePreserving.ae cov] with k a b c j i l
    unfold F
    by_cases u : k ∈ A
    · rw [if_pos u]
      split
      · exact a u (by assumption)
      exact b u (l.resolve_left (by assumption))
    rw [if_neg u]
    split
    · exact c (i.resolve_left u) (by assumption)
    exact j (i.resolve_left u) (l.resolve_left (by assumption))
  obtain ⟨q,l,r⟩ := v.cut
  let E := {k | F k < q}
  have em : MeasurableSet E := measurableSet_lt mf measurable_const
  have ne : μ E ≠ 0 := by
    intro z
    apply l
    apply measure_mono_null _ z
    intro k i
    change F k < q
    rw [show F k = R k by simp [F,i.1]]
    exact i.2
  have p : ∀ᵐ k ∂μ, 2 • k ∈ E ↔ k ∈ E := by
    filter_upwards [eq] with k e
    change F (2 • k) < q ↔ F k < q
    rw [e]
  obtain ⟨k,⟨ak,u⟩,i⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae r
    (ae_restrict_of_ae (double_event em ne p))
  change F k < q at i
  rw [show F k = R k by simp [F,ak]] at i
  exact u.not_gt i

omit [Module ℚ H] [Countable H] [IsProbabilityMeasure μ] in
theorem RanksBelow.recenter (r : RanksBelow μ A B R T (2 • d-f)) :
    RanksBelow μ ((·+d) ⁻¹' A) ((·+f) ⁻¹' B) (fun k ↦ R (k+d)) (fun k ↦ T (k+f)) 0 := by
  unfold RanksBelow at r ⊢
  filter_upwards [(measurePreserving_add_right μ d).quasiMeasurePreserving.ae r] with k i
  rw [show 2 • (k+d)-(2 • d-f) = 2 • k-0+f by rw [smul_add]; abel] at i
  exact i

end Erdos197.Limits

end

/-! ## One Turn -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

section
variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]
    [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {A : Set (Phases H)} {R : Phases H → ℝ}

omit [Module ℚ H] [Countable H] [IsProbabilityMeasure π] in
theorem Varies.shift (v : Varies π A R) (d : Phases H) :
    Varies π ((·+d) ⁻¹' A) (fun k ↦ R (k+d)) := by
  rintro ⟨r,n⟩
  refine v ⟨r,?_⟩
  filter_upwards [(measurePreserving_add_right π (-d)).quasiMeasurePreserving.ae n] with k i
  simpa only [Set.mem_preimage,neg_add_cancel_right] using i

theorem turn_covers {g : H} (p : 0 < speed g) {s t : Bool} (b : s ≠ t) :
    ∀ᵐ k ∂π, k ∈ stripeSet g (turn s) ∨ k ∈ stripeSet g (turn t) := by
  have f : turn t = turn s + ((1/2:ℝ) : UnitAddCircle) := by
    cases s <;> cases t
    · exact (b rfl).elim
    · exact half_turn_twice.symm
    · exact (zero_add _).symm
    exact (b rfl).elim
  rw [f]
  filter_upwards [stripe_complement π p (turn s)] with k h
  exact or_iff_not_imp_left.mpr h

end
namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

variable [Countable S.phase] {p q : Residues} {c : Bool} {g : S.phase}
    {a b v : ℝ} {r : ℚ} {A B : Set (Phases S.phase)} {R T : Phases S.phase → ℝ}
    {d f : Phases S.phase}


theorem one_turn (u : (r : ℝ) = S.standard g)
    (x : Frame (S.labels w hu) π c p g a v A R)
    (y : Frame (S.labels w hu) π c q g b v B T)
    (pp : ∀ j, (2 • p-p,j) ∈ S.allowed c → Cross (S.labels w hu) π c p p j)
    (pq : ∀ j, (2 • p-q,j) ∈ S.allowed c → Cross (S.labels w hu) π c p q j)
    (qp : ∀ j, (2 • q-p,j) ∈ S.allowed c → Cross (S.labels w hu) π c q p j)
    (qq : ∀ j, (2 • q-q,j) ∈ S.allowed c → Cross (S.labels w hu) π c q q j)
    {s t : Bool} (i : (a : UnitAddCircle) = evaluate r p+turn s)
    (j : (b : UnitAddCircle) = evaluate r q+turn t) : s = t := by
  by_contra ne
  obtain ⟨d,h⟩ := S.allowed_residue c p
  obtain ⟨f,k⟩ := S.allowed_residue c q
  have m := S.in_offsets h
  have n := S.in_offsets k
  have l := S.centered_support hu π u x m i
  have z := S.centered_support hu π u y n j
  have w := (x.stripe.varies x.order.meas x.order.rank).shift d
  refine doubled_clash ((measurable_add_const d) x.order.meas)
    (x.order.rank.comp (measurable_add_const d)) (y.order.rank.comp (measurable_add_const f))
    w ?_ (S.compare_centered hu π u x x pp m m).recenter
    (S.compare_centered hu π u x y pq m n).recenter
    (S.compare_centered hu π u y x qp n m).recenter
    (S.compare_centered hu π u y y qq n n).recenter
  filter_upwards [l,z,turn_covers (π := π) x.stripe.pos ne] with k' a' b' o
  exact o.imp a'.mpr b'.mpr

end Spectrum
end Erdos197.Limits

end

/-! ## Orientation -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem orientation [Countable S.phase] {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W)
    {g : S.phase} (c : Bool) (v : ℝ) {r : ℚ} (u : (r : ℝ) = S.standard g) :
    ∃ s : Bool, ∀ᵐ p ∂μ, ∀ a, MovingColour (S.labels w hu) π W c p g a v →
      (a : UnitAddCircle) = evaluate r p+turn s := by
  obtain ⟨P,m,k⟩ := S.crossing hu μ π
  let M (p : Residues) := ∃ j b t, MovingColour (S.labels w hu) π W (!c) p j b t
  have w' : ∀ᵐ p ∂μ, M p := (S.both_moving hu μ π h).mono fun _ b ↦ b (!c)
  have e (p) (i : P p) (j : M p) (a : ℝ)
      (x : MovingColour (S.labels w hu) π W c p g a v) :
      ∃ s, (a : UnitAddCircle) = evaluate r p+turn s := by
    refine S.phase_end hu μ π h p ?_ u x j
    intro l d z
    apply k p p i i l d
    rwa [two_smul,add_sub_cancel_right]
  by_cases b : ∃ p, P p ∧ M p ∧ ∃ a, MovingColour (S.labels w hu) π W c p g a v
  · obtain ⟨p,i,j,a,x⟩ := b
    obtain ⟨s,z⟩ := e p i j a x
    obtain ⟨A,R,f⟩ := x.frame h
    refine ⟨s,?_⟩
    filter_upwards [m,w'] with q l n
    intro a' y
    obtain ⟨t,z'⟩ := e q l n a' y
    obtain ⟨B,T,f'⟩ := y.frame h
    have eq := S.one_turn hu π u f f' (k p p i i c) (k p q i l c)
      (k q p l i c) (k q q l l c) z z'
    rwa [eq]
  refine ⟨true,?_⟩
  filter_upwards [m,w'] with p i j
  exact fun a x ↦ (b ⟨p,i,j,a,x⟩).elim

end Erdos197.Limits.Spectrum

end

/-! ## Prediction -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

variable {H : Type} [AddCommGroup H] [Module ℚ H] [Countable H]

def signal (g : H) (v : ℝ) (r : ℚ) (s : Bool) (x : ℝ × Fiber H) : UnitAddCircle :=
  evaluate g x.2.2 - evaluate r x.2.1 - ((speed g*(v*x.1) : ℝ) : UnitAddCircle) - turn s

theorem signal_continuous (g : H) (v : ℝ) (r : ℚ) (s : Bool) :
    Continuous (signal g v r s) := by
  have a : Continuous (fun x : ℝ × Fiber H ↦ evaluate g x.2.2) :=
    (evaluate_continuous g).comp (continuous_snd.comp continuous_snd)
  have b : Continuous (fun x : ℝ × Fiber H ↦ evaluate r x.2.1) :=
    (evaluate_continuous r).comp (continuous_fst.comp continuous_snd)
  exact ((a.sub b).sub ((AddCircle.continuous_mk' (1:ℝ)).comp
    (continuous_const.mul (continuous_const.mul continuous_fst)))).sub continuous_const

def signs (n : ℕ) [NeZero n] (j : ZMod n) (g : H) (v : ℝ) (r : ℚ) (s : Bool → Bool)
    (x : ℝ × Fiber H) : UnitAddCircle :=
  if residueMap n x.2.1 = j then signal g v r (s true) x
  else signal (2 • g) v (2*r) (s false) x

theorem signs_continuous (n : ℕ) [NeZero n] (j : ZMod n) (g : H)
    (v : ℝ) (r : ℚ) (s : Bool → Bool) :
    Continuous (signs n j g v r s) := by
  let A := {x : ℝ × Fiber H | residueMap n x.2.1 = j}
  have c : IsClopen A :=
    (show IsClopen ({j} : Set (ZMod n)) from ⟨isClosed_discrete _,isOpen_discrete _⟩).preimage
      ((residue_continuous n).comp (continuous_fst.comp continuous_snd))
  classical
  have h : signs n j g v r s = A.piecewise (signal g v r (s true))
      (signal (2 • g) v (2*r) (s false)) := by
    funext x
    simp [signs,Set.piecewise,A]
  rw [h]
  apply Continuous.piecewise _ (signal_continuous _ _ _ _) (signal_continuous _ _ _ _)
  rw [c.frontier_eq]
  exact Set.eqOn_empty _ _

variable [MeasurableSpace Residues] [MeasurableSpace (Phases H)] [BorelSpace (Phases H)]
    {π : Measure (Phases H)} [IsProbabilityMeasure π] [π.IsAddHaarMeasure]
    {κ : Kernel (ℝ × Fiber H) Label} [IsMarkovKernel κ]
    {W : Set (ℝ × Fiber H)} {g : H} {a v : ℝ} {p : Residues}

theorem MovingColour.signal_valid (x : MovingColour κ π W true p g a v)
    {r : ℚ} {s : Bool} (e : (a : UnitAddCircle) = evaluate r p+turn s) :
    ∀ᵐ t ∂positiveTime, ∀ᵐ k ∂π, ∀ c, 0 < share κ c (t,p,k) →
      signal g v r s (t,p,k) - turn c ∈ halfArc := by
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [x.exact_share] with t h
  intro pt
  let b := ((a+speed g*(v*t) : ℝ) : UnitAddCircle)
  filter_upwards [h pt,stripe_complement π x.motion.pos b] with k z m
  have y : signal g v r s (t,p,k) = evaluate g k-b := by
    unfold signal b
    simp only [AddCircle.coe_add,e]
    abel
  intro c l
  rw [y]
  cases c
  · have o : k ∉ stripeSet g b := by
      intro i
      have f : share κ true (t,p,k) = 1 := z.trans (Set.indicator_of_mem i _)
      have w : share κ true (t,p,k) + share κ false (t,p,k) = 1 := share_add κ true _
      linarith
    rw [show turn false = ((1/2:ℝ) : UnitAddCircle) from rfl,sub_sub]
    exact m o
  rw [show turn true = 0 from rfl,sub_zero]
  by_contra n
  exact l.ne' (z.trans (Set.indicator_of_notMem (show k ∉ stripeSet g b from n) _))

end Erdos197.Limits

end

/-! ## Joint Signs -/

noncomputable section
namespace Erdos197.Limits
open MeasureTheory ProbabilityTheory Filter

theorem combine_rows {P K : Type} [MeasurableSpace P] [MeasurableSpace K]
    {τ : Measure ℝ} [SFinite τ] {μ : Measure P} [SFinite μ]
    {π : Measure K} [SFinite π] {V : ℝ × P × K → Prop}
    (m : MeasurableSet {x | V x})
    (h : ∀ᵐ p ∂μ, ∀ᵐ t ∂τ, ∀ᵐ k ∂π, V (t,p,k)) :
    ∀ᵐ x ∂τ.prod (μ.prod π), V x := by
  have c : MeasurableSet {x : ℝ × P | ∀ᵐ k ∂π, V (x.1,x.2,k)} := by
    have d : MeasurableSet {y : (ℝ × P) × K | V (y.1.1,y.1.2,y.2)} :=
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) m
    simp only [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left d.compl) measurable_const
  apply (Measure.ae_prod_iff_ae_ae m).mpr
  filter_upwards [(Measure.ae_ae_comm c).mpr h] with t f
  exact (Measure.ae_prod_iff_ae_ae
    (show MeasurableSet {y : P × K | V (t,y)} from
      (measurable_const.prodMk measurable_id) m)).mpr f

theorem colour_positive {X : Type} [MeasurableSpace X] (κ : Kernel X Label)
    [IsMarkovKernel κ] (x : X) : ∀ᵐ l ∂κ x, 0 < share κ l.1 x := by
  have u (c : Bool) : ∀ᵐ l ∂κ x, l.1 = c → 0 < share κ c x := by
    by_cases p : 0 < share κ c x
    · exact Eventually.of_forall fun _ _ ↦ p
    have z : κ x (shade c) = 0 := (measureReal_eq_zero_iff).mp
      (le_antisymm (le_of_not_gt p) (share_bounds κ c x).1)
    exact (measure_eq_zero_iff_ae_notMem.mp z).mono fun _ i j ↦ (i j).elim
  exact (ae_all_iff.mpr u).mono fun l v ↦ v l.1 rfl

namespace Spectrum
variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem joint_signs [Countable S.phase]
    {F : S.Axis → UnitAddCircle} (cf : Continuous F)
    (v : ∀ᵐ p ∂μ, ∀ᵐ t ∂positiveTime, ∀ᵐ k ∂π, ∀ c, 0 < share (S.labels w hu) c (t,p,k) →
      F (t,p,k) - turn c ∈ halfArc) :
    ∀ᵐ x ∂S.joint w hu, F x.1 - turn x.2.1 ∈ halfArc := by
  have ct : Continuous turn := continuous_of_discreteTopology
  have m : MeasurableSet {x : S.Axis × Label | F x.1 - turn x.2.1 ∈ halfArc} :=
    (open_halfArc.preimage ((cf.comp continuous_fst).sub
      (ct.comp (continuous_fst.comp continuous_snd)))).measurableSet
  have j : MeasurableSet {x | ∀ c, 0 < share (S.labels w hu) c x → F x - turn c ∈ halfArc} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun c ↦ MeasurableSet.imp
      (measurableSet_lt measurable_const (measurable_share _ c))
      ((cf.sub continuous_const).measurable open_halfArc.measurableSet)
  rw [← S.recover w hu (μ.prod π)]
  refine Measure.ae_compProd_of_ae_ae m ?_
  filter_upwards [combine_rows j v] with x z
  filter_upwards [colour_positive (S.labels w hu) x] with l p
  exact z l.1 p

end Spectrum
end Erdos197.Limits

end

/-! ## Classified -/

noncomputable section
namespace Erdos197.Limits.Spectrum
open MeasureTheory ProbabilityTheory Filter

variable {U : Ultrafilter ℕ} {w : Avoiding} (S : Spectrum U Address (listed w))
    [MeasurableSpace Residues] [BorelSpace Residues]
    [MeasurableSpace (Phases S.phase)] [BorelSpace (Phases S.phase)]
    (hu : Diverges U)
    (μ : Measure Residues) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (π : Measure (Phases S.phase)) [IsProbabilityMeasure π] [π.IsAddHaarMeasure]

theorem classified {W : Set (ℝ × Residues × Phases S.phase)}
    (h : Sections (S.labels w hu) (positiveLaw (μ.prod π)) W) :
    let _ : Countable S.phase := S.small
    ∃ (g : S.phase) (v : ℝ) (r : ℚ) (n : ℕ) (_i : NeZero n) (j : ZMod n) (s : Bool → Bool),
      0 < speed g ∧ (r : ℝ) = S.standard g ∧
      ∀ᵐ x ∂S.joint w hu, signs n j g v r s x.1 - turn x.2.1 ∈ halfArc := by
  intro small
  obtain ⟨g,v,r,n,i,j,pos,u,z⟩ := S.one_residue hu μ π h true
  have b : ((2*r:ℚ) : ℝ) = S.standard (2 • g) := by
    rw [two_smul,map_add,Rat.cast_mul,Rat.cast_ofNat,u,two_mul]
  obtain ⟨l,f⟩ := S.orientation hu μ π h true v u
  obtain ⟨d,t⟩ := S.orientation hu μ π h true v b
  let s := fun a : Bool ↦ if a then l else d
  refine ⟨g,v,r,n,i,j,s,pos,u,S.joint_signs hu μ π (signs_continuous _ _ _ _ _ _) ?_⟩
  filter_upwards [z,f,t] with p e a k
  by_cases o : residueMap n p = j
  · obtain ⟨x,m⟩ := e.1 o
    simpa [signs,o,s] using m.signal_valid (a x m)
  obtain ⟨x,m⟩ := e.2 o
  simpa [signs,o,s] using m.signal_valid (k x m)

end Erdos197.Limits.Spectrum

end
