module

public import NovikovDefinitions.ProjectionWords
public import NovikovDefinitions.ParityTests

public import Novikov.DefectIdeal

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus

theorem coordDerivs_const_mul {m : ℕ} (r : ℝ) (f : Times m → ℝ) (l : List (Fin m)) (u : Times m) :
    coordDerivs l (fun v => r * f v) u = r * coordDerivs l f u := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    unfold coordDerivs coordDeriv
    simp_rw [ih]
    apply derivWithin_const_mul_field

theorem smulRaw_admissible (r : ℝ) {a : RawSeries} (ha : IsAdmissible a) :
    IsAdmissible (smulRaw r a) := by
  obtain ⟨T,c,C,hT,hC,hcount,hword⟩ := ha
  have hmax : 1 ≤ max 1 |r| := le_max_left _ _
  refine ⟨T,c,fun j => max 1 |r| * C j,hT,fun j => mul_nonneg (zero_le_one.trans hmax) (hC j),?_,?_⟩
  · intro m j
    rw [smulRaw,List.length_map,mul_pow]
    exact (hcount m j).trans (le_mul_of_one_le_left (pow_nonneg (hC j) _) (one_le_pow₀ hmax))
  intro m q hq
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hs,hf,ht,hd⟩ := hword m w hw
  refine ⟨hs,contDiffOn_const.mul hf,?_,?_⟩
  · intro u hu h
    simp [ht u hu h]
  intro l u hu
  change |coordDerivs l (fun v => r * w.multiplier v) u| ≤ (max 1 |r| * C l.length)^(m+1)
  rw [coordDerivs_const_mul,abs_mul,mul_pow]
  exact mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ hmax (Nat.succ_ne_zero m)))
    (hd l u hu) (abs_nonneg _) (pow_nonneg (zero_le_one.trans hmax) _)

theorem smulRaw_sideSupport (r : ℝ) (a : RawSeries) (s : Side) (T : ℝ) (ha : HasSideSupport a s T) :
    HasSideSupport (smulRaw r a) s T := by
  intro m q hq
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  intro u hu h
  change r * w.multiplier u = 0
  rw [ha m w hw u hu h,mul_zero]

def AdmissibleSeries.smul (r : ℝ) (a : AdmissibleSeries) : AdmissibleSeries :=
  ⟨smulRaw r a.1,smulRaw_admissible r a.2⟩

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open Novikov.IntegratedWords MeasureTheory

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealOperatorAlgebra : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [CompleteSpace A] in
theorem evaluateSeries_smulRaw (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (r : ℝ) (a : RawSeries) (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p (smulRaw r a) x y h = r • evaluateSeries C α p a x y h := by
  have he {m : ℕ} (q : IntegratedWord m) :
      evaluateIntegratedWord C α p {q with multiplier:=fun u=>r*q.multiplier u} x y h =
      r • evaluateIntegratedWord C α p q x y h := by
    simp only [evaluateIntegratedWord_eq,mul_smul,integral_smul]
  unfold evaluateSeries smulRaw
  simp only [List.map_map,Function.comp_def,he]
  have hs (m : ℕ) : ((a m).map fun q=> r • evaluateIntegratedWord C α p q x y h).sum =
      r • ((a m).map fun q=>evaluateIntegratedWord C α p q x y h).sum := by
    induction a m with
    | nil => simp
    | cons q L ih => simp only [List.map_cons,List.sum_cons,ih,smul_add]
  rw [tsum_congr hs,tsum_const_smul'']

variable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)

theorem evaluateSeries_add (a b : AdmissibleSeries) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection τ) α p (sumRaw a.1 b.1) x y h =
      evaluateSeries (R.connection τ) α p a.1 x y h + evaluateSeries (R.connection τ) α p b.1 x y h :=
  (evaluateSeries_sum_summable _ α p _ _ x y h
    (regular_general_series_summable R τ α p x y h a) (regular_general_series_summable R τ α p x y h b)).2

def operatorSpace : Submodule ℝ (ChartTestValue G → ChartTestValue G → G → A) where
  carrier := Set.range (fun a : AdmissibleSeries => evaluateSeries (R.connection τ) α p a.1)
  zero_mem' := by
    refine ⟨AdmissibleSeries.zero,?_⟩
    funext x y h
    simp [AdmissibleSeries.zero,evaluateSeries,zeroRaw]
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨a.add b,?_⟩
    funext x y h
    exact evaluateSeries_add R τ α p a b x y h
  smul_mem' := by
    rintro r _ ⟨a,rfl⟩
    refine ⟨a.smul r,?_⟩
    funext x y h
    exact evaluateSeries_smulRaw _ α p r a.1 x y h

abbrev OperatorAlgebra := ↥(operatorSpace R τ α p)

def ofSeries (a : AdmissibleSeries) : OperatorAlgebra R τ α p :=
  ⟨evaluateSeries (R.connection τ) α p a.1,a,rfl⟩

theorem ofSeries_surjective : Function.Surjective (ofSeries R τ α p) := by
  rintro ⟨f,a,ha⟩
  exact ⟨a,Subtype.ext ha⟩

theorem ofSeries_eq_iff (a b : AdmissibleSeries) :
    ofSeries R τ α p a = ofSeries R τ α p b ↔ TestEq R τ α p a.1 b.1 := by
  refine ⟨fun h x y g => congrFun (congrFun (congrFun (congrArg Subtype.val h) x) y) g,?_⟩
  intro h
  exact Subtype.ext (funext fun x => funext fun y => funext (h x y))

theorem ofSeries_add (a b : AdmissibleSeries) :
    ofSeries R τ α p (a.add b) = ofSeries R τ α p a + ofSeries R τ α p b :=
  Subtype.ext (funext fun x => funext fun y => funext (evaluateSeries_add R τ α p a b x y))

theorem ofSeries_neg (a : AdmissibleSeries) :
    ofSeries R τ α p a.neg = -ofSeries R τ α p a :=
  Subtype.ext (funext fun x => funext fun y => funext (evaluateSeries_negRaw _ α p a.1 x y))

theorem ofSeries_smul (r : ℝ) (a : AdmissibleSeries) :
    ofSeries R τ α p (a.smul r) = r • ofSeries R τ α p a :=
  Subtype.ext (funext fun x => funext fun y => funext (evaluateSeries_smulRaw _ α p r a.1 x y))

end Novikov.PathCalculus
