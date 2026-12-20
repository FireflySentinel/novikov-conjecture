module

public import Novikov.TorusUnitaryDiagonal
public import Novikov.SimplicialCohomologyNaturality

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite
open scoped Simplicial

theorem torusBarSum_zero_simplex {q : SimplexCategory} (p : AdditiveBarSimplex (Fin 0→RealCircle) q) :
    (torusBarSum 0).app (op q) p=⟨fun _ => 0,rfl⟩ := by
  apply AdditiveBarSimplex.extensionality
  funext j
  apply ContinuousMap.ext
  intro x
  change (∑ i : Fin 0,p.vertices j x i)=0
  simp

theorem torusBarSum_succ_simplex (n : ℕ) {q : SimplexCategory} (p : AdditiveBarSimplex (Fin (n+1)→RealCircle) q) :
    (torusBarSum (n+1)).app (op q) p=AdditiveBarSimplex.add ((torusBarProjection (n+1) 0).app (op q) p)
      ((torusBarSum n).app (op q) ((torusReindex (Fin.succ : Fin n→Fin (n+1))).app (op q) p)) := by
  apply AdditiveBarSimplex.extensionality
  funext j
  apply ContinuousMap.ext
  intro x
  change (∑ i : Fin (n+1),p.vertices j x i)=p.vertices j x 0+∑ i : Fin n,p.vertices j x i.succ
  exact Fin.sum_univ_succ _

theorem torusRootCochain_reindex {m n : ℕ} (f : Fin n→Fin m) (i : Fin n) :
    cochainPullback (torusReindex f) (torusChernRootCochain n i)=torusChernRootCochain m (f i) := by
  change cochainPullback (torusReindex f) (cochainPullback (torusBarProjection n i) firstChernCochain)=_
  rw [cochainPullback_comp,torusReindex_projection]
  rfl

theorem simplicialCoboundary_add_cochain {S : SSet.{0}} {n : ℕ} (a b : simplicialCochains S n) :
    simplicialCoboundary (a+b)=simplicialCoboundary a+simplicialCoboundary b := by
  funext p
  unfold simplicialCoboundary
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

def torusFirstChernAddCorrection (n : ℕ) : simplicialCochains (torusClassifyingSimplicialSet (n+1)) 1 :=
  fun p => circleBarEdgeChoice_addCorrection ((torusBarProjection (n+1) 0).app _ p)
    ((torusBarSum n).app _ ((torusReindex (Fin.succ : Fin n→Fin (n+1))).app _ p))

private theorem torusFirstChernAddCorrection_coboundary (n : ℕ)
    (p : (torusClassifyingSimplicialSet (n+1)) _⦋2⦌) :
    simplicialCoboundary (torusFirstChernAddCorrection n) p =
      ∑ i : Fin 3,(-1:ℚ)^i.val*(circleBarEdgeChoice_addCorrection
        (circleBarSet.δ i ((torusBarProjection (n+1) 0).app _ p))
        (circleBarSet.δ i ((torusBarSum n).app _ ((torusReindex (Fin.succ : Fin n→Fin (n+1))).app _ p))):ℚ) := by
  let f := torusReindex (Fin.succ : Fin n→Fin (n+1))
  let a : torusClassifyingSimplicialSet n _⦋2⦌ := f.app _ p
  unfold simplicialCoboundary
  apply Finset.sum_congr rfl
  intro i _
  let φ := (SimplexCategory.δ i).op
  have ha := ConcreteCategory.congr_hom ((torusBarProjection (n+1) 0).naturality φ) p
  have hb := ConcreteCategory.congr_hom (f.naturality φ) p
  have hc := ConcreteCategory.congr_hom ((torusBarSum n).naturality φ) a
  have hbc := (congrArg (fun x : torusClassifyingSimplicialSet n _⦋1⦌ => (torusBarSum n).app _ x) hb).trans hc
  exact congrArg₂ (fun x y : AdditiveBarSimplex RealCircle ⦋1⦌ =>
    (-1:ℚ)^i.val*(circleBarEdgeChoice_addCorrection x y:ℚ)) ha hbc

def torusFirstChernCorrection (n : ℕ) : simplicialCochains (torusClassifyingSimplicialSet n) 1 :=
  match n with
  | 0 => fun _ => firstChernCochain ⟨fun _ => 0,rfl⟩
  | .succ n => torusFirstChernAddCorrection n+
      cochainPullback (torusReindex (Fin.succ : Fin n→Fin (n+1))) (torusFirstChernCorrection n)

theorem torusFirstChernCorrection_succ (n : ℕ) :
    torusFirstChernCorrection (n+1)=torusFirstChernAddCorrection n+
      cochainPullback (torusReindex (Fin.succ : Fin n→Fin (n+1))) (torusFirstChernCorrection n) := rfl

theorem torusFirstChernCorrection_eq (n : ℕ) :
    cochainPullback (torusBarSum n) firstChernCochain-(∑ i : Fin n,torusChernRootCochain n i)=
      simplicialCoboundary (torusFirstChernCorrection n) := by
  induction n with
  | zero =>
    funext p
    let t : AdditiveBarSimplex (Fin 0→RealCircle) ⦋2⦌ := p
    have h := congrArg (fun a : AdditiveBarSimplex RealCircle ⦋2⦌ => firstChernCochain a) (torusBarSum_zero_simplex t)
    change firstChernCochain ((torusBarSum 0).app _ p)-(∑ i : Fin 0,torusChernRootCochain 0 i) p=_
    refine (congrArg (fun x : ℚ => x-(∑ i : Fin 0,torusChernRootCochain 0 i) p) h).trans ?_
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Pi.zero_apply,sub_zero]
    change firstChernCochain ⟨fun _ => 0,rfl⟩=
      ∑ i : Fin 3,(-1:ℚ)^i.val*firstChernCochain ⟨fun _ => 0,rfl⟩
    rw [←Finset.sum_mul]
    norm_num [Fin.sum_univ_three]
  | succ n ih =>
    funext p
    let f := torusReindex (Fin.succ : Fin n→Fin (n+1))
    let z := f.app _ p
    let a := (torusBarProjection (n+1) 0).app _ p
    let b := (torusBarSum n).app _ z
    have h := firstChernCochain_add a b
    have hih := congrFun ih z
    have hsum (i : Fin n) : torusChernRootCochain (n+1) i.succ p=torusChernRootCochain n i z :=
      (congrFun (torusRootCochain_reindex Fin.succ i) p).symm
    have hcor : simplicialCoboundary (torusFirstChernCorrection (n+1)) p=
        (∑ i : Fin 3,(-1:ℚ)^i.val* (circleBarEdgeChoice_addCorrection (circleBarSet.δ i a) (circleBarSet.δ i b):ℚ))+
          simplicialCoboundary (torusFirstChernCorrection n) z := by
      rw [torusFirstChernCorrection_succ,simplicialCoboundary_add_cochain]
      exact congrArg₂ (fun x y : ℚ => x+y) (torusFirstChernAddCorrection_coboundary n p)
        (congrFun (simplicialCochainPullback_coboundary f (torusFirstChernCorrection n)) p)
    let t : AdditiveBarSimplex (Fin (n+1)→RealCircle) ⦋2⦌ := p
    have he := congrArg (fun a : AdditiveBarSimplex RealCircle ⦋2⦌ => firstChernCochain a)
      (torusBarSum_succ_simplex n t)
    change firstChernCochain ((torusBarSum (n+1)).app _ p)-(∑ i : Fin (n+1),torusChernRootCochain (n+1) i) p=_
    refine (congrArg (fun x : ℚ => x-(∑ i : Fin (n+1),torusChernRootCochain (n+1) i) p) he).trans ?_
    rw [Finset.sum_apply,Fin.sum_univ_succ]
    simp_rw [hsum]
    change firstChernCochain (AdditiveBarSimplex.add a b)-(firstChernCochain a+∑ i : Fin n,torusChernRootCochain n i z)=_
    rw [hcor,←h]
    change firstChernCochain b-(∑ i : Fin n,torusChernRootCochain n i) z=
      simplicialCoboundary (torusFirstChernCorrection n) z at hih
    rw [Finset.sum_apply] at hih
    rw [←hih]
    ring

theorem torusDiagonal_firstChern_sum (n : ℕ) :
    simplicialFreeCohomologyClass (cochainPullback (torusDiagonalClassifying n) (unitaryFirstChernCochain n))=
      ∑ i : Fin n,simplicialFreeCohomologyClass (torusChernRootCochain n i) := by
  rw [torusDiagonal_firstChernCochain,←simplicialClass_sum_cochain]
  exact simplicialClass_eq_of_sub_coboundary _ (torusFirstChernCorrection_eq n)

end Novikov
