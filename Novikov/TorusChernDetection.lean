module

public import Novikov.ChernEvaluation
public import Novikov.SimplicialPureCross

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite HomologicalComplex
open scoped Simplicial

def torusReindexHom {m n : ℕ} (f : Fin n→Fin m) : (Fin m→RealCircle) →+ (Fin n→RealCircle) where
  toFun a i := a (f i)
  map_zero' := rfl
  map_add' _ _ := rfl

def torusReindex {m n : ℕ} (f : Fin n→Fin m) : torusClassifyingSimplicialSet m ⟶ torusClassifyingSimplicialSet n :=
  additiveBarMap (torusReindexHom f) (continuous_pi fun i => continuous_apply (f i))

theorem torusReindex_projection {m n : ℕ} (f : Fin n→Fin m) (i : Fin n) :
    torusReindex f≫torusBarProjection n i=torusBarProjection m (f i) := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro a
  apply AdditiveBarSimplex.extensionality
  rfl

def torusConsSimplex {n : ℕ} {q : SimplexCategory}
    (a : AdditiveBarSimplex RealCircle q) (b : AdditiveBarSimplex (Fin n→RealCircle) q) : AdditiveBarSimplex (Fin (n+1)→RealCircle) q where
  vertices i := ⟨fun x => Fin.cons (a.vertices i x) (b.vertices i x),continuous_pi fun j => Fin.cases
    (a.vertices i).continuous (fun k => (continuous_apply k).comp (b.vertices i).continuous) j⟩
  zero_vertex := by
    apply ContinuousMap.ext
    intro x
    funext j
    rw [a.zero_vertex,b.zero_vertex]
    exact Fin.cases rfl (fun _ => rfl) j

def torusConsMap (n : ℕ) : simplicialProduct (additiveBarSimplicialSet RealCircle)
    (torusClassifyingSimplicialSet n) ⟶ torusClassifyingSimplicialSet (n+1) where
  app q := TypeCat.ofHom fun p => torusConsSimplex (q:=q.unop) p.1 p.2
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply AdditiveBarSimplex.extensionality
    funext j
    apply ContinuousMap.ext
    intro x
    funext k
    exact Fin.cases rfl (fun _ => rfl) k

theorem torusConsMap_head (n : ℕ) : torusConsMap n≫torusBarProjection (n+1) 0=
    simplicialProductFst (additiveBarSimplicialSet RealCircle) (torusClassifyingSimplicialSet n) := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  apply AdditiveBarSimplex.extensionality
  rfl

theorem torusConsMap_tail (n : ℕ) : torusConsMap n≫torusReindex (Fin.succ : Fin n→Fin (n+1))=
    simplicialProductSnd (additiveBarSimplicialSet RealCircle) (torusClassifyingSimplicialSet n) := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  apply AdditiveBarSimplex.extensionality
  rfl

def cochainPullback {S T : SSet.{0}} (f : S⟶T) {k : ℕ} (c : simplicialCochains T k) :
    simplicialCochains S k := fun p => c (f.app _ p)

theorem cochainPullback_cast {S T : SSet.{0}} (f : S⟶T) {k l : ℕ} (h : k=l) (c : simplicialCochains T k) :
    cochainPullback f (show simplicialCochains T l from h ▸ c)=
      (show simplicialCochains S l from h ▸ cochainPullback f c) := by
  subst l
  rfl

theorem cochainPullback_cup {S T : SSet.{0}} (f : S⟶T) {k l : ℕ} (c : simplicialCochains T k) (d : simplicialCochains T l) :
    cochainPullback f (simplicialCup c d)=simplicialCup (cochainPullback f c) (cochainPullback f d) := by
  funext x
  unfold cochainPullback simplicialCup simplexRestriction
  have h₀ : f.app _ (S.map (simplexInterval 0 k (k+l) (by omega)).op x)=
      T.map (simplexInterval 0 k (k+l) (by omega)).op (f.app _ x) :=
    ConcreteCategory.congr_hom (f.naturality (simplexInterval 0 k (k+l) (by omega)).op) x
  have h₁ : f.app _ (S.map (simplexInterval k l (k+l) (by omega)).op x)=
      T.map (simplexInterval k l (k+l) (by omega)).op (f.app _ x) :=
    ConcreteCategory.congr_hom (f.naturality (simplexInterval k l (k+l) (by omega)).op) x
  rw [←h₀,←h₁]

def torusListChern (n k : ℕ) (l : List (Fin n)) (h : l.length=k) : simplicialCochains (torusClassifyingSimplicialSet n) (2*k) :=
  (congrArg (2*·) h) ▸ torusChernRootProduct n l

theorem torusListChern_congr (n k : ℕ) (l l' : List (Fin n)) (h : l.length=k) (h' : l'.length=k) (e : l=l') :
    torusListChern n k l h=torusListChern n k l' h' := by
  subst l'
  rfl

theorem torusListChern_cons (n k : ℕ) (i : Fin n) (l : List (Fin n)) (h : l.length=k) :
    torusListChern n (k+1) (i::l) (by simp [h])=
      (show 2+2*k=2*(k+1) from by omega) ▸
        simplicialCup (torusChernRootCochain n i) (torusListChern n k l h) := by
  subst k
  rfl

theorem torusListChern_cocycle (n k : ℕ) (l : List (Fin n)) (h : l.length=k) :
    simplicialCoboundary (torusListChern n k l h)=0 :=
  simplicialCoboundary_cast_zero _ _ (torusChernRootProduct_cocycle n l)

theorem torusListChern_reindex {m n : ℕ} (f : Fin n→Fin m) (l : List (Fin n)) (k : ℕ) (h : l.length=k) :
    torusListChern m k (l.map f) (by simpa using h)=cochainPullback (torusReindex f) (torusListChern n k l h) := by
  induction l generalizing k with
  | nil =>
    have hk : k=0 := h.symm
    subst k
    rfl
  | cons i l ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have h' : l.length=k := Nat.succ.inj h
      change torusListChern m (k+1) (f i::l.map f) (by simp [h'])=_
      rw [torusListChern_cons _ _ _ _ (by simpa using h'),torusListChern_cons _ _ _ _ h',
        cochainPullback_cast,cochainPullback_cup,←ih k h']
      congr 2

def torusTopChernCochain (n : ℕ) : simplicialCochains (torusClassifyingSimplicialSet n) (2*n) :=
  torusListChern n n (List.finRange n) (List.length_finRange (n:=n))

theorem torusTopChernCochain_cocycle (n : ℕ) : simplicialCoboundary (torusTopChernCochain n)=0 :=
  torusListChern_cocycle _ _ _ _

theorem torusTopChernCochain_cons (n : ℕ) :
    cochainPullback (torusConsMap n) (torusTopChernCochain (n+1))=
      (show 2+2*n=2*(n+1) from by omega) ▸ simplicialCrossCochain firstChernCochain (torusTopChernCochain n) := by
  unfold torusTopChernCochain
  rw [torusListChern_congr _ _ _ _ _ (by simp) List.finRange_succ]
  rw [torusListChern_cons _ _ _ _ (by simp),torusListChern_reindex Fin.succ _ _ (List.length_finRange (n:=n)),
    cochainPullback_cast,cochainPullback_cup,simplicialCrossCochain_eq_cup]
  congr 2

def circleChernTriangleP : (additiveBarSimplicialSet RealCircle) _⦋2⦌ := realBarTriangleP.circleQuotient

def circleChernTriangleQ : (additiveBarSimplicialSet RealCircle) _⦋2⦌ := realBarTriangleQ.circleQuotient

def circleFirstChernCycle : freeSimplicialChain (additiveBarSimplicialSet RealCircle) 2 :=
  Finsupp.single circleChernTriangleQ 1-Finsupp.single circleChernTriangleP 1

theorem circleFirstChernCycle_closed : circleFirstChernCycle ∈ LinearMap.ker
    (chainDegreeShortComplex (freeSimplicialComplex (additiveBarSimplicialSet RealCircle)) 2).g.hom := by
  change freeSimplicialBoundary (additiveBarSimplicialSet RealCircle) 1 circleFirstChernCycle=0
  unfold circleFirstChernCycle
  rw [map_sub,freeSimplicialBoundary_single,freeSimplicialBoundary_single]
  unfold circleChernTriangleP circleChernTriangleQ
  simp_rw [circleBarTriangle_faces]
  exact sub_self _

theorem circleFirstChernCycle_eval : simplicialFreeEval firstChernCochain circleFirstChernCycle=1 := by
  unfold circleFirstChernCycle
  rw [map_sub,simplicialFreeEval_single,simplicialFreeEval_single,one_mul,one_mul]
  exact firstChernCochain_pair

theorem freeSimplicialMap_closed {S T : SSet.{0}} (f : S⟶T) (n : ℕ) (a : freeSimplicialChain S n)
    (ha : a ∈ LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) n).g.hom) :
    freeSimplicialMap f n a∈LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) n).g.hom := by
  cases n with
  | zero =>
    change (freeSimplicialComplex T).d 0 0 _=0
    rw [(freeSimplicialComplex T).shape _ _ (by simp)]
    rfl
  | succ n =>
    have ha' : freeSimplicialBoundary S n a=0 := by
      change (freeSimplicialComplex S).d (n+1) ((n+1)-1) a=0 at ha
      rw [Nat.add_sub_cancel,freeSimplicialComplex_d] at ha
      exact ha
    change (freeSimplicialComplex T).d (n+1) ((n+1)-1) _=0
    rw [Nat.add_sub_cancel,freeSimplicialComplex_d]
    change freeSimplicialBoundary T n (freeSimplicialMap f (n+1) a)=0
    rw [freeSimplicialMap_boundary,ha',map_zero]

theorem simplicialCrossProduct_closed {S T : SSet.{0}} (n : ℕ) (a : tensorTotal S T n)
    (ha : a ∈ LinearMap.ker (chainDegreeShortComplex (tensorTotalComplex S T) n).g.hom) :
    simplicialCrossProduct S T n a∈LinearMap.ker
      (chainDegreeShortComplex (freeSimplicialComplex (simplicialProduct S T)) n).g.hom := by
  cases n with
  | zero =>
    change (freeSimplicialComplex (simplicialProduct S T)).d 0 0 _=0
    rw [(freeSimplicialComplex (simplicialProduct S T)).shape _ _ (by simp)]
    rfl
  | succ n =>
    have ha' : tensorTotalBoundary S T n a=0 := by
      change (tensorTotalComplex S T).d (n+1) ((n+1)-1) a=0 at ha
      rw [Nat.add_sub_cancel,tensorTotalComplex_d] at ha
      exact ha
    change (freeSimplicialComplex (simplicialProduct S T)).d (n+1) ((n+1)-1) _=0
    rw [Nat.add_sub_cancel,freeSimplicialComplex_d]
    change freeSimplicialBoundary (simplicialProduct S T) n (simplicialCrossProduct S T (n+1) a)=0
    rw [simplicialCrossProduct_boundary,ha',map_zero]

theorem cycleExists_eval_cast {S : SSet.{0}} {k l : ℕ} (h : k=l) (c : simplicialCochains S k) (r : ℚ)
    (hc : ∃ z : freeSimplicialChain S k, z∈LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) k).g.hom ∧ simplicialFreeEval c z=r) :
    ∃ z : freeSimplicialChain S l, z∈LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) l).g.hom ∧
      simplicialFreeEval (show simplicialCochains S l from h ▸ c) z=r := by
  subst l
  exact hc

theorem cochainPullback_cycleExists {S T : SSet.{0}} (f : S⟶T) {k : ℕ} (c : simplicialCochains T k) (r : ℚ)
    (hc : ∃ z : freeSimplicialChain S k, z∈LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) k).g.hom ∧
      simplicialFreeEval (cochainPullback f c) z=r) :
    ∃ z : freeSimplicialChain T k, z∈LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) k).g.hom ∧ simplicialFreeEval c z=r := by
  obtain ⟨z,hz,he⟩ := hc
  exact ⟨freeSimplicialMap f k z,freeSimplicialMap_closed f k z hz,(simplicialFreeEval_pullback f k c z).trans he⟩

theorem torusTopChernCochain_detected (n : ℕ) :
    ∃ z : freeSimplicialChain (torusClassifyingSimplicialSet n) (2*n),
      z∈LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (torusClassifyingSimplicialSet n)) (2*n)).g.hom ∧
      simplicialFreeEval (torusTopChernCochain n) z=1 := by
  induction n with
  | zero =>
    let p : (torusClassifyingSimplicialSet 0) _⦋0⦌ := ⟨fun _ => 0,rfl⟩
    refine ⟨Finsupp.single p 1,?_,?_⟩
    · change (freeSimplicialComplex (torusClassifyingSimplicialSet 0)).d 0 0 _=0
      rw [(freeSimplicialComplex (torusClassifyingSimplicialSet 0)).shape _ _ (by simp)]
      rfl
    · rw [simplicialFreeEval_single,one_mul]
      rfl
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih
    apply cochainPullback_cycleExists (torusConsMap n)
    rw [torusTopChernCochain_cons]
    apply cycleExists_eval_cast
    let a := circleFirstChernCycle
    let v := tensorTotalInsert (additiveBarSimplicialSet RealCircle) (torusClassifyingSimplicialSet n) 2 (2*n) (2+2*n) rfl
      (tensorPureChain (additiveBarSimplicialSet RealCircle) (torusClassifyingSimplicialSet n) 2 (2*n) a z)
    let w := simplicialCrossProduct (additiveBarSimplicialSet RealCircle) (torusClassifyingSimplicialSet n) (2+2*n) v
    refine ⟨w,simplicialCrossProduct_closed _ _ (tensorPureCycle_closed _ _ circleFirstChernCycle_closed hz _ rfl),?_⟩
    have h := simplicialCrossCochain_eval_pure firstChernCochain (torusTopChernCochain n) firstChernCochain_cocycle
      (torusTopChernCochain_cocycle n) a z circleFirstChernCycle_closed hz
    change simplicialFreeEval (simplicialCrossCochain firstChernCochain (torusTopChernCochain n)) w=
      simplicialFreeEval firstChernCochain circleFirstChernCycle*simplicialFreeEval (torusTopChernCochain n) z at h
    rw [h,circleFirstChernCycle_eval,he,mul_one]

theorem torusTopChernCochain_eq (n : ℕ) : torusElementaryChernCochain n n=torusTopChernCochain n := by
  classical
  let s : ((Finset.univ : Finset (Fin n)).powersetCard n) := ⟨Finset.univ,Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl,by simp⟩⟩
  have hu (t : ((Finset.univ : Finset (Fin n)).powersetCard n)) : t=s := by
    apply Subtype.ext
    have ht := Finset.mem_powersetCard.mp t.property
    exact Finset.eq_of_subset_of_card_le ht.1 (by change (Finset.univ : Finset (Fin n)).card≤t.val.card; simpa using ht.2.ge)
  let : Unique ((Finset.univ : Finset (Fin n)).powersetCard n) := ⟨⟨s⟩,hu⟩
  unfold torusElementaryChernCochain
  rw [Fintype.sum_unique]
  change torusListChern n n (Finset.univ : Finset (Fin n)).sort (by simp)=torusTopChernCochain n
  unfold torusTopChernCochain
  exact torusListChern_congr _ _ _ _ _ _ (Fin.sort_univ n)

theorem torusTopChernClass_ne_zero (n : ℕ) : torusElementaryChernClass n n≠0 := by
  obtain ⟨z,hz,he⟩ := torusTopChernCochain_detected n
  let a : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (torusClassifyingSimplicialSet n)) (2*n)).g.hom := ⟨z,hz⟩
  have h := simplicialCohomologyClassFromCochain_eval_free (torusClassifyingSimplicialSet n) (2*n)
    (torusElementaryChernCochain n n) (torusElementaryChernCochain_cocycle n n) a
  change torusElementaryChernClass n n _=simplicialFreeEval (torusElementaryChernCochain n n) z at h
  rw [torusTopChernCochain_eq,he] at h
  intro hzero
  rw [hzero,LinearMap.zero_apply] at h
  exact zero_ne_one h

end Novikov
