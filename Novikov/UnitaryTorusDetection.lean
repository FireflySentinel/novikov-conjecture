module

public import Novikov.UnitaryBlockSurjective

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Matrix

namespace Novikov.PontryaginDef

theorem simplicialProductMap_homology_surjective {S S' T T' : SSet.{0}} (f : S ⟶ S') (g : T ⟶ T')
    (hf : ∀ n, Function.Surjective (freeHomologyMap f n)) (hg : ∀ n, Function.Surjective (freeHomologyMap g n))
    (n : ℕ) : Function.Surjective (freeHomologyMap (simplicialProductMap f g) n) := by
  intro z
  induction z using simplicialPureCrossClass_induction n with
  | h0 => exact ⟨0,map_zero _⟩
  | ha a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add _ _ _⟩
  | hp p q h a b =>
    obtain ⟨x,hx⟩ := hf p (chainClass _ p a)
    obtain ⟨y,hy⟩ := hg q (chainClass _ q b)
    obtain ⟨a₀,rfl⟩ := chainClass_surjective (freeSimplicialComplex S) p x
    obtain ⟨b₀,rfl⟩ := chainClass_surjective (freeSimplicialComplex T) q y
    refine ⟨simplicialPureCrossClass n p q h a₀ b₀,?_⟩
    exact (simplicialPureCrossClass_natural f g n p q h a₀ b₀).trans
      (simplicialPureCrossClass_congr n p q h _ _ _ _
        ((simplicialCycleMap_class f p a₀).trans hx) ((simplicialCycleMap_class g q b₀).trans hy))

def circleToUnitary : Circle →ₜ* UnitaryMatrices 1 where
  toFun z := ⟨Matrix.diagonal (fun _ => (z : ℂ)),
    Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr (fun _ => circle_mem_unitary z))⟩
  map_one' := by
    apply Subtype.ext
    exact Matrix.diagonal_one
  map_mul' a b := by
    apply Subtype.ext
    exact (Matrix.diagonal_mul_diagonal (fun _ : Fin 1 => (a : ℂ)) (fun _ => (b : ℂ))).symm
  continuous_toFun := (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_subtype_val)).subtype_mk _

def unitaryToCircle : UnitaryMatrices 1 →ₜ* Circle where
  toMonoidHom := unitaryDeterminant 1
  continuous_toFun := unitaryDeterminant_continuous 1

theorem circleToUnitary_determinant :
    circleToUnitary.comp unitaryToCircle=ContinuousMonoidHom.id (UnitaryMatrices 1) := by
  apply ContinuousMonoidHom.ext
  intro u
  apply Subtype.ext
  ext i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  change Matrix.diagonal (fun _ : Fin 1 => u.val.det) 0 0=u.val 0 0
  rw [Matrix.diagonal_apply_eq,Matrix.det_fin_one]

def circleUnitaryClassifying : circleBarSet ⟶ monoidClassifying (UnitaryMatrices 1) :=
  circleBarComparison.hom ≫ monoidClassifyingMap circleToUnitary

theorem circleUnitaryClassifying_homology_surjective (n : ℕ) :
    Function.Surjective (freeHomologyMap circleUnitaryClassifying n) := by
  intro w
  let s : monoidClassifying (UnitaryMatrices 1) ⟶ circleBarSet :=
    monoidClassifyingMap unitaryToCircle ≫ circleBarComparison.inv
  have h : s ≫ circleUnitaryClassifying=𝟙 _ := by
    change (monoidClassifyingMap unitaryToCircle ≫ circleBarComparison.inv) ≫
      circleBarComparison.hom ≫ monoidClassifyingMap circleToUnitary=_
    rw [Category.assoc,circleBarComparison.inv_hom_id_assoc,←monoidClassifyingMap_comp,
      circleToUnitary_determinant,monoidClassifyingMap_id]
  refine ⟨freeHomologyMap s n w,?_⟩
  rw [←freeHomologyMap_comp_apply,h,freeHomologyMap_id_apply]

def torusSnocSimplex {d : ℕ} {q : SimplexCategory} (a : AdditiveBarSimplex (Fin d→RealCircle) q)
    (b : AdditiveBarSimplex RealCircle q) : AdditiveBarSimplex (Fin (d+1)→RealCircle) q where
  vertices i := ⟨fun x => Fin.snoc (a.vertices i x) (b.vertices i x),continuous_pi fun k => by
    induction k using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (b.vertices i).continuous
    | cast k =>
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply k).comp (a.vertices i).continuous⟩
  zero_vertex := by
    apply ContinuousMap.ext
    intro x
    funext k
    change (Fin.snoc (a.vertices 0 x) (b.vertices 0 x) : Fin (d+1)→RealCircle) k=0
    rw [a.zero_vertex,b.zero_vertex]
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      rfl
    | cast k =>
      rw [Fin.snoc_castSucc]
      rfl

theorem finSnoc_sub {d : ℕ} (a a' : Fin d→RealCircle) (b b' : RealCircle) :
    (Fin.snoc a b : Fin (d+1)→RealCircle)-Fin.snoc a' b'=Fin.snoc (a-a') (b-b') := by
  funext k
  induction k using Fin.lastCases with
  | last => simp only [Pi.sub_apply,Fin.snoc_last]
  | cast k => simp only [Pi.sub_apply,Fin.snoc_castSucc]

def torusSnocMap (d : ℕ) : simplicialProduct (torusClassifyingSimplicialSet d) circleBarSet ⟶
    torusClassifyingSimplicialSet (d+1) where
  app q := TypeCat.ofHom fun p => torusSnocSimplex (q:=q.unop) p.1 p.2
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply AdditiveBarSimplex.extensionality
    funext j
    apply ContinuousMap.ext
    intro x
    exact (finSnoc_sub _ _ _ _).symm

theorem unitaryBlockSum_diagonal (d : ℕ) (a : Fin d→RealCircle) (b : RealCircle) :
    unitaryBlockSum d 1 (torusUnitaryDiagonal d a,circleToUnitary (realCircleHomeomorph b))=
      torusUnitaryDiagonal (d+1) (Fin.snoc a b) := by
  apply Subtype.ext
  ext i j
  rw [unitaryBlockSum_val]
  change _=Matrix.diagonal (fun k : Fin (d+1) =>
    (realCircleHomeomorph ((Fin.snoc a b : Fin (d+1)→RealCircle) k) : ℂ)) i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [dite_eq_right (fun h => lt_irrefl d h.1),dite_eq_left ⟨le_rfl,le_rfl⟩,Matrix.diagonal_apply_eq,
        Fin.snoc_last]
      exact Matrix.diagonal_apply_eq _ _
    | cast j =>
      rw [dite_eq_right (fun h => lt_irrefl d h.1),dite_eq_right (fun h => not_lt.mpr h.2 j.isLt),
        Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j).symm]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [dite_eq_right (fun h => lt_irrefl d h.2),dite_eq_right (fun h => not_lt.mpr h.1 i.isLt),
        Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last i)]
    | cast j =>
      rw [dite_eq_left ⟨i.isLt,j.isLt⟩]
      change Matrix.diagonal (fun k : Fin d => (realCircleHomeomorph (a k) : ℂ)) i j=_
      by_cases h : i=j
      · subst h
        rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,Fin.snoc_castSucc]
      · rw [Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (fun e => h (Fin.castSucc_injective d e))]

theorem torusSnocMap_diagonal (d : ℕ) :
    torusSnocMap d ≫ torusDiagonalClassifying (d+1)=
      simplicialProductMap (torusDiagonalClassifying d) circleUnitaryClassifying ≫
        classifyingSum (unitaryBlockSum d 1) := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  refine singleObj_functor_ext (fun i j u => ?_)
  apply ContinuousMap.ext
  intro x
  let a : AdditiveBarSimplex (Fin d→RealCircle) q.unop := p.1
  let b : AdditiveBarSimplex RealCircle q.unop := p.2
  change torusUnitaryDiagonal (d+1) ((Fin.snoc (a.vertices j x) (b.vertices j x) : Fin (d+1)→RealCircle)-
      Fin.snoc (a.vertices i x) (b.vertices i x))=
    unitaryBlockSum d 1 (torusUnitaryDiagonal d (a.vertices j x-a.vertices i x),
      circleToUnitary (realCircleHomeomorph (b.vertices j x-b.vertices i x)))
  rw [finSnoc_sub,unitaryBlockSum_diagonal]

theorem torusDiagonalClassifying_homology_surjective (d : ℕ) (hd : 1≤d) :
    ∀ n, Function.Surjective (freeHomologyMap (torusDiagonalClassifying d) n) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro n w
    let s : circleBarSet ⟶ torusClassifyingSimplicialSet 1 :=
      additiveBarMap (Pi.constAddMonoidHom (Fin 1) RealCircle)
        (continuous_pi fun _ => continuous_id)
    have h : s ≫ torusDiagonalClassifying 1=circleUnitaryClassifying := by
      apply NatTrans.ext
      funext q
      apply ConcreteCategory.hom_ext
      intro p
      refine singleObj_functor_ext (fun i j u => ?_)
      apply ContinuousMap.ext
      intro x
      rfl
    obtain ⟨y,rfl⟩ := circleUnitaryClassifying_homology_surjective n w
    refine ⟨freeHomologyMap s n y,?_⟩
    rw [←freeHomologyMap_comp_apply,h]
    rfl
  | succ d hd ih =>
    intro n w
    obtain ⟨u,rfl⟩ := unitaryBlockSum_homology_surjective d hd n w
    obtain ⟨v,rfl⟩ := simplicialProductMap_homology_surjective (torusDiagonalClassifying d)
      circleUnitaryClassifying ih circleUnitaryClassifying_homology_surjective n u
    refine ⟨freeHomologyMap (torusSnocMap d) n v,?_⟩
    refine (freeHomologyMap_comp_apply _ _ _ _).symm.trans (Eq.trans ?_ (freeHomologyMap_comp_apply _ _ _ _))
    rw [torusSnocMap_diagonal]
    rfl

theorem unitaryBundleClassifying_stabilize_injective (d n : ℕ) :
    Function.Injective (fun a : (unitaryBundleClassifyingSimplicialSet d) _⦋n⦌ =>
      (unitaryBundleClassifying_stabilize d).app _ a) := by
  intro a b h
  let a' : classifyingSimplex (UnitaryMatrices d) ⦋n⦌ := a
  let b' : classifyingSimplex (UnitaryMatrices d) ⦋n⦌ := b
  refine singleObj_functor_ext (F := a') (F' := b') (fun i j u => ?_)
  have hs : Function.Injective (unitaryStabilization d) := by
    intro x y hxy
    apply Subtype.ext
    ext k l
    have he := congrArg (fun z : UnitaryMatrices (d+1) => z.val k.castSucc l.castSucc) hxy
    simpa [unitaryStabilization,unitaryStabilizationMatrix] using he
  apply ContinuousMap.ext
  intro x
  apply hs
  have he := congrArg (fun c : (unitaryBundleClassifyingSimplicialSet (d+1)) _⦋n⦌ =>
    (show C(SimplexWeight ⦋n⦌,UnitaryMatrices (d+1)) from
      (show classifyingSimplex (UnitaryMatrices (d+1)) ⦋n⦌ from c).map u) x) h
  exact he

theorem stableUnitary_torus_detection (n : ℕ) :
    Function.Injective (fun a : simplicialFreeCohomology stableUnitaryBundleClassifyingSimplicialSet n =>
      fun r => simplicialClassPullback (torusStableUnitaryClassifying r) n a) := by
  intro a b h
  apply LinearMap.ext
  intro z
  obtain ⟨d,x,rfl⟩ := freeHomology_sequence_surjective unitaryBundleClassifyingSimplicialSet
    unitaryBundleClassifying_stabilize unitaryBundleClassifying_stabilize_injective n z
  let K := Functor.ofSequence unitaryBundleClassifying_stabilize
  have hw : unitaryBundleClassifying_stabilize d ≫ colimit.ι K (d+1)=colimit.ι K d := by
    let g : d ⟶ d+1 := homOfLE (Nat.le_add_right d 1)
    have hg : K.map g=unitaryBundleClassifying_stabilize d := Functor.ofSequence_map_homOfLE_succ _ _
    exact (congrArg (fun t => t ≫ colimit.ι K (d+1)) hg.symm).trans (colimit.w K g)
  obtain ⟨y,hy⟩ := torusDiagonalClassifying_homology_surjective (d+1) (Nat.le_add_left 1 d) n
    (freeHomologyMap (unitaryBundleClassifying_stabilize d) n x)
  have he : freeHomologyMap (colimit.ι K d) n x=
      freeHomologyMap (torusStableUnitaryClassifying (d+1)) n y := by
    refine Eq.trans ?_ (freeHomologyMap_comp_apply (torusDiagonalClassifying (d+1)) (colimit.ι K (d+1)) n y).symm
    rw [hy]
    refine Eq.trans ?_ (freeHomologyMap_comp_apply _ _ _ _)
    rw [hw]
    rfl
  have hr := LinearMap.congr_fun (congrFun h (d+1)) y
  rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology] at hr
  change a (freeHomologyMap (colimit.ι K d) n x)=b (freeHomologyMap (colimit.ι K d) n x)
  rw [he]
  exact hr

theorem stableOrthogonal_torus_detection (n : ℕ) :
    Function.Injective (fun a : simplicialFreeCohomology stableOrthogonalBundleClassifyingSimplicialSet n =>
      fun r => simplicialClassPullback (torusStableOrthogonalClassifying r) n a) :=
  stableOrthogonal_torus_detection_of_unitary n (stableUnitary_torus_detection n)

end Novikov.PontryaginDef
