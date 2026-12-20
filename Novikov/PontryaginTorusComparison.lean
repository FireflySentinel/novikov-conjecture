module

public import Novikov.PontryaginGermComparison
public import Novikov.PontryaginTorusRoots

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Filter
open scoped Simplicial Matrix ComplexConjugate

namespace Novikov.PontryaginDef

private def realCoordinateEquiv (r : ℕ) : Fin r × Fin 2 ≃ Fin (2*r) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))

private theorem realCoordinateEquiv_apply {r : ℕ} (j : Fin r) (a : Fin 2) :
    realCoordinateEquiv r (j,a)=realCoordinate j a :=
  rfl

private theorem realCoordinate_inverse {r : ℕ} (j : Fin r) (a : Fin 2) :
    (finProdFinEquiv (m:=r) (n:=2)).symm
      (Fin.cast (Nat.mul_comm 2 r) (realCoordinate j a))=(j,a) := by
  let e := finProdFinEquiv (m:=r) (n:=2)
  calc
    _ = e.symm (e (j,a)) := congrArg e.symm (Fin.ext rfl)
    _ = _ := e.symm_apply_apply (j,a)

private theorem planeComplexVector_re {r : ℕ} (v : Fiber (2*r)) (j : Fin r) :
    (planeComplexVector v j).re=v (realCoordinate j 0) := by
  simp [planeComplexVector]

private theorem planeComplexVector_im {r : ℕ} (v : Fiber (2*r)) (j : Fin r) :
    (planeComplexVector v j).im=v (realCoordinate j 1) := by
  simp [planeComplexVector]

theorem planeComplexVector_injective (r : ℕ) :
    Function.Injective (fun v : Fiber (2*r) => fun j : Fin r => planeComplexVector v j) := by
  intro v w h
  funext k
  obtain ⟨⟨j,a⟩,rfl⟩ := (realCoordinateEquiv r).surjective k
  rw [realCoordinateEquiv_apply]
  have hj := congrFun h j
  fin_cases a
  · exact (planeComplexVector_re v j).symm.trans ((congrArg Complex.re hj).trans (planeComplexVector_re w j))
  · exact (planeComplexVector_im v j).symm.trans ((congrArg Complex.im hj).trans (planeComplexVector_im w j))

theorem torusRotation_realCoordinate {r : ℕ} (t : Fin r→CircleAdd) (v : Fiber (2*r))
    (j : Fin r) (a : Fin 2) :
    torusRotation t v (realCoordinate j a)=
      let z := ((realCircleHomeomorph (t j) : Circle) : ℂ)*planeComplexVector v j
      if a=0 then z.re else z.im := by
  unfold torusRotation
  rw [realCoordinate_inverse]
  rfl

theorem planeComplexVector_torusRotation {r : ℕ} (t : Fin r→CircleAdd) (v : Fiber (2*r)) (j : Fin r) :
    planeComplexVector (torusRotation t v) j=
      ((realCircleHomeomorph (t j) : Circle) : ℂ)*planeComplexVector v j := by
  unfold planeComplexVector
  rw [torusRotation_realCoordinate,torusRotation_realCoordinate]
  simp only [ite_true,ite_eq_right (by decide : (1:Fin 2)≠0)]
  exact Complex.re_add_im _

theorem torusRotation_zero {r : ℕ} (v : Fiber (2*r)) : torusRotation 0 v=v := by
  apply planeComplexVector_injective r
  funext j
  change planeComplexVector (torusRotation 0 v) j=planeComplexVector v j
  rw [planeComplexVector_torusRotation]
  simp [realCircleHomeomorph,AddCircle.homeomorphCircle_apply]

theorem torusRotation_add {r : ℕ} (s t : Fin r→CircleAdd) (v : Fiber (2*r)) :
    torusRotation (s+t) v=torusRotation s (torusRotation t v) := by
  apply planeComplexVector_injective r
  funext j
  simp only [planeComplexVector_torusRotation,Pi.add_apply,realCircleHomeomorph,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_add,Circle.coe_mul,mul_assoc]

theorem torusRotation_zeroVector {r : ℕ} (t : Fin r→CircleAdd) :
    torusRotation t 0=0 := by
  apply planeComplexVector_injective r
  funext j
  change planeComplexVector (torusRotation t 0) j=planeComplexVector (0 : Fiber (2*r)) j
  rw [planeComplexVector_torusRotation]
  have hz : planeComplexVector (0 : Fiber (2*r)) j=0 := by simp [planeComplexVector]
  rw [hz,mul_zero]

theorem torusRotation_dotProduct {r : ℕ} (t : Fin r→CircleAdd) (u v : Fiber (2*r)) :
    torusRotation t u ⬝ᵥ torusRotation t v=u ⬝ᵥ v := by
  unfold dotProduct
  let e := realCoordinateEquiv r
  rw [←e.sum_comp (fun k => torusRotation t u k*torusRotation t v k),
    ←e.sum_comp (fun k => u k*v k)]
  simp only [Fintype.sum_prod_type, e, realCoordinateEquiv_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.sum_univ_two]
  let z : Circle := realCircleHomeomorph (t j)
  let a := planeComplexVector u j
  let b := planeComplexVector v j
  have hz : (z:ℂ)*conj (z:ℂ)=1 := by
    rw [Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  have hrot : ((z:ℂ)*a)*conj ((z:ℂ)*b)=a*conj b := by
    rw [map_mul]
    calc
      _ = ((z:ℂ)*conj (z:ℂ))*(a*conj b) := by ring
      _ = _ := by rw [hz,one_mul]
  have re_mul_conj (x y : ℂ) : (x*conj y).re=x.re*y.re+x.im*y.im := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  have hre := congrArg Complex.re hrot
  rw [re_mul_conj,re_mul_conj] at hre
  simp only [torusRotation_realCoordinate,ite_true,
    ite_eq_right (by decide : (1:Fin 2)≠0)]
  simpa only [z,a,b,planeComplexVector_re,planeComplexVector_im] using hre

theorem torusRotation_continuous (r : ℕ) :
    Continuous (fun z : (Fin r→CircleAdd) × Fiber (2*r) => torusRotation z.1 z.2) := by
  apply continuous_pi
  intro k
  obtain ⟨⟨j,a⟩,rfl⟩ := (realCoordinateEquiv r).surjective k
  simp only [realCoordinateEquiv_apply,torusRotation_realCoordinate]
  let F : (Fin r→CircleAdd) × Fiber (2*r) → ℂ := fun z =>
    ((realCircleHomeomorph (z.1 j) : Circle) : ℂ)*planeComplexVector z.2 j
  have h₁ : Continuous (fun z : (Fin r→CircleAdd) × Fiber (2*r) =>
      ((realCircleHomeomorph (z.1 j) : Circle) : ℂ)) :=
    continuous_subtype_val.comp (realCircleHomeomorph.continuous.comp ((continuous_apply j).comp continuous_fst))
  have h₂ : Continuous (fun z : (Fin r→CircleAdd) × Fiber (2*r) => planeComplexVector z.2 j) := by
    unfold planeComplexVector
    fun_prop
  have hF : Continuous F := h₁.mul h₂
  by_cases ha : a=0
  · simpa only [ite_eq_left ha,F,Function.comp_def] using Complex.continuous_re.comp hF
  · simpa only [ite_eq_right ha,F,Function.comp_def] using Complex.continuous_im.comp hF

def torusFiberHomeomorphism {r : ℕ} {X : Type} [TopologicalSpace X]
    (f : C(X,Fin r→CircleAdd)) : FiberHomeomorphism X (Fiber (2*r)) := by
  let e : (X × Fiber (2*r)) ≃ₜ (X × Fiber (2*r)) :=
    { toFun := fun z => (z.1,torusRotation (f z.1) z.2)
      invFun := fun z => (z.1,torusRotation (-f z.1) z.2)
      left_inv := fun z => Prod.ext rfl (by
        change torusRotation (-f z.1) (torusRotation (f z.1) z.2)=z.2
        rw [←torusRotation_add,neg_add_cancel,torusRotation_zero])
      right_inv := fun z => Prod.ext rfl (by
        change torusRotation (f z.1) (torusRotation (-f z.1) z.2)=z.2
        rw [←torusRotation_add,add_neg_cancel,torusRotation_zero])
      continuous_toFun := continuous_fst.prodMk ((torusRotation_continuous r).comp
        ((f.continuous.comp continuous_fst).prodMk continuous_snd))
      continuous_invFun := continuous_fst.prodMk ((torusRotation_continuous r).comp
        ((f.continuous.comp continuous_fst).neg.prodMk continuous_snd)) }
  exact ⟨e,fun _ => rfl,fun x => Prod.ext rfl (torusRotation_zeroVector (f x))⟩

theorem torusFiberHomeomorphism_apply {r : ℕ} {X : Type} [TopologicalSpace X]
    (f : C(X,Fin r→CircleAdd)) (z : X × Fiber (2*r)) :
    (torusFiberHomeomorphism f).val z=(z.1,torusRotation (f z.1) z.2) :=
  rfl

def torusFiberHomeomorphismHom (r : ℕ) (X : Type) [TopologicalSpace X] :
    Multiplicative C(X,Fin r→CircleAdd) →* FiberHomeomorphism X (Fiber (2*r)) where
  toFun a := torusFiberHomeomorphism a.toAdd
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    exact Prod.ext rfl (torusRotation_zero z.2)
  map_mul' a b := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    exact Prod.ext rfl (torusRotation_add (a.toAdd z.1) (b.toAdd z.1) z.2)

theorem torusFiberHomeomorphism_changeBase {r : ℕ} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (g : C(Y,X)) (f : C(X,Fin r→CircleAdd)) :
    FiberHomeomorphism.changeBase g (torusFiberHomeomorphism f)=torusFiberHomeomorphism (f.comp g) := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  rfl

def torusSingularRotation (r : ℕ) : additiveSingularMonoid (Fin r→CircleAdd) ⟶
    singularFiberHomeomorphisms (Fiber (2*r)) where
  app n := MonCat.ofHom (torusFiberHomeomorphismHom r (SimplexWeight n.unop))
  naturality n m f := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro t
    exact (torusFiberHomeomorphism_changeBase (simplexWeightsMap f.unop) t.toAdd).symm

def torusSingularOrthogonalRotation (r : ℕ) :
    additiveSingularMonoid (Fin r→CircleAdd) ⟶ singularOrthogonalFiberHomeomorphisms (2*r) where
  app n := MonCat.ofHom ((torusFiberHomeomorphismHom r (SimplexWeight n.unop)).codRestrict
    (orthogonalFiberHomeomorphismGroup (SimplexWeight n.unop) (2*r))
    fun t x u v => torusRotation_dotProduct (t.toAdd x) u v)
  naturality n m f := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro t
    apply Subtype.ext
    exact (torusFiberHomeomorphism_changeBase (simplexWeightsMap f.unop) t.toAdd).symm

theorem torusSingularRotation_factors (r : ℕ) :
    torusSingularOrthogonalRotation r ≫ singularOrthogonalFiberHomeomorphisms_inclusion (2*r)=
      torusSingularRotation r := rfl

def torusOrthogonalClassifying (r : ℕ) : torusClassifyingSimplicialSet r ⟶
    orthogonalBundleClassifyingSimplicialSet (2*r) :=
  additiveBarComparison (Fin r→CircleAdd) ≫
    simplicialMonoidClassifyingSpace_map (torusSingularOrthogonalRotation r)

def torusRotationToGerms (r : ℕ) : additiveSingularMonoid (Fin r→CircleAdd) ⟶
    singularFiberGerms (Fiber (2*r)) :=
  torusSingularRotation r ≫ singularFiberHomeomorphisms_toGerms (Fiber (2*r))

def torusGermClassifying (r : ℕ) : torusClassifyingSimplicialSet r ⟶
    germClassifyingSimplicialSet (Fiber (2*r)) :=
  additiveBarComparison (Fin r→CircleAdd) ≫ simplicialMonoidClassifyingSpace_map (torusRotationToGerms r)

def torusStableGermClassifying (r : ℕ) : torusClassifyingSimplicialSet r ⟶
    stableGermClassifyingSimplicialSet :=
  torusGermClassifying r ≫ germClassifying_toStable (2*r)

def torusStableOrthogonalClassifying (r : ℕ) : torusClassifyingSimplicialSet r ⟶
    stableOrthogonalBundleClassifyingSimplicialSet :=
  torusOrthogonalClassifying r ≫ colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) (2*r)

theorem torusStableGermClassifying_factor (r : ℕ) :
    torusStableOrthogonalClassifying r ≫ stableOrthogonalToTopologicalBundleClassifyingSimplicial ≫
      stableTopologicalToGermClassifying=torusStableGermClassifying r := by
  let d := 2*r
  let O := Functor.ofSequence orthogonalBundleClassifying_stabilize
  let T := Functor.ofSequence topologicalBundleClassifying_stabilize
  let G := Functor.ofSequence germClassifying_stabilize
  let u : O ⟶ T := NatTrans.ofSequence (F:=O) (G:=T) orthogonalToTopologicalBundleClassifying fun j => by
    dsimp only [O,T]
    rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
    exact orthogonalToTopologicalBundleClassifying_stabilize j
  let v : T ⟶ G := NatTrans.ofSequence (F:=T) (G:=G) topologicalToGermClassifying fun j => by
    dsimp only [T,G]
    rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
    exact topologicalToGermClassifying_stabilize j
  let a : torusClassifyingSimplicialSet r ⟶ O.obj d := torusOrthogonalClassifying r
  have hfinite : a ≫ orthogonalToTopologicalBundleClassifying d ≫ topologicalToGermClassifying d =
      torusGermClassifying r := by
    let m := torusSingularOrthogonalRotation r
    let j := singularOrthogonalFiberHomeomorphisms_inclusion d
    let k := singularFiberHomeomorphisms_toGerms (Fiber d)
    let b := additiveBarComparison (Fin r→CircleAdd)
    have hm : m ≫ j ≫ k=torusRotationToGerms r :=
      (Category.assoc m j k).symm.trans
        (congrArg (fun f => f ≫ k) (torusSingularRotation_factors r))
    calc
      _ = b ≫ simplicialMonoidClassifyingSpace_map (m ≫ j ≫ k) := by
        change (b ≫ simplicialMonoidClassifyingSpace_map m) ≫
          simplicialMonoidClassifyingSpace_map j ≫ simplicialMonoidClassifyingSpace_map k = _
        simp only [simplicialMonoidClassifyingSpace_map_comp,Category.assoc]
      _ = _ := congrArg (fun f => b ≫ simplicialMonoidClassifyingSpace_map f) hm
  change (a ≫ colimit.ι O d) ≫ colimMap u ≫ colimMap v = torusGermClassifying r ≫ colimit.ι G d
  calc
    _ = a ≫ (colimit.ι O d ≫ colimMap u ≫ colimMap v) := Category.assoc _ _ _
    _ = a ≫ (u.app d ≫ v.app d ≫ colimit.ι G d) :=
      congrArg (fun f => a ≫ f) ((ι_colimMap_assoc u d (colimMap v)).trans
        (congrArg (fun f => u.app d ≫ f) (ι_colimMap v d)))
    _ = (a ≫ orthogonalToTopologicalBundleClassifying d ≫ topologicalToGermClassifying d) ≫ colimit.ι G d := by
      change a ≫ u.app d ≫ v.app d ≫ colimit.ι G d = (a ≫ u.app d ≫ v.app d) ≫ colimit.ι G d
      simp only [Category.assoc]
    _ = _ := congrArg (fun f => f ≫ colimit.ι G d) hfinite

def TorusBarSimplex.rotationRepresentative {r : ℕ} {n : SimplexCategory}
    (p : TorusBarSimplex r n) (i j : Fin (n.len+1)) : GermRepresentative (2*r) n where
  coordinates := (torusFiberHomeomorphism (p.vertices j-p.vertices i)).val.toOpenPartialHomeomorph
  zero_mem _ := Set.mem_univ _
  zero_apply x := FiberHomeomorphism.zero_apply _ x
  projection_eq z _ := FiberHomeomorphism.fst_apply _ z

def TorusBarSimplex.rotationGerms {r : ℕ} {n : SimplexCategory} (p : TorusBarSimplex r n) :
    GermBarSimplex (2*r) n :=
  p.rotationRepresentative

theorem TorusBarSimplex.rotationGerms_germ {r : ℕ} {n : SimplexCategory}
    (p : TorusBarSimplex r n) (i j : Fin (n.len+1)) :
    (p.rotationGerms i j).germ=
      FiberGerm.fromFiberHomeomorphism _ _ (torusFiberHomeomorphism (p.vertices j-p.vertices i)) :=
  rfl

theorem TorusBarSimplex.rotationGerms_valid {r : ℕ} {n : SimplexCategory} (p : TorusBarSimplex r n) :
    IsGermBarSimplex p.rotationGerms := by
  rw [isGermBarSimplex_iff]
  constructor
  · intro i
    rw [rotationGerms_germ,sub_self]
    change FiberGerm.fromFiberHomeomorphism _ _ (torusFiberHomeomorphismHom r (Weight n) 1)=1
    rw [map_one,map_one]
  · intro i j k
    simp only [rotationGerms_germ]
    change (FiberGerm.fromFiberHomeomorphism _ _).comp (torusFiberHomeomorphismHom r (Weight n))
        (Multiplicative.ofAdd (p.vertices k-p.vertices i))=
      (FiberGerm.fromFiberHomeomorphism _ _).comp (torusFiberHomeomorphismHom r (Weight n))
        (Multiplicative.ofAdd (p.vertices k-p.vertices j))*
      (FiberGerm.fromFiberHomeomorphism _ _).comp (torusFiberHomeomorphismHom r (Weight n))
        (Multiplicative.ofAdd (p.vertices j-p.vertices i))
    rw [←map_mul]
    congr 1
    change _=Multiplicative.ofAdd ((p.vertices k-p.vertices j)+(p.vertices j-p.vertices i))
    congr 1
    abel

theorem TorusBarSimplex.rotationGerms_isRotation {r : ℕ} {n : SimplexCategory} (p : TorusBarSimplex r n) :
    IsTorusRotation p p.rotationGerms := by
  intro i j
  exact Eventually.of_forall fun z => torusFiberHomeomorphism_apply (p.vertices j-p.vertices i) z

theorem TorusBarSimplex.rotationGerms_arrows {r : ℕ} {n : SimplexCategory} (p : TorusBarSimplex r n) :
    p.rotationGerms.arrows=(torusGermClassifying r).app (op n) p.toAdditive := by
  let A : ExistingBarSimplex (2*r) n := (torusGermClassifying r).app (op n) p.toAdditive
  change p.rotationGerms.arrows=A
  refine ComposableArrows.ext (F:=p.rotationGerms.arrows) (G:=A) (fun _ => rfl) ?_
  intro i hi
  let u : (⟨i,by omega⟩ : Fin (n.len+1)) ⟶ (⟨i+1,by omega⟩ : Fin (n.len+1)) :=
    homOfLE (Fin.mk_le_mk.mpr (Nat.le_add_right i 1))
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change p.rotationGerms.arrows.map u=A.map u
  exact (GermBarSimplex.arrows_map (rotationGerms_valid p) u).trans (rotationGerms_germ p _ _)

private theorem normalizedPontryagin_restrict_cochain (i r : ℕ)
    (c : StableCochain (4*(i+1))) (hc : IsStableCocycle c) (hn : NormalizedPontryagin i c) :
    ∃ a : simplicialCochains (torusClassifyingSimplicialSet r) (4*(i+1)-1),
      cochainPullback (torusStableGermClassifying r) (stableCochainDesc c hc) -
        (fun p : (torusClassifyingSimplicialSet r) _⦋4*(i+1)⦌ =>
          elementaryPontryagin (i+1) (TorusBarSimplex.ofAdditive p)) =
      simplicialCoboundary a := by
  obtain ⟨correction,hcor⟩ := hn r
  refine ⟨fun p => correction (TorusBarSimplex.ofAdditive p),?_⟩
  funext p
  let t : TorusBarSimplex r ⦋4*(i+1)⦌ := TorusBarSimplex.ofAdditive p
  let g := t.rotationGerms
  have hg : IsGermBarSimplex g := t.rotationGerms_valid
  have he : ((torusGermClassifying r).app _ p) = g.arrows := by
    let u : AdditiveBarSimplex (Fin r→RealCircle) ⦋4*(i+1)⦌ := p
    exact (t.rotationGerms_arrows.trans
      (congrArg (fun v : AdditiveBarSimplex (Fin r→RealCircle) ⦋4*(i+1)⦌ =>
        (torusGermClassifying r).app _ v) (TorusBarSimplex.toAdditive_ofAdditive u))).symm
  change stableCochainDesc c hc
      ((germClassifying_toStable (2*r)).app _ ((torusGermClassifying r).app _ p)) -
        elementaryPontryagin (i+1) t = _
  have hp : stableCochainDesc c hc
      ((germClassifying_toStable (2*r)).app _ ((torusGermClassifying r).app _ p))=c (2*r) g :=
    (congrArg (fun a => stableCochainDesc c hc ((germClassifying_toStable (2*r)).app _ a)) he).trans
      ((stableCochainDesc_stage c hc _ _).trans (stableCochainStage_arrows hc hg))
  exact (congrArg (fun z => z-elementaryPontryagin (i+1) t) hp).trans
    (hcor t g hg t.rotationGerms_isRotation)

theorem normalizedPontryagin_restrict (i r : ℕ)
    (c : StableCochain (4*(i+1))) (hc : IsStableCocycle c) (hn : NormalizedPontryagin i c) :
    simplicialClassPullback (torusStableGermClassifying r) (4*(i+1))
        (simplicialFreeCohomologyClass (stableCochainDesc c hc)) =
      simplicialFreeCohomologyClass
        (fun p : (torusClassifyingSimplicialSet r) _⦋4*(i+1)⦌ =>
          elementaryPontryagin (i+1) (TorusBarSimplex.ofAdditive p)) := by
  rw [simplicialClassPullback_classes _ _ (stableCochainDesc_closed c hc)]
  obtain ⟨a,ha⟩ := normalizedPontryagin_restrict_cochain i r c hc hn
  exact simplicialClass_eq_of_sub_coboundary a ha

end Novikov.PontryaginDef
