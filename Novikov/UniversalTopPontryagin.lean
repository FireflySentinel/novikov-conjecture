module

public import Novikov.ComplexTorusRealification
public import Novikov.TorusUnitaryDiagonal
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Matrix

namespace Novikov.PontryaginDef

private theorem complexRealification_dotProduct {n : ℕ} (u v : Fin n → ℂ) :
    complexTorusRealHomeomorph n u ⬝ᵥ complexTorusRealHomeomorph n v=(star u ⬝ᵥ v).re := by
  let e := complexPlaneCoordinates n
  change (∑ k, complexTorusRealCoordinates u k*complexTorusRealCoordinates v k)=_
  rw [←e.sum_comp (fun k => complexTorusRealCoordinates u k*complexTorusRealCoordinates v k)]
  unfold dotProduct
  change (∑ x : Fin n × Fin 2, complexTorusRealCoordinates u (realCoordinate x.1 x.2)*
    complexTorusRealCoordinates v (realCoordinate x.1 x.2))=Complex.reCLM (∑ j,star u j*v j)
  rw [Fintype.sum_prod_type,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.sum_univ_two,complexTorusRealCoordinates_apply,ite_true,
    ite_eq_right (by decide : (1:Fin 2)≠0)]
  change (u j).re*(v j).re+(u j).im*(v j).im=(star (u j)*v j).re
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

private theorem unitary_mulVec_inner {n : ℕ} (a : Matrix.unitaryGroup (Fin n) ℂ) (u v : Fin n → ℂ) :
    star (a.val *ᵥ u) ⬝ᵥ (a.val *ᵥ v)=star u ⬝ᵥ v := by
  have ha : a.valᴴ*a.val=1 := Matrix.mem_unitaryGroup_iff'.mp a.property
  rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,ha,Matrix.vecMul_one]

def unitaryRealifiedAction {n : ℕ} (a : Matrix.unitaryGroup (Fin n) ℂ) (v : Fiber (2*n)) : Fiber (2*n) :=
  complexTorusRealHomeomorph n (a.val *ᵥ (complexTorusRealHomeomorph n).symm v)

theorem unitaryRealifiedAction_one {n : ℕ} (v : Fiber (2*n)) :
    unitaryRealifiedAction (1 : Matrix.unitaryGroup (Fin n) ℂ) v=v := by
  unfold unitaryRealifiedAction
  change complexTorusRealHomeomorph n ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ
    (complexTorusRealHomeomorph n).symm v)=v
  rw [Matrix.one_mulVec,Homeomorph.apply_symm_apply]

theorem unitaryRealifiedAction_mul {n : ℕ} (a b : Matrix.unitaryGroup (Fin n) ℂ) (v : Fiber (2*n)) :
    unitaryRealifiedAction (a*b) v=unitaryRealifiedAction a (unitaryRealifiedAction b v) := by
  let E := complexTorusRealHomeomorph n
  change E ((a.val*b.val) *ᵥ E.symm v)=E (a.val *ᵥ E.symm (E (b.val *ᵥ E.symm v)))
  rw [Homeomorph.symm_apply_apply,Matrix.mulVec_mulVec]

theorem unitaryRealifiedAction_zero {n : ℕ} (a : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryRealifiedAction a 0=0 := by
  let E := complexTorusRealHomeomorph n
  have h : E.symm (0 : Fiber (2*n))=0 :=
    E.injective ((E.apply_symm_apply 0).trans (complexTorusRealHomeomorph_zero n).symm)
  change E (a.val *ᵥ E.symm 0)=0
  rw [h,Matrix.mulVec_zero]
  exact complexTorusRealHomeomorph_zero n

theorem unitaryRealifiedAction_dotProduct {n : ℕ} (a : Matrix.unitaryGroup (Fin n) ℂ)
    (u v : Fiber (2*n)) : unitaryRealifiedAction a u ⬝ᵥ unitaryRealifiedAction a v=u ⬝ᵥ v := by
  let E := complexTorusRealHomeomorph n
  let x := E.symm u
  let y := E.symm v
  calc
    _ = (star (a.val *ᵥ x) ⬝ᵥ (a.val *ᵥ y)).re := complexRealification_dotProduct _ _
    _ = (star x ⬝ᵥ y).re := congrArg Complex.re (unitary_mulVec_inner a x y)
    _ = E x ⬝ᵥ E y := (complexRealification_dotProduct x y).symm
    _ = _ := congrArg₂ dotProduct (E.apply_symm_apply u) (E.apply_symm_apply v)

theorem unitaryRealifiedAction_continuous (n : ℕ) :
    Continuous (fun z : Matrix.unitaryGroup (Fin n) ℂ × Fiber (2*n) => unitaryRealifiedAction z.1 z.2) :=
  (complexTorusRealHomeomorph n).continuous.comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((complexTorusRealHomeomorph n).symm.continuous.comp continuous_snd))

theorem unitaryRealificationFamily_continuous {X : Type} [TopologicalSpace X] {n : ℕ}
    (f : C(X,Matrix.unitaryGroup (Fin n) ℂ)) :
    Continuous (fun z : X × Fiber (2*n) => (z.1,unitaryRealifiedAction (f z.1) z.2)) := by
  have h : Continuous (fun z : X × Fiber (2*n) => (f z.1,z.2)) :=
    (f.continuous.comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun z : X × Fiber (2*n) => unitaryRealifiedAction (f z.1) z.2) :=
    (unitaryRealifiedAction_continuous n).comp h
  exact continuous_fst.prodMk hc

theorem unitaryRealificationFamily_inv_continuous {X : Type} [TopologicalSpace X] {n : ℕ}
    (f : C(X,Matrix.unitaryGroup (Fin n) ℂ)) :
    Continuous (fun z : X × Fiber (2*n) => (z.1,unitaryRealifiedAction (f z.1)⁻¹ z.2)) := by
  let g : C(X,Matrix.unitaryGroup (Fin n) ℂ) := ⟨fun x => (f x)⁻¹,f.continuous.inv⟩
  exact unitaryRealificationFamily_continuous g

def unitaryRealificationFiber {X : Type} [TopologicalSpace X] {n : ℕ}
    (f : C(X,Matrix.unitaryGroup (Fin n) ℂ)) : OrthogonalFiberHomeomorphism X (2*n) := by
  let H : (X × Fiber (2*n)) ≃ₜ X × Fiber (2*n) :=
    { toFun := fun z => (z.1,unitaryRealifiedAction (f z.1) z.2)
      invFun := fun z => (z.1,unitaryRealifiedAction (f z.1)⁻¹ z.2)
      left_inv := fun z => Prod.ext rfl (by
        change unitaryRealifiedAction (f z.1)⁻¹ (unitaryRealifiedAction (f z.1) z.2)=z.2
        rw [←unitaryRealifiedAction_mul,inv_mul_cancel,unitaryRealifiedAction_one])
      right_inv := fun z => Prod.ext rfl (by
        change unitaryRealifiedAction (f z.1) (unitaryRealifiedAction (f z.1)⁻¹ z.2)=z.2
        rw [←unitaryRealifiedAction_mul,mul_inv_cancel,unitaryRealifiedAction_one])
      continuous_toFun := unitaryRealificationFamily_continuous f
      continuous_invFun := unitaryRealificationFamily_inv_continuous f }
  exact ⟨⟨H,fun _ => rfl,fun x => Prod.ext rfl (unitaryRealifiedAction_zero (f x))⟩,
    fun x u v => unitaryRealifiedAction_dotProduct (f x) u v⟩

def unitaryRealificationFiberHom (n : ℕ) (X : Type) [TopologicalSpace X] :
    C(X,Matrix.unitaryGroup (Fin n) ℂ) →* OrthogonalFiberHomeomorphism X (2*n) where
  toFun := unitaryRealificationFiber
  map_one' := Subtype.ext (Subtype.ext (Homeomorph.ext fun z => Prod.ext rfl (unitaryRealifiedAction_one z.2)))
  map_mul' f g := Subtype.ext (Subtype.ext (Homeomorph.ext fun z => Prod.ext rfl
    (unitaryRealifiedAction_mul (f z.1) (g z.1) z.2)))

def unitaryRealificationSingular (n : ℕ) : singularTopologicalMonoid (Matrix.unitaryGroup (Fin n) ℂ) ⟶
    singularOrthogonalFiberHomeomorphisms (2*n) where
  app q := MonCat.ofHom (unitaryRealificationFiberHom n (SimplexWeight q.unop))
  naturality _ _ _ := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    rfl

def unitaryRealificationClassifying (n : ℕ) : unitaryBundleClassifyingSimplicialSet n ⟶
    orthogonalBundleClassifyingSimplicialSet (2*n) :=
  simplicialMonoidClassifyingSpace_map (unitaryRealificationSingular n)

private theorem unitaryRealifiedAction_diagonal {n : ℕ} (t : Fin n → RealCircle) (v : Fiber (2*n)) :
    unitaryRealifiedAction (torusUnitaryDiagonal n t) v=torusRotation t v := by
  apply planeComplexVector_injective n
  funext i
  let E := complexTorusRealHomeomorph n
  change planeComplexVector (complexTorusRealCoordinates ((torusUnitaryDiagonalMatrix n t) *ᵥ E.symm v)) i=
    planeComplexVector (torusRotation t v) i
  rw [complexTorusRealCoordinates_left,planeComplexVector_torusRotation]
  exact Matrix.mulVec_diagonal _ _ _

private theorem torusDiagonalSingular_realification (n : ℕ) :
    torusDiagonalSingular n ≫ unitaryRealificationSingular n=torusSingularOrthogonalRotation n := by
  apply NatTrans.ext
  funext q
  apply MonCat.hom_ext
  apply MonoidHom.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  let t : Multiplicative (C(SimplexWeight q.unop,Fin n→CircleAdd)) := f
  change (z.1,unitaryRealifiedAction (torusUnitaryDiagonal n (t.toAdd z.1)) z.2)=
    (z.1,torusRotation (t.toAdd z.1) z.2)
  exact Prod.ext rfl (unitaryRealifiedAction_diagonal (t.toAdd z.1) z.2)

theorem torusOrthogonalClassifying_realification (n : ℕ) :
    torusDiagonalClassifying n ≫ unitaryRealificationClassifying n=torusOrthogonalClassifying n := by
  let a := additiveBarComparison (Fin n→RealCircle)
  let b := torusDiagonalSingular n
  let c := unitaryRealificationSingular n
  calc
    _ = a ≫ (simplicialMonoidClassifyingSpace_map b ≫ simplicialMonoidClassifyingSpace_map c) :=
      Category.assoc _ _ _
    _ = a ≫ simplicialMonoidClassifyingSpace_map (b ≫ c) :=
      congrArg (fun t => a ≫ t) (simplicialMonoidClassifyingSpace_map_comp b c).symm
    _ = _ := congrArg (fun t => a ≫ simplicialMonoidClassifyingSpace_map t)
      (torusDiagonalSingular_realification n)

theorem unitaryRealifiedAction_complexification_apply {n : ℕ} (a : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : Fiber (2*n)) (i : Fin n) (b : Fin 2) :
    unitaryRealifiedAction (orthogonalComplexification n a) v (realCoordinate i b)=
      (a.val *ᵥ fun j => v (realCoordinate j b)) i := by
  let z := (complexTorusRealHomeomorph n).symm v
  have hre (j : Fin n) : (z j).re=v (realCoordinate j 0) := by
    change (planeComplexVector v j).re=_
    simp [planeComplexVector]
  have him (j : Fin n) : (z j).im=v (realCoordinate j 1) := by
    change (planeComplexVector v j).im=_
    simp [planeComplexVector]
  change complexTorusRealCoordinates (((orthogonalComplexification n a).val) *ᵥ z) (realCoordinate i b)=_
  rw [complexTorusRealCoordinates_apply]
  fin_cases b
  · change Complex.reCLM (∑ j : Fin n,(a.val i j:ℂ)*z j)=∑ j,a.val i j*v (realCoordinate j 0)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => (Complex.re_ofReal_mul _ _).trans
      (congrArg (fun y : ℝ => a.val i j*y) (hre j)))
  · change Complex.imCLM (∑ j : Fin n,(a.val i j:ℂ)*z j)=∑ j,a.val i j*v (realCoordinate j 1)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => (Complex.im_ofReal_mul _ _).trans
      (congrArg (fun y : ℝ => a.val i j*y) (him j)))

private theorem realCoordinate_castSucc {n : ℕ} (j : Fin n) (b : Fin 2) :
    realCoordinate j.castSucc b=(realCoordinate j b).castSucc.castSucc := by
  apply Fin.ext
  rfl

private theorem realCoordinate_last_zero (n : ℕ) :
    realCoordinate (Fin.last n) 0=(Fin.last (2*n)).castSucc := by
  apply Fin.ext
  change 0+2*n=2*n
  exact Nat.zero_add _

private theorem realCoordinate_last_one (n : ℕ) :
    realCoordinate (Fin.last n) 1=Fin.last (2*n+1) := by
  apply Fin.ext
  change 1+2*n=2*n+1
  exact Nat.add_comm _ _

private theorem unitaryStabilization_mulVec (n : ℕ) (a : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin (n+1) → ℂ) :
    unitaryStabilizationMatrix n a *ᵥ z=Fin.snoc (a *ᵥ Fin.init z) (z (Fin.last n)) := by
  funext j
  change (∑ k, Matrix.fromBlocks a 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (finSumFinEquiv.symm j) (finSumFinEquiv.symm k)*z k)=_
  rw [Fin.sum_univ_castSucc]
  cases j using Fin.lastCases with
  | last => simp [finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_last]
  | cast j => simp [finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_last,Matrix.mulVec,dotProduct,Fin.init]

theorem unitaryRealifiedAction_stabilize {n : ℕ} (a : Matrix.unitaryGroup (Fin n) ℂ)
    (v : Fiber (2*(n+1))) :
    unitaryRealifiedAction (unitaryStabilization n a) v=
      Fin.snoc (Fin.snoc (unitaryRealifiedAction a (Fin.init (Fin.init v)))
        (v (Fin.last (2*n)).castSucc)) (v (Fin.last (2*n+1))) := by
  let E := complexTorusRealHomeomorph n
  let E' := complexTorusRealHomeomorph (n+1)
  have hinit : Fin.init (E'.symm v)=E.symm (Fin.init (Fin.init v)) := by
    funext j
    change planeComplexVector v j.castSucc=planeComplexVector (Fin.init (Fin.init v)) j
    unfold planeComplexVector
    rw [realCoordinate_castSucc,realCoordinate_castSucc]
    rfl
  let w := unitaryRealifiedAction a (Fin.init (Fin.init v))
  let w' : Fiber (2*(n+1)) := Fin.snoc (Fin.snoc w (v (Fin.last (2*n)).castSucc)) (v (Fin.last (2*n+1)))
  funext k
  obtain ⟨⟨j,b⟩,rfl⟩ := (complexPlaneCoordinates (n+1)).surjective k
  change complexTorusRealCoordinates (unitaryStabilizationMatrix n a.val *ᵥ E'.symm v)
    (realCoordinate j b)=w' (realCoordinate j b)
  rw [unitaryStabilization_mulVec,hinit,complexTorusRealCoordinates_apply]
  cases j using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    fin_cases b
    · change (planeComplexVector v (Fin.last n)).re=w' (realCoordinate (Fin.last n) 0)
      simp [w',planeComplexVector,realCoordinate_last_zero]
    · change (planeComplexVector v (Fin.last n)).im=w' (realCoordinate (Fin.last n) 1)
      simp [w',planeComplexVector,realCoordinate_last_one]
  | cast j =>
    simp only [w',realCoordinate_castSucc,Fin.snoc_castSucc]
    exact (complexTorusRealCoordinates_apply _ _ _).symm

private theorem unitaryRealificationSingular_stabilize (n : ℕ) :
    singularTopologicalMonoid_map (unitaryStabilization n) (unitaryStabilization_continuous n) ≫
      unitaryRealificationSingular (n+1) =
    unitaryRealificationSingular n ≫ singularOrthogonalFiberHomeomorphisms_stabilize (2*n) ≫
      singularOrthogonalFiberHomeomorphisms_stabilize (2*n+1) := by
  apply NatTrans.ext
  funext q
  apply MonCat.hom_ext
  apply MonoidHom.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  let f' : C(SimplexWeight q.unop,Matrix.unitaryGroup (Fin n) ℂ) := f
  change (z.1,unitaryRealifiedAction (unitaryStabilization n (f' z.1)) z.2)=
    (z.1,Fin.snoc (Fin.snoc (unitaryRealifiedAction (f' z.1) (Fin.init (Fin.init z.2)))
      (z.2 (Fin.last (2*n)).castSucc)) (z.2 (Fin.last (2*n+1))))
  exact Prod.ext rfl (unitaryRealifiedAction_stabilize (f' z.1) z.2)

theorem unitaryRealificationClassifying_stabilize (n : ℕ) :
    unitaryBundleClassifying_stabilize n ≫ unitaryRealificationClassifying (n+1) =
    unitaryRealificationClassifying n ≫ orthogonalBundleClassifying_stabilize (2*n) ≫
      orthogonalBundleClassifying_stabilize (2*n+1) := by
  let f := singularTopologicalMonoid_map (unitaryStabilization n) (unitaryStabilization_continuous n)
  let r := unitaryRealificationSingular n
  let p := singularOrthogonalFiberHomeomorphisms_stabilize (2*n)
  let q := singularOrthogonalFiberHomeomorphisms_stabilize (2*n+1)
  calc
    _ = simplicialMonoidClassifyingSpace_map (f ≫ unitaryRealificationSingular (n+1)) :=
      (simplicialMonoidClassifyingSpace_map_comp _ _).symm
    _ = simplicialMonoidClassifyingSpace_map (r ≫ p ≫ q) :=
      congrArg simplicialMonoidClassifyingSpace_map (unitaryRealificationSingular_stabilize n)
    _ = _ := (simplicialMonoidClassifyingSpace_map_comp r (p ≫ q)).trans
      (congrArg (fun h => simplicialMonoidClassifyingSpace_map r ≫ h)
        (simplicialMonoidClassifyingSpace_map_comp p q))

def unitaryToStableOrthogonalClassifying (n : ℕ) :
    unitaryBundleClassifyingSimplicialSet n ⟶ stableOrthogonalBundleClassifyingSimplicialSet :=
  unitaryRealificationClassifying n ≫ colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) (2*n)

private theorem unitaryToStableOrthogonalClassifying_stabilize (n : ℕ) :
    unitaryBundleClassifying_stabilize n ≫ unitaryToStableOrthogonalClassifying (n+1)=
      unitaryToStableOrthogonalClassifying n := by
  let O := Functor.ofSequence orthogonalBundleClassifying_stabilize
  let p (i : ℕ) : O.obj i ⟶ O.obj (i+1) := orthogonalBundleClassifying_stabilize i
  have hp (i : ℕ) : p i ≫ colimit.ι O (i+1)=colimit.ι O i := by
    let f : i ⟶ i+1 := homOfLE (Nat.le_add_right i 1)
    have h : O.map f=p i := Functor.ofSequence_map_homOfLE_succ _ _
    exact (congrArg (fun a => a ≫ colimit.ι O (i+1)) h.symm).trans (colimit.w O f)
  let b : unitaryBundleClassifyingSimplicialSet n ⟶ O.obj (2*n) := unitaryRealificationClassifying n
  let b' : unitaryBundleClassifyingSimplicialSet (n+1) ⟶ O.obj (2*n+1+1) := unitaryRealificationClassifying (n+1)
  let a := unitaryBundleClassifying_stabilize n
  change a ≫ b' ≫ colimit.ι O (2*n+1+1)=b ≫ colimit.ι O (2*n)
  calc
    _ = (a ≫ b') ≫ colimit.ι O (2*n+1+1) := (Category.assoc _ _ _).symm
    _ = (b ≫ p (2*n) ≫ p (2*n+1)) ≫ colimit.ι O (2*n+1+1) :=
      congrArg (fun t => t ≫ colimit.ι O (2*n+1+1)) (unitaryRealificationClassifying_stabilize n)
    _ = b ≫ p (2*n) ≫ (p (2*n+1) ≫ colimit.ι O (2*n+1+1)) := by simp only [Category.assoc]
    _ = b ≫ p (2*n) ≫ colimit.ι O (2*n+1) := congrArg (fun t => b ≫ p (2*n) ≫ t) (hp _)
    _ = _ := congrArg (fun t => b ≫ t) (hp _)

def stableUnitaryRealificationClassifying : stableUnitaryBundleClassifyingSimplicialSet ⟶
    stableOrthogonalBundleClassifyingSimplicialSet :=
  colimit.desc (Functor.ofSequence unitaryBundleClassifying_stabilize)
    (Cocone.mk stableOrthogonalBundleClassifyingSimplicialSet
      (NatTrans.ofSequence unitaryToStableOrthogonalClassifying fun n => by
        change (Functor.ofSequence unitaryBundleClassifying_stabilize).map
          (homOfLE (Nat.le_add_right n 1)) ≫ unitaryToStableOrthogonalClassifying (n+1) =
          unitaryToStableOrthogonalClassifying n ≫ 𝟙 _
        rw [Functor.ofSequence_map_homOfLE_succ,Category.comp_id]
        exact unitaryToStableOrthogonalClassifying_stabilize n))

def torusStableUnitaryClassifying (n : ℕ) : torusClassifyingSimplicialSet n ⟶
    stableUnitaryBundleClassifyingSimplicialSet :=
  torusDiagonalClassifying n ≫ colimit.ι (Functor.ofSequence unitaryBundleClassifying_stabilize) n

theorem torusStableOrthogonalClassifying_realification (n : ℕ) :
    torusStableUnitaryClassifying n ≫ stableUnitaryRealificationClassifying=
      torusStableOrthogonalClassifying n := by
  let U := Functor.ofSequence unitaryBundleClassifying_stabilize
  let O := Functor.ofSequence orthogonalBundleClassifying_stabilize
  let t : torusClassifyingSimplicialSet n ⟶ U.obj n := torusDiagonalClassifying n
  let f : colimit U ⟶ colimit O := stableUnitaryRealificationClassifying
  let u : U.obj n ⟶ colimit O := unitaryToStableOrthogonalClassifying n
  let d : U.obj n ⟶ O.obj (2*n) := unitaryRealificationClassifying n
  have h : colimit.ι U n ≫ f=u := by
    unfold f stableUnitaryRealificationClassifying
    exact colimit.ι_desc _ n
  change (t ≫ colimit.ι U n) ≫ f=torusOrthogonalClassifying n ≫ colimit.ι O (2*n)
  calc
    _ = t ≫ (colimit.ι U n ≫ f) := Category.assoc _ _ _
    _ = t ≫ u := congrArg (fun a => t ≫ a) h
    _ = (t ≫ d) ≫ colimit.ι O (2*n) := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun a => a ≫ colimit.ι O (2*n)) (torusOrthogonalClassifying_realification n)

theorem torusStableGermClassifying_unitary_factor (n : ℕ) :
    torusStableUnitaryClassifying n ≫ stableUnitaryRealificationClassifying ≫
      stableOrthogonalToTopologicalBundleClassifyingSimplicial ≫ stableTopologicalToGermClassifying =
    torusStableGermClassifying n := by
  let j := stableOrthogonalToTopologicalBundleClassifyingSimplicial ≫ stableTopologicalToGermClassifying
  calc
    _ = (torusStableUnitaryClassifying n ≫ stableUnitaryRealificationClassifying) ≫ j :=
      (Category.assoc _ _ _).symm
    _ = torusStableOrthogonalClassifying n ≫ j :=
      congrArg (fun a => a ≫ j) (torusStableOrthogonalClassifying_realification n)
    _ = _ := torusStableGermClassifying_factor n

end Novikov.PontryaginDef
