module

public import Novikov.LinearClassifying
public import Novikov.SmoothBoundaryLClass
public import Novikov.SmoothHirzebruchClass

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial Matrix Manifold ContDiff

theorem simplicialClassPullback_zero_class {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) :
    simplicialClassPullback f n 0=0 := by
  apply LinearMap.ext
  intro x
  exact simplicialClassPullback_apply_homology f n 0 x

theorem simplicialClassPullback_sub_class {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ)
    (a b : simplicialFreeCohomology T n) :
    simplicialClassPullback f n (a-b)=simplicialClassPullback f n a-simplicialClassPullback f n b := by
  apply LinearMap.ext
  intro x
  refine (simplicialClassPullback_apply_homology f n (a-b) x).trans ?_
  rw [LinearMap.sub_apply]
  exact congr (congrArg _ (simplicialClassPullback_apply_homology f n a x).symm)
    (simplicialClassPullback_apply_homology f n b x).symm

theorem exists_colimit_class {T : ℕ → SSet.{0}} (g : ∀ d, T d ⟶ T (d+1)) (n : ℕ)
    (a : ∀ d, simplicialCochains (T d) (n+1)) (ha : ∀ d, simplicialCoboundary (a d)=0)
    (hg : ∀ d, cochainPullback (g d) (a (d+1))=a d) :
    ∃ A : simplicialFreeCohomology (colimit (Functor.ofSequence g)) (n+1),
      ∀ d, simplicialClassPullback (colimit.ι (Functor.ofSequence g) d) (n+1) A=
        simplicialFreeCohomologyClass (a d) := by
  let F := Functor.ofSequence g
  let E := (evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋n+1⦌)
  let c : F ⋙ E ⟶ (Functor.const ℕ).obj ℚ := NatTrans.ofSequence (fun d => TypeCat.ofHom (a d)) (fun d => by
    apply ConcreteCategory.hom_ext
    intro x
    change a (d+1) ((F.map (homOfLE (Nat.le_add_right d 1))).app _ x)=a d x
    rw [show F.map (homOfLE (Nat.le_add_right d 1))=g d from Functor.ofSequence_map_homOfLE_succ g d]
    exact congrFun (hg d) x)
  have hc := isColimitOfPreserves E (colimit.isColimit F)
  let A : simplicialCochains (colimit F) (n+1) := fun x => hc.desc (Cocone.mk ℚ c) x
  have hA (d : ℕ) : cochainPullback (colimit.ι F d) A=a d := by
    funext x
    exact ConcreteCategory.congr_hom (hc.fac (Cocone.mk ℚ c) d) x
  have hclosed : simplicialCoboundary A=0 := by
    funext y
    have hy := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋n+1+1⦌)) (colimit.isColimit F)
    obtain ⟨d,x,hx⟩ := Types.jointly_surjective_of_isColimit hy y
    have h₁ : simplicialCoboundary (a d) x=simplicialCoboundary A ((colimit.ι F d).app _ x) := by
      rw [←hA d]
      exact congrFun (simplicialCochainPullback_coboundary (colimit.ι F d) A) x
    change (colimit.ι F d).app _ x=y at hx
    rw [←hx]
    exact h₁.symm.trans (congrFun (ha d) x)
  refine ⟨simplicialFreeCohomologyClass A,fun d => ?_⟩
  refine (simplicialClassPullback_classes _ _ hclosed).trans ?_
  exact congrArg _ (hA d)

theorem classifyingMap_injective_of_injective {G H : Type} [TopologicalSpace G] [Monoid G] [ContinuousMul G]
    [TopologicalSpace H] [Monoid H] [ContinuousMul H] (f : G →ₜ* H) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (fun a : (monoidClassifying G) _⦋n⦌ => (monoidClassifyingMap f).app _ a) := by
  intro a b h
  let a' : classifyingSimplex G ⦋n⦌ := a
  let b' : classifyingSimplex G ⦋n⦌ := b
  refine singleObj_functor_ext (F := a') (F' := b') (fun k l u => ?_)
  apply ContinuousMap.ext
  intro x
  apply hf
  exact congrArg (fun c : (monoidClassifying H) _⦋n⦌ =>
    (show C(SimplexWeight ⦋n⦌,H) from (show classifyingSimplex H ⦋n⦌ from c).map u) x) h

theorem orthogonalStabilize_injective (d : ℕ) : Function.Injective (orthogonalStabilize d) := by
  intro a b h
  have h₁ := congrArg (orthogonalToLinear (d+1)) h
  have h₂ (c : OrthogonalMatrices d) : orthogonalToLinear (d+1) (orthogonalStabilize d c)=
      linearStabilize d (orthogonalToLinear d c) :=
    congrArg (fun f : OrthogonalMatrices d →ₜ* LinearGroup (d+1) => f c) (orthogonalToLinear_stabilize d)
  rw [h₂,h₂] at h₁
  have h₃ : blockOne a.val=blockOne b.val := congrArg Units.val h₁
  apply Subtype.ext
  ext p q
  have h₄ := congrFun (congrFun h₃ p.castSucc) q.castSucc
  simpa [blockOne] using h₄

theorem orthogonalStabilize_classifying_square (d : ℕ) :
    monoidClassifyingMap (orthogonalStabilize d) ≫
        simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_matrices (d+1)).inv=
      simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_matrices d).inv ≫
        orthogonalBundleClassifying_stabilize d := by
  have hs : singularTopologicalMonoid_map (orthogonalStabilize d).toMonoidHom (orthogonalStabilize d).continuous_toFun ≫
        (singularOrthogonalFiberHomeomorphisms_matrices (d+1)).inv=
      (singularOrthogonalFiberHomeomorphisms_matrices d).inv ≫ singularOrthogonalFiberHomeomorphisms_stabilize d := by
    apply NatTrans.ext
    funext q
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    let f' : C(SimplexWeight q.unop,OrthogonalMatrices d) := f
    change (z.1,(matrixBlockSum d 1 (f' z.1,1)).val *ᵥ z.2)=
      (z.1,Fin.snoc ((f' z.1).val *ᵥ Fin.init z.2) (z.2 (Fin.last d)))
    exact Prod.ext rfl (matrixBlockSum_one_mulVec d (f' z.1) z.2)
  exact (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans
    ((congrArg simplicialMonoidClassifyingSpace_map hs).trans (simplicialMonoidClassifyingSpace_map_comp _ _))

theorem square_transport {C : Type*} [Category C] {A B A' B' : C} {u : A ⟶ A'} {v : A' ⟶ A} {s : A ⟶ B}
    {s' : A' ⟶ B'} {u' : B ⟶ B'} {v' : B' ⟶ B} (huv : u≫v=𝟙 A) (hvu : v'≫u'=𝟙 B') (h : s'≫v'=v≫s) :
    s≫u'=u≫s' := by
  calc
    _ = (u≫v)≫s≫u' := by rw [huv,Category.id_comp]
    _ = u≫(v≫s)≫u' := by simp only [Category.assoc]
    _ = u≫(s'≫v')≫u' := by rw [h]
    _ = _ := by rw [Category.assoc,hvu,Category.comp_id]

theorem simplicialMonoidClassifyingSpace_map_identity (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) :
    simplicialMonoidClassifyingSpace_map (𝟙 M)=𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem orthogonalMatrix_torus_detection (n : ℕ)
    (Q : ∀ d, simplicialFreeCohomology (monoidClassifying (OrthogonalMatrices d)) (n+1))
    (hQ : ∀ d, simplicialClassPullback (monoidClassifyingMap (orthogonalStabilize d)) (n+1) (Q (d+1))=Q d)
    (ht : ∀ r, simplicialClassPullback (torusRotationClassifying r) (n+1) (Q (2*r))=0) :
    ∀ d, Q d=0 := by
  obtain ⟨a,ha,hcompat⟩ := simplicialCochain_extension
    (S := fun d => monoidClassifying (OrthogonalMatrices d)) n
    (fun d => monoidClassifyingMap (orthogonalStabilize d))
    (fun d => classifyingMap_injective_of_injective _ (orthogonalStabilize_injective d) n) Q hQ
  let u (d : ℕ) := simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_matrices d).hom
  let v (d : ℕ) := simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_matrices d).inv
  have huv (d : ℕ) : u d ≫ v d=𝟙 (orthogonalBundleClassifyingSimplicialSet d) := by
    refine (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans ?_
    rw [Iso.hom_inv_id]
    exact simplicialMonoidClassifyingSpace_map_identity _
  have hvu (d : ℕ) : v d ≫ u d=𝟙 (monoidClassifying (OrthogonalMatrices d)) := by
    refine (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans ?_
    rw [Iso.inv_hom_id]
    exact simplicialMonoidClassifyingSpace_map_identity _
  let b (d : ℕ) : simplicialCochains (orthogonalBundleClassifyingSimplicialSet d) (n+1) :=
    cochainPullback (u d) (a d)
  have hb (d : ℕ) : simplicialCoboundary (b d)=0 := cochainPullback_cocycle _ _ (ha d).1
  have hbc (d : ℕ) : cochainPullback (orthogonalBundleClassifying_stabilize d) (b (d+1))=b d := by
    funext x
    change a (d+1) ((u (d+1)).app _ ((orthogonalBundleClassifying_stabilize d).app _ x))=
      a d ((u d).app _ x)
    have h₁ : orthogonalBundleClassifying_stabilize d ≫ u (d+1)=u d ≫ monoidClassifyingMap (orthogonalStabilize d) :=
      square_transport (huv d) (hvu (d+1)) (orthogonalStabilize_classifying_square d)
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋n+1⦌)) x
    exact (congrArg (a (d+1)) h₂).trans (congrFun (hcompat d) ((u d).app _ x))
  obtain ⟨A,hA⟩ := exists_colimit_class (T := orthogonalBundleClassifyingSimplicialSet)
    orthogonalBundleClassifying_stabilize n b hb hbc
  have hbQ (d : ℕ) : simplicialFreeCohomologyClass (b d)=simplicialClassPullback (u d) (n+1) (Q d) := by
    rw [←(ha d).2,simplicialClassPullback_classes _ _ (ha d).1]
    rfl
  have hA₀ : A=(0 : simplicialFreeCohomology stableOrthogonalBundleClassifyingSimplicialSet (n+1)) := by
    apply stableOrthogonal_torus_detection (n+1)
    funext r
    have h₁ : torusStableOrthogonalClassifying r=torusRotationClassifying r ≫ v (2*r) ≫
        colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) (2*r) := by
      have h₂ : monoidClassifyingMap (unitaryRealificationHom r) ≫ v (2*r)=unitaryRealificationClassifying r := by
        have hr : singularTopologicalMonoid_map (unitaryRealificationHom r).toMonoidHom
            (unitaryRealificationHom r).continuous_toFun ≫
            (singularOrthogonalFiberHomeomorphisms_matrices (2*r)).inv=unitaryRealificationSingular r := by
          apply NatTrans.ext
          funext q
          apply MonCat.hom_ext
          apply MonoidHom.ext
          intro f
          apply Subtype.ext
          apply Subtype.ext
          apply Homeomorph.ext
          intro z
          let f' : C(SimplexWeight q.unop,UnitaryMatrices r) := f
          change (z.1,(unitaryRealificationMatrix r (f' z.1)).val *ᵥ z.2)=
            (z.1,unitaryRealifiedAction (f' z.1) z.2)
          exact Prod.ext rfl (unitaryRealificationMatrix_mulVec r (f' z.1) z.2)
        exact (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans
          (congrArg simplicialMonoidClassifyingSpace_map hr)
      have h₃ : torusRotationClassifying r ≫ v (2*r)=torusOrthogonalClassifying r :=
        ((Category.assoc _ _ _).trans (congrArg (fun m => torusDiagonalClassifying r ≫ m) h₂)).trans
          (torusOrthogonalClassifying_realification r)
      unfold torusStableOrthogonalClassifying
      rw [←h₃]
      exact Category.assoc _ _ _
    have h₄ : simplicialClassPullback (torusStableOrthogonalClassifying r) (n+1) A=0 := by
      rw [h₁]
      refine (simplicialClassPullback_comp _ _ _ _).symm.trans ?_
      refine (congrArg _ (simplicialClassPullback_comp _ _ _ _).symm).trans ?_
      refine (congrArg (fun z => simplicialClassPullback (torusRotationClassifying r) (n+1)
        (simplicialClassPullback (v (2*r)) (n+1) z)) ((hA (2*r)).trans (hbQ (2*r)))).trans ?_
      rw [simplicialClassPullback_comp (v (2*r)) (u (2*r)),hvu,simplicialClassPullback_identity]
      exact ht r
    exact h₄.trans (simplicialClassPullback_zero_class _ _).symm
  intro d
  have h₁ : simplicialClassPullback (u d) (n+1) (Q d)=0 := by
    rw [←hbQ,←hA d,hA₀]
    exact simplicialClassPullback_zero_class _ _
  have h₂ := congrArg (simplicialClassPullback (v d) (n+1)) h₁
  rw [simplicialClassPullback_comp,hvu,simplicialClassPullback_identity] at h₂
  exact h₂.trans (simplicialClassPullback_zero_class _ _)

def linearCocycle {q : ℕ} (c : LinearStableCochain q) (d : ℕ) :
    simplicialCochains (monoidClassifying (LinearGroup d)) q :=
  fun s => c d (linearMatrices (n:=⦋q⦌) s)

theorem linearMatrices_restrict {d : ℕ} {m n : SimplexCategory} (f : m ⟶ n)
    (s : (monoidClassifying (LinearGroup d)).obj (op n)) :
    LinearRestricts f (linearMatrices (n:=n) s)
      (linearMatrices (n:=m) ((monoidClassifying (LinearGroup d)).map f.op s)) := by
  intro i j x
  let s' : classifyingSimplex (LinearGroup d) n := s
  let t : classifyingSimplex (LinearGroup d) m := (monoidClassifying (LinearGroup d)).map f.op s
  have h (k : Fin (m.len+1)) : linearArrow t k x=
      linearArrow s' (f k) (weightMap f x)*(linearArrow s' (f 0) (weightMap f x))⁻¹ := by
    have h₀ : f 0 ≤ f k := f.toOrderHom.monotone (Fin.zero_le k)
    have h₁ : (show C(SimplexWeight n,LinearGroup d) from s'.map (homOfLE (Fin.zero_le (f k))))=
        (show C(SimplexWeight n,LinearGroup d) from s'.map (homOfLE h₀))*
          (show C(SimplexWeight n,LinearGroup d) from s'.map (homOfLE (Fin.zero_le (f 0)))) := by
      rw [show (homOfLE (Fin.zero_le (f k)) : (0 : Fin (n.len+1)) ⟶ f k)=
        homOfLE (Fin.zero_le (f 0)) ≫ homOfLE h₀ from Subsingleton.elim _ _]
      exact s'.map_comp _ _
    have h₂ : linearArrow t k x=(show C(SimplexWeight n,LinearGroup d) from s'.map (homOfLE h₀)) (weightMap f x) := rfl
    rw [h₂]
    exact eq_mul_inv_of_mul_eq (congrArg (fun a : C(SimplexWeight n,LinearGroup d) => a (weightMap f x)) h₁).symm
  change (linearArrow t j x*(linearArrow t i x)⁻¹).val=
    (linearArrow s' (f j) (weightMap f x)*(linearArrow s' (f i) (weightMap f x))⁻¹).val
  rw [h j,h i]
  exact congrArg Units.val (by group)

theorem linearMatrices_stabilize {d : ℕ} {n : SimplexCategory}
    (s : (monoidClassifying (LinearGroup d)).obj (op n)) :
    LinearStabilizes (linearMatrices (n:=n) s)
      (linearMatrices (n:=n) ((monoidClassifyingMap (linearStabilize d)).app (op n) s)) := by
  intro i j x v
  let s' : classifyingSimplex (LinearGroup d) n := s
  let t : classifyingSimplex (LinearGroup (d+1)) n := (monoidClassifyingMap (linearStabilize d)).app (op n) s
  have h (k : Fin (n.len+1)) : linearArrow t k x=linearStabilize d (linearArrow s' k x) := rfl
  have h₁ : linearMatrices t i j x=blockOne (linearMatrices s' i j x) := by
    change (linearArrow t j x*(linearArrow t i x)⁻¹).val=
      blockOne (linearArrow s' j x*(linearArrow s' i x)⁻¹).val
    rw [h,h,←map_inv,←map_mul]
    rfl
  change linearMatrices t i j x *ᵥ v=_
  rw [h₁,blockOne_mulVec]

theorem linearCocycle_closed {q : ℕ} {c : LinearStableCochain q} (hc : IsLinearStableCocycle c) (d : ℕ) :
    simplicialCoboundary (linearCocycle c d)=0 := by
  funext s
  exact hc.2 d (linearMatrices (n:=⦋q+1⦌) s)
    (fun i => linearMatrices (n:=⦋q⦌) ((monoidClassifying (LinearGroup d)).δ i s))
    (linearMatrices_valid _) (fun _ => linearMatrices_valid _)
    (fun i => linearMatrices_restrict (SimplexCategory.δ i) s)

theorem linearCocycle_stabilize {q : ℕ} {c : LinearStableCochain q} (hc : IsLinearStableCocycle c) (d : ℕ) :
    cochainPullback (monoidClassifyingMap (linearStabilize d)) (linearCocycle c (d+1))=linearCocycle c d := by
  funext s
  exact (hc.1 d _ _ (linearMatrices_valid _) (linearMatrices_valid _) (linearMatrices_stabilize s)).symm

theorem torusUnitaryDiagonal_add (r : ℕ) (a b : Fin r→RealCircle) :
    torusUnitaryDiagonal r (a+b)=torusUnitaryDiagonal r a*torusUnitaryDiagonal r b := by
  apply Subtype.ext
  change Matrix.diagonal (fun j => (realCircleHomeomorph (a j+b j):ℂ))=
    Matrix.diagonal (fun j => (realCircleHomeomorph (a j):ℂ))*
      Matrix.diagonal (fun j => (realCircleHomeomorph (b j):ℂ))
  rw [Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun j => ?_)
  rw [realCircleHomeomorph_add]
  rfl

theorem linearMatrices_torus_rotation (r : ℕ) {n : SimplexCategory}
    (p : (torusClassifyingSimplicialSet r).obj (op n)) :
    IsLinearTorusRotation (TorusBarSimplex.ofAdditive (n:=n) p)
      (linearMatrices (n:=n)
        ((torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalToLinear (2*r))).app (op n) p)) := by
  intro i j x v
  let t : TorusBarSimplex r n := TorusBarSimplex.ofAdditive (n:=n) p
  let s : classifyingSimplex (LinearGroup (2*r)) n :=
    (torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalToLinear (2*r))).app (op n) p
  let H := (orthogonalToLinear (2*r)).comp (unitaryRealificationHom r)
  have h (k : Fin (n.len+1)) : linearArrow s k x=H (torusUnitaryDiagonal r (t.vertices k x)) := by
    have h₁ : linearArrow s k x=H (torusUnitaryDiagonal r (t.vertices k x-t.vertices 0 x)) := by
      apply Units.ext
      rfl
    rw [h₁,t.zero_vertex,ContinuousMap.zero_apply,sub_zero]
  have h₂ : linearArrow s j x*(linearArrow s i x)⁻¹=
      H (torusUnitaryDiagonal r (t.vertices j x-t.vertices i x)) := by
    rw [h,h]
    refine (eq_mul_inv_of_mul_eq ?_).symm
    rw [←map_mul,←torusUnitaryDiagonal_add,sub_add_cancel]
  change (linearArrow s j x*(linearArrow s i x)⁻¹).val *ᵥ v=torusRotation (t.vertices j x-t.vertices i x) v
  rw [h₂]
  change (unitaryRealificationMatrix r (torusUnitaryDiagonal r (t.vertices j x-t.vertices i x))).val *ᵥ v=_
  rw [unitaryRealificationMatrix_mulVec]
  exact unitaryRealifiedAction_diagonal _ _ _

theorem linearCocycle_torus (i : ℕ) {c : LinearStableCochain (4*(i+1))} (hc : IsLinearStableCocycle c)
    (hn : LinearNormalizedPontryagin i c) (r : ℕ) :
    simplicialClassPullback (torusRotationClassifying r ≫ monoidClassifyingMap (orthogonalToLinear (2*r)))
        (4*(i+1)) (simplicialFreeCohomologyClass (linearCocycle c (2*r))) =
      simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r (i+1)) := by
  rw [simplicialClassPullback_classes _ _ (linearCocycle_closed hc _)]
  obtain ⟨corr,hcorr⟩ := hn r
  refine simplicialClass_eq_of_sub_coboundary (n:=4*(i+1)-1)
    (fun p => corr (TorusBarSimplex.ofAdditive p)) ?_
  funext p
  exact hcorr (TorusBarSimplex.ofAdditive (n:=⦋4*(i+1)⦌) p) _ (linearMatrices_valid _)
    (linearMatrices_torus_rotation r (n:=⦋4*(i+1)⦌) p)

theorem linearCocycle_classes_eq (i : ℕ) {c c' : LinearStableCochain (4*(i+1))}
    (hc : IsLinearStableCocycle c) (hn : LinearNormalizedPontryagin i c)
    (hc' : IsLinearStableCocycle c') (hn' : LinearNormalizedPontryagin i c') (d : ℕ) :
    simplicialFreeCohomologyClass (linearCocycle c d)=simplicialFreeCohomologyClass (linearCocycle c' d) := by
  let x (e : LinearStableCochain (4*(i+1))) (d : ℕ) :=
    simplicialClassPullback (monoidClassifyingMap (orthogonalToLinear d)) (4*(i+1))
      (simplicialFreeCohomologyClass (linearCocycle e d))
  have hx (e : LinearStableCochain (4*(i+1))) (he : IsLinearStableCocycle e) (d : ℕ) :
      simplicialClassPullback (monoidClassifyingMap (orthogonalStabilize d)) (4*(i+1)) (x e (d+1))=x e d := by
    have h₁ : monoidClassifyingMap (orthogonalStabilize d) ≫ monoidClassifyingMap (orthogonalToLinear (d+1))=
        monoidClassifyingMap (orthogonalToLinear d) ≫ monoidClassifyingMap (linearStabilize d) := by
      rw [←monoidClassifyingMap_comp,←monoidClassifyingMap_comp,orthogonalToLinear_stabilize]
    have h₂ : simplicialClassPullback (monoidClassifyingMap (linearStabilize d)) (4*(i+1))
        (simplicialFreeCohomologyClass (linearCocycle e (d+1)))=simplicialFreeCohomologyClass (linearCocycle e d) := by
      rw [simplicialClassPullback_classes _ _ (linearCocycle_closed he _),linearCocycle_stabilize he]
    change simplicialClassPullback _ _ (simplicialClassPullback _ _ _)=_
    rw [simplicialClassPullback_comp,h₁,←simplicialClassPullback_comp,h₂]
  have ht (e : LinearStableCochain (4*(i+1))) (he : IsLinearStableCocycle e)
      (hne : LinearNormalizedPontryagin i e) (r : ℕ) :
      simplicialClassPullback (torusRotationClassifying r) (4*(i+1)) (x e (2*r))=
        simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r (i+1)) := by
    change simplicialClassPullback _ _ (simplicialClassPullback _ _ _)=_
    rw [simplicialClassPullback_comp]
    exact linearCocycle_torus i he hne r
  have h := orthogonalMatrix_torus_detection (4*(i+1)-1) (fun d => x c d-x c' d)
    (fun d => by
      change simplicialClassPullback (monoidClassifyingMap (orthogonalStabilize d)) (4*(i+1))
        (x c (d+1)-x c' (d+1))=x c d-x c' d
      rw [←hx c hc d,←hx c' hc' d]
      exact simplicialClassPullback_sub_class _ _ _ _)
    (fun r => by
      change simplicialClassPullback (torusRotationClassifying r) (4*(i+1)) (x c (2*r)-x c' (2*r))=0
      have h₁ : simplicialClassPullback (torusRotationClassifying r) (4*(i+1)) (x c (2*r)-x c' (2*r))=
          simplicialClassPullback (torusRotationClassifying r) (4*(i+1)) (x c (2*r))-
            simplicialClassPullback (torusRotationClassifying r) (4*(i+1)) (x c' (2*r)) :=
        simplicialClassPullback_sub_class _ _ _ _
      rw [h₁,ht c hc hn,ht c' hc' hn',sub_self]) d
  have h₁ : x c d=x c' d := sub_eq_zero.mp h
  apply LinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := (orthogonalToLinear_homology_bijective d (4*(i+1))).surjective z
  have h₂ := LinearMap.congr_fun h₁ y
  exact (simplicialClassPullback_apply_homology _ _ _ _).symm.trans
    (h₂.trans (simplicialClassPullback_apply_homology _ _ _ _))

theorem linearMatrices_simplexOf {d : ℕ} {n : SimplexCategory} (g : LinearBarSimplex d n)
    (hg : IsLinearBarSimplex g) : linearMatrices (linearSimplexOf g hg)=g := by
  funext i j
  apply ContinuousMap.ext
  intro x
  let s := linearSimplexOf g hg
  have h : linearArrow s j x*(linearArrow s i x)⁻¹=
      ⟨g i j x,g j i x,by rw [←hg.2 j i j x,hg.1],by rw [←hg.2 i j i x,hg.1]⟩ := by
    refine (eq_mul_inv_of_mul_eq (Units.ext ?_)).symm
    exact (hg.2 0 i j x).symm
  exact congrArg Units.val h

variable {d : ℕ} (M : ClosedOrientedManifold.{0} d)

theorem exists_isSmoothTangentPullback (hM : IsSmoothAtlas M) {q : ℕ} {c : LinearStableCochain (q+1)}
    (hc : IsLinearStableCocycle c) : ∃ a, IsSmoothTangentPullback M q c a := by
  let := M.charts
  have : IsManifold 𝓘(ℝ,Fiber d) ∞ M.space := hM
  have := M.hausdorff
  have := M.compact
  have := M.secondCountable
  obtain ⟨D⟩ := exists_smoothChartCover M.space d
  let a : rationalCohomology M.space (q+1) := D.tangentClass c
  obtain ⟨b,hb⟩ : ∃ b, rationalCohomologyClass M.space (q+1) b=a := by
    obtain ⟨y,hy⟩ := (rationalCohomologyClassEquiv M.space (q+1)).surjective a
    obtain ⟨b,rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨b,hy⟩
  let C : TangentChartCover M := ⟨D.U,D.open_U,D.covers,D.charts,D.chart_contains⟩
  refine ⟨a,b,hb,C,fun x => D.smooth x,?_⟩
  have h₁ : simplicialFreeCohomologyClass (cochainPullback C.small.ι
        (simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1))=
      simplicialFreeCohomologyClass (cochainPullback D.sectionMap (smoothNerveCochain (V:=M.space) (m:=d) c)) := by
    rw [C.cocycleClass_pullback,hb,←simplicialClassPullback_classes _ _ (smoothNerveCochain_closed hc)]
    apply LinearMap.ext
    intro z
    change a ((D.homologyIso (q+1)).hom z)=_
    exact (D.tangentClass_apply c z).trans (simplicialClassPullback_apply_homology _ _ _ _).symm
  obtain ⟨corr,hcorr⟩ := exists_coboundary_of_equal_simplicialClass _ _
    (cochainPullback_cocycle _ _ (rationalCocycle_values_closed M.space (q+1) b))
    (cochainPullback_cocycle _ _ (smoothNerveCochain_closed hc)) h₁
  refine ⟨corr,fun s g _ hg => ?_⟩
  let p : SmoothChartSimplex M.space d ⦋q+1⦌ := D.chartSimplex (n:=⦋q+1⦌) s
  have h₂ : g=p.derivative := by
    funext i j
    apply ContinuousMap.ext
    intro x
    refine Matrix.ext_of_mulVec_single fun k => ?_
    rw [p.derivative_mulVec]
    exact hg i j x _
  rw [h₂]
  exact congrFun hcorr s

def smoothDerivativeClassifying [ChartedSpace (Fiber d) M.space] :
    smoothChartNerve M.space d ⟶ monoidClassifying (LinearGroup d) where
  app n := TypeCat.ofHom fun p =>
    linearSimplexOf (SmoothChartSimplex.derivative (n:=n.unop) p)
      (SmoothChartSimplex.isLinearBarSimplex_derivative (n:=n.unop) p)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro p
    let p' : SmoothChartSimplex M.space d n.unop := p
    refine singleObj_functor_ext (fun k l u => ?_)
    apply ContinuousMap.ext
    intro x
    apply Units.ext
    exact p'.linearRestricts_derivative f.unop k l x

theorem smoothNerveCochain_pullback [ChartedSpace (Fiber d) M.space] {q : ℕ} (c : LinearStableCochain q) :
    smoothNerveCochain (V:=M.space) (m:=d) c=
      cochainPullback (smoothDerivativeClassifying M) (linearCocycle c d) := by
  funext s
  exact congrArg (c d) (linearMatrices_simplexOf (SmoothChartSimplex.derivative (n:=⦋q⦌) s)
    (SmoothChartSimplex.isLinearBarSimplex_derivative (n:=⦋q⦌) s)).symm

theorem isSmoothTangentPullback_unique {q : ℕ} {c c' : LinearStableCochain (q+1)}
    (hc : IsLinearStableCocycle c) (hc' : IsLinearStableCocycle c')
    (he : simplicialFreeCohomologyClass (linearCocycle c d)=simplicialFreeCohomologyClass (linearCocycle c' d))
    {a a' : rationalCohomology M.space (q+1)} (h : IsSmoothTangentPullback M q c a)
    (h' : IsSmoothTangentPullback M q c' a') : a=a' := by
  obtain ⟨b,hb,C,hC,corr,hcorr⟩ := h
  obtain ⟨b',hb',C',hC',corr',hcorr'⟩ := h'
  let := M.charts
  have hκ : simplicialFreeCohomologyClass (smoothNerveCochain (V:=M.space) (m:=d) c)=
      simplicialFreeCohomologyClass (smoothNerveCochain (V:=M.space) (m:=d) c') := by
    rw [smoothNerveCochain_pullback,smoothNerveCochain_pullback,
      ←simplicialClassPullback_classes _ _ (linearCocycle_closed hc d),
      ←simplicialClassPullback_classes _ _ (linearCocycle_closed hc' d),he]
  have main : ∀ (e : LinearStableCochain (q+1)), IsLinearStableCocycle e →
      ∀ (z : rationalCohomology M.space (q+1)) (w : rationalCocycle M.space (q+1)),
      rationalCohomologyClass M.space (q+1) w=z →
      ∀ (E : TangentChartCover M) (hE : ∀ x, IsSmoothChart M (E.charts x))
        (κ : (E.small : SSet.{0}) _⦋q⦌ → ℚ),
      (∀ (s : (E.small : SSet.{0}) _⦋q+1⦌) (g : LinearBarSimplex d ⦋q+1⦌),
          IsLinearBarSimplex g → IsTangentDerivative (E.chartSimplex s) g →
          simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) w.1 s.val-e d g=
            ∑ j : Fin (q+2),(-1 : ℚ)^j.val*κ ((E.small : SSet.{0}).δ j s)) →
      ∃ σ : (E.small : SSet.{0}) ⟶ smoothChartNerve M.space d,
        σ ≫ smoothChartNerveForget=E.small.ι ∧
        (E.homologyIso (q+1)).toLinearEquiv.dualMap z=
          simplicialClassPullback σ (q+1) (simplicialFreeCohomologyClass (smoothNerveCochain e)) := by
    intro e hec z w hw E hE κ hκe
    let σ : (E.small : SSet.{0}) ⟶ smoothChartNerve M.space d :=
      { app := fun n => TypeCat.ofHom fun s =>
          { simplex := s.val
            charts := (E.chartSimplex s).charts
            smooth := fun _ => hE _
            image_mem := (E.chartSimplex s).image_mem }
        naturality := fun n k f => by
          apply ConcreteCategory.hom_ext
          intro s
          apply SmoothChartSimplex.extensionality
          · rfl
          · exact congrArg TangentChartSimplex.charts (E.chartSimplex_natural f.unop s) }
    refine ⟨σ,rfl,?_⟩
    have hab : cochainPullback E.small.ι (simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) w.1)-
        cochainPullback σ (smoothNerveCochain e)=simplicialCoboundary κ := by
      funext s
      let p : SmoothChartSimplex M.space d ⦋q+1⦌ := σ.app _ s
      exact hκe s p.derivative p.isLinearBarSimplex_derivative (fun i k x v => p.derivative_mulVec i k x v)
    have h₁ := simplicialClass_eq_of_sub_coboundary κ hab
    rw [E.cocycleClass_pullback,hw,←simplicialClassPullback_classes σ _ (smoothNerveCochain_closed hec)] at h₁
    exact h₁
  obtain ⟨σ,hσ,h₁⟩ := main c hc a b hb C hC corr hcorr
  obtain ⟨σ',hσ',h₂⟩ := main c' hc' a' b' hb' C' hC' corr' hcorr'
  let U' : M.space×M.space → Set M.space := fun x => C.U x.1∩C'.U x.2
  have hU (i : M.space×M.space) : IsOpen (U' i) := (C.open_U _).inter (C'.open_U _)
  have hcU : (Set.univ : Set M.space) ⊆ ⋃ i,U' i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (C.covers hx)
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (C'.covers hx)
    exact Set.mem_iUnion.mpr ⟨(i,k),hi,hk⟩
  let R := smallSingularSubcomplex M.space U'
  have hR : R ≤ C.small := by
    intro n s hs
    obtain ⟨i,hi⟩ := hs
    exact ⟨i.1,hi.trans Set.inter_subset_left⟩
  have hR' : R ≤ C'.small := by
    intro n s hs
    obtain ⟨i,hi⟩ := hs
    exact ⟨i.2,hi.trans Set.inter_subset_right⟩
  let iR : (R : SSet.{0}) ⟶ C.small := SSet.Subcomplex.homOfLE hR
  let iR' : (R : SSet.{0}) ⟶ C'.small := SSet.Subcomplex.homOfLE hR'
  let f := iR ≫ σ
  let g := iR' ≫ σ'
  have hfg : f≫smoothChartNerveForget=g≫smoothChartNerveForget := by
    change (iR ≫ σ) ≫ smoothChartNerveForget=(iR' ≫ σ') ≫ smoothChartNerveForget
    rw [Category.assoc,Category.assoc,hσ,hσ']
    rfl
  have hmap := freeSimplicialHomologyMap_homotopy (smoothChartNerveHomotopy f g hfg) (q+1)
  have hcomp {T T' T'' : SSet.{0}} (u : T ⟶ T') (w : T' ⟶ T'') :
      homologyMap (freeSimplicialComplexMap (u≫w)) (q+1) =
        homologyMap (freeSimplicialComplexMap u) (q+1) ≫ homologyMap (freeSimplicialComplexMap w) (q+1) := by
    rw [freeSimplicialComplexMap_comp_exact,homologyMap_comp]
  let e := smallSingularSubcomplexHomologyIso U' hU hcU (q+1)
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := e.toLinearEquiv.surjective z
  change a (e.hom w)=a' (e.hom w)
  have hz : (C.homologyIso (q+1)).hom (homologyMap (freeSimplicialComplexMap iR) (q+1) w)=e.hom w :=
    ConcreteCategory.congr_hom
      (smallSingularSubcomplexHomologyIso_natural C.U U' C.open_U C.covers hU hcU hR (q+1)) w
  have hz' : (C'.homologyIso (q+1)).hom (homologyMap (freeSimplicialComplexMap iR') (q+1) w)=e.hom w :=
    ConcreteCategory.congr_hom
      (smallSingularSubcomplexHomologyIso_natural C'.U U' C'.open_U C'.covers hU hcU hR' (q+1)) w
  have h₃ : a (e.hom w)=simplicialFreeCohomologyClass (smoothNerveCochain c)
      (homologyMap (freeSimplicialComplexMap f) (q+1) w) := by
    rw [←hz]
    refine (LinearMap.congr_fun h₁ _).trans ((simplicialClassPullback_apply_homology _ _ _ _).trans ?_)
    exact congrArg _ (ConcreteCategory.congr_hom (hcomp iR σ) w).symm
  have h₄ : a' (e.hom w)=simplicialFreeCohomologyClass (smoothNerveCochain c')
      (homologyMap (freeSimplicialComplexMap g) (q+1) w) := by
    rw [←hz']
    refine (LinearMap.congr_fun h₂ _).trans ((simplicialClassPullback_apply_homology _ _ _ _).trans ?_)
    exact congrArg _ (ConcreteCategory.congr_hom (hcomp iR' σ') w).symm
  rw [h₃,h₄,hκ,hmap]

theorem isSmoothRationalPontryagin_existsUnique (hM : IsSmoothAtlas M) (i : ℕ) :
    ∃! a, IsSmoothRationalPontryagin M i a := by
  obtain ⟨c,hc,hn⟩ := exists_linearNormalizedPontryagin i
  obtain ⟨a,ha⟩ := exists_isSmoothTangentPullback M hM (q:=4*(i+1)-1) (c:=c) hc
  refine ⟨a,⟨c,hc,hn,ha⟩,?_⟩
  rintro a' ⟨c',hc',hn',ha'⟩
  exact isSmoothTangentPullback_unique M (q:=4*(i+1)-1) hc' hc (linearCocycle_classes_eq i hc' hn' hc hn d) ha' ha

theorem isSmoothHirzebruchLClass_existsUnique (hM : IsSmoothAtlas M) (j : ℕ) :
    ∃! a, IsSmoothHirzebruchLClass M j a :=
  isSmoothHirzebruchLClass_existsUnique_of_pontryagin M j
    (fun k => isSmoothRationalPontryagin_existsUnique M hM k.val)

end Novikov.PontryaginDef
