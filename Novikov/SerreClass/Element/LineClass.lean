module

public import Novikov.SerreClass.Element.BundleClass
public import Novikov.ProjectiveFirstChernNonzero
public import Novikov.TorusFraming
public import Novikov.GrassmannSpanning

@[expose] public section

noncomputable section

open Matrix Set Function Topology CategoryTheory Opposite HomologicalComplex
open Novikov.PontryaginDef
open scoped Simplicial unitInterval ComplexConjugate Kronecker

namespace Novikov.Serre

open VectorK

theorem class_eq_of_sub_coboundary {S : SSet.{0}} {n : ℕ} (a b : simplicialCochains S (n+1))
    (h : simplicialCochains S n) (ha : simplicialCoboundary a = 0)
    (hb : simplicialCoboundary b = 0)
    (e : ∀ z, simplicialFreeEval a z = simplicialFreeEval b z +
      simplicialFreeEval (simplicialCoboundary h) z) :
    simplicialFreeCohomologyClass a = simplicialFreeCohomologyClass b := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨z,rfl⟩ := chainClass_surjective (freeSimplicialComplex S) (n+1) w
  rw [simplicialFreeCohomologyClass_eval a ha,simplicialFreeCohomologyClass_eval b hb]
  set w : freeSimplicialChain S (n+1) := z.1 with hw
  have closed : (freeSimplicialComplex S).d (n+1) n w = 0 := LinearMap.mem_ker.mp z.2
  rw [freeSimplicialComplex_d] at closed
  have closed' : freeSimplicialBoundary S n w = 0 := closed
  have c := simplicialFreeEval_coboundary h w
  rw [closed',map_zero] at c
  change simplicialFreeEval a w = simplicialFreeEval b w
  rw [e w,c,add_zero]

def barClass {S : SSet.{0}} (a : S ⟶ additiveBarSimplicialSet RealCircle) :
    simplicialFreeCohomology S 2 :=
  simplicialClassPullback a 2 (simplicialFreeCohomologyClass firstChernCochain)

theorem barClass_cochain {S : SSet.{0}} (a : S ⟶ additiveBarSimplicialSet RealCircle) :
    barClass a = simplicialFreeCohomologyClass (cochainPullback a firstChernCochain) :=
  simplicialClassPullback_classes _ _ firstChernCochain_cocycle

theorem barClass_comp {S T : SSet.{0}} (f : S ⟶ T)
    (a : T ⟶ additiveBarSimplicialSet RealCircle) :
    barClass (f ≫ a) = simplicialClassPullback f 2 (barClass a) :=
  (simplicialClassPullback_comp f a 2 _).symm

def barAdd {S : SSet.{0}} (a b : S ⟶ additiveBarSimplicialSet RealCircle) :
    S ⟶ additiveBarSimplicialSet RealCircle where
  app n := TypeCat.ofHom fun s => AdditiveBarSimplex.add
    (show AdditiveBarSimplex RealCircle n.unop from a.app n s)
    (show AdditiveBarSimplex RealCircle n.unop from b.app n s)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro s
    have x := ConcreteCategory.congr_hom (a.naturality f) s
    have y := ConcreteCategory.congr_hom (b.naturality f) s
    change AdditiveBarSimplex.add _ _ = AdditiveBarSimplex.restrict f.unop
      (AdditiveBarSimplex.add _ _)
    rw [AdditiveBarSimplex.restrict_add]
    exact congrArg₂ AdditiveBarSimplex.add x y

theorem barClass_add {S : SSet.{0}} (a b : S ⟶ additiveBarSimplicialSet RealCircle) :
    barClass (barAdd a b) = barClass a + barClass b := by
  have closed : ∀ c : S ⟶ additiveBarSimplicialSet RealCircle,
      simplicialCoboundary (cochainPullback c firstChernCochain) = 0 := fun c =>
    cochainPullback_cocycle c _ firstChernCochain_cocycle
  set x := cochainPullback a firstChernCochain with hx
  set y := cochainPullback b firstChernCochain with hy
  have sum : simplicialCoboundary (x+y) = 0 := by
    funext s
    have p := congrFun (closed a) s
    have q := congrFun (closed b) s
    rw [← hx] at p
    rw [← hy] at q
    change simplicialCoboundary (x+y) s = 0
    have add : simplicialCoboundary (x+y) s =
        simplicialCoboundary x s + simplicialCoboundary y s := by
      unfold simplicialCoboundary
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact mul_add _ _ _
    rw [add,p,q]
    exact add_zero _
  have split : simplicialFreeCohomologyClass (x+y) =
      simplicialFreeCohomologyClass x + simplicialFreeCohomologyClass y := by
    unfold simplicialFreeCohomologyClass
    rw [simplicialFreeEval_add]
    exact LinearMap.add_comp _ _ _
  rw [barClass_cochain,barClass_cochain,barClass_cochain,← hx,← hy,← split]
  let h : simplicialCochains S 1 := fun s => (circleBarEdgeChoice_addCorrection
    (show AdditiveBarSimplex RealCircle ⦋1⦌ from a.app _ s)
    (show AdditiveBarSimplex RealCircle ⦋1⦌ from b.app _ s) : ℚ)
  refine class_eq_of_sub_coboundary _ _ h (closed _) sum fun z => ?_
  rw [← LinearMap.add_apply,← simplicialFreeEval_add]
  have e : cochainPullback (barAdd a b) firstChernCochain = (x+y) + simplicialCoboundary h := by
    funext s
    have key := firstChernCochain_add
      (show AdditiveBarSimplex RealCircle ⦋2⦌ from a.app _ s)
      (show AdditiveBarSimplex RealCircle ⦋2⦌ from b.app _ s)
    have face : ∀ i : Fin 3, h (S.δ i s) = (circleBarEdgeChoice_addCorrection
        ((additiveBarSimplicialSet RealCircle).δ i (a.app _ s))
        ((additiveBarSimplicialSet RealCircle).δ i (b.app _ s)) : ℚ) := by
      intro i
      have p := ConcreteCategory.congr_hom (SimplicialObject.δ_naturality a i) s
      have q := ConcreteCategory.congr_hom (SimplicialObject.δ_naturality b i) s
      change (circleBarEdgeChoice_addCorrection
        (show AdditiveBarSimplex RealCircle ⦋1⦌ from a.app _ (S.δ i s))
        (show AdditiveBarSimplex RealCircle ⦋1⦌ from b.app _ (S.δ i s)) : ℚ) = _
      exact congrArg₂ (fun u v => (circleBarEdgeChoice_addCorrection u v : ℚ)) p q
    have d : simplicialCoboundary h s = ∑ i : Fin 3, (-1:ℚ)^i.val * h (S.δ i s) := by
      unfold simplicialCoboundary
      refine Finset.sum_congr rfl fun i _ => ?_
      rfl
    change firstChernCochain (AdditiveBarSimplex.add _ _) =
      (firstChernCochain _ + firstChernCochain _) + simplicialCoboundary h s
    rw [d,Finset.sum_congr rfl fun i _ => by rw [face i]]
    linear_combination key
  rw [e]

theorem barClass_zero {S : SSet.{0}} (a : S ⟶ additiveBarSimplicialSet RealCircle)
    (h : barAdd a a = a) : barClass a = 0 := by
  have e := barClass_add a a
  rw [h] at e
  exact left_eq_add.mp e

theorem classPullback_add {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ)
    (a b : simplicialFreeCohomology T n) :
    simplicialClassPullback f n (a+b) =
      simplicialClassPullback f n a + simplicialClassPullback f n b := by
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.add_apply,simplicialClassPullback_apply_homology,
    simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology]
  rfl

theorem classPullback_zero {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) :
    simplicialClassPullback f n 0 = 0 := by
  have h := classPullback_add f n 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem cover_dualClass {X ι κ : Type} [TopologicalSpace X] {A : CircleAtlas X ι}
    (C : A.OpenCover κ) :
    simplicialClassPullback C.small.ι 2 (dualClass X 2 C.firstChern) = barClass C.classifying := by
  have a : (C.homologyIso 2).toLinearEquiv.dualMap C.firstChern = barClass C.classifying := by
    refine LinearMap.ext fun z => ?_
    let H := C.homologyIso 2
    let e := HomologicalComplex.homologyMap (freeSimplicialComplexMap C.classifying) 2
    let t := HomologicalComplex.homologyMap
      (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv 2
    change firstChernSimplicialClass (t (e (H.inv (H.hom z)))) = _
    have hz : H.inv (H.hom z) = z := ConcreteCategory.congr_hom H.hom_inv_id z
    unfold barClass
    rw [hz,simplicialClassPullback_apply_homology]
    change firstChernSimplicialClass (t (e z)) =
      simplicialFreeCohomologyClass firstChernCochain (e z)
    obtain ⟨w,hw⟩ := chainClass_surjective
      (freeSimplicialComplex (additiveBarSimplicialSet RealCircle)) 2 (e z)
    rw [← hw,firstChernSimplicialClass_eval_free,
      simplicialFreeCohomologyClass_eval _ firstChernCochain_cocycle]
  rw [← a]
  refine LinearMap.ext fun z => ?_
  rw [simplicialClassPullback_apply_homology]
  rfl

structure LineData (X : Type) [TopologicalSpace X] where
  n : ℕ
  J : Type
  atlas : CircleAtlas X J
  K : Type
  cover : atlas.OpenCover K
  sect : ∀ j, C(atlas.base j, Fin n → ℂ)
  unit : ∀ j x, star (sect j x) ⬝ᵥ sect j x = 1
  transition : ∀ i j (x : X) (hi : x ∈ atlas.base i) (hj : x ∈ atlas.base j),
    sect j ⟨x,hj⟩ = (realCircleHomeomorph (atlas.transition i j ⟨x,hi,hj⟩) : ℂ) • sect i ⟨x,hi⟩
  proj : C(X, Matrix (Fin n) (Fin n) ℂ)
  spans : ∀ j x, proj x.1 = vecMulVec (sect j x) (star (sect j x))

namespace LineData

variable {X : Type} [TopologicalSpace X] (L : LineData X)

theorem exists_base (x : X) : ∃ j, x ∈ L.atlas.base j :=
  mem_iUnion.mp (L.atlas.cover (mem_univ x))

def bundle : Bundle X where
  n := L.n
  proj := L.proj
  idem x := by
    obtain ⟨j,hj⟩ := L.exists_base x
    rw [show L.proj x = _ from L.spans j ⟨x,hj⟩,vecMulVec_mul_vecMulVec,L.unit]
    simp
  herm x := by
    obtain ⟨j,hj⟩ := L.exists_base x
    rw [show L.proj x = _ from L.spans j ⟨x,hj⟩,conjTranspose_vecMulVec,star_star]

def column (v : Fin L.n → ℂ) : Matrix (Fin L.n) (Fin 1) ℂ := replicateCol (Fin 1) v

theorem column_orthonormal (j : L.J) (x : L.atlas.base j) :
    (L.column (L.sect j x))ᴴ * L.column (L.sect j x) = 1 := by
  refine Matrix.ext fun a b => ?_
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain rfl : b = 0 := Subsingleton.elim _ _
  exact L.unit j x

theorem column_spans (j : L.J) (x : L.atlas.base j) :
    L.column (L.sect j x) * (L.column (L.sect j x))ᴴ = L.proj x.1 := by
  rw [L.spans j x]
  refine Matrix.ext fun a b => ?_
  rw [mul_apply,Fin.sum_univ_one]
  rfl

theorem columns : Columns L.bundle 1 := by
  intro x
  obtain ⟨j,hj⟩ := L.exists_base x
  exact ⟨L.column (L.sect j ⟨x,hj⟩),L.column_orthonormal j _,L.column_spans j _⟩

def c1 : rationalCohomology (TopCat.of X) 2 := L.cover.firstChern

def trivial (X : Type) [TopologicalSpace X] : LineData X where
  n := 1
  J := Unit
  atlas :=
    { base := fun _ => univ
      open_base := fun _ => isOpen_univ
      cover := fun _ _ => mem_iUnion.mpr ⟨(),mem_univ _⟩
      transition := fun _ _ => 0
      transition_self := fun _ _ => rfl
      transition_trans := fun _ _ _ _ _ _ _ => (add_zero 0).symm }
  K := Unit
  cover :=
    { sets := fun _ => univ
      open_sets := fun _ => isOpen_univ
      cover := fun _ _ => mem_iUnion.mpr ⟨(),mem_univ _⟩
      chart := fun _ => ()
      chart_mem := fun _ _ _ => subset_univ _ }
  sect _ := ContinuousMap.const _ 1
  unit _ _ := by simp [dotProduct]
  transition _ _ _ _ _ := by
    change (1 : Fin 1 → ℂ) = (realCircleHomeomorph (0 : RealCircle) : ℂ) • 1
    rw [realCircleHomeomorph_zero,Circle.coe_one,one_smul]
  proj := ContinuousMap.const X 1
  spans _ _ := by
    refine Matrix.ext fun a b => ?_
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    simp [vecMulVec]

theorem c1_trivial (X : Type) [TopologicalSpace X] : (trivial X).c1 = 0 := by
  have z : barClass (trivial X).cover.classifying = 0 := by
    refine barClass_zero _ ?_
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    refine AdditiveBarSimplex.extensionality _ _ (funext fun i => ?_)
    exact add_zero (0 : C(SimplexWeight n.unop, RealCircle))
  have h := cover_dualClass (trivial X).cover
  rw [z] at h
  have i := restrict_injective (X := X) (trivial X).cover.sets (trivial X).cover.open_sets
    (trivial X).cover.cover 2
    (h.trans (classPullback_zero _ 2).symm)
  exact (freeSingularHomologyIso (TopCat.of X) 2).toLinearEquiv.dualMap.injective
    (i.trans (map_zero _).symm)

def pull {Y : Type} [TopologicalSpace Y] (f : C(Y,X)) : LineData Y where
  n := L.n
  J := L.J
  atlas :=
    { base := fun j => f ⁻¹' L.atlas.base j
      open_base := fun j => (L.atlas.open_base j).preimage f.continuous
      cover := fun y _ => by
        obtain ⟨j,hj⟩ := L.exists_base (f y)
        exact mem_iUnion.mpr ⟨j,hj⟩
      transition := fun i j => (L.atlas.transition i j).comp
        ⟨fun y => ⟨f y.1,y.2⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩
      transition_self := fun i y => L.atlas.transition_self i ⟨f y.1,y.2⟩
      transition_trans := fun i j k y hi hj hk => L.atlas.transition_trans i j k (f y) hi hj hk }
  K := L.K
  cover :=
    { sets := fun k => f ⁻¹' L.cover.sets k
      open_sets := fun k => (L.cover.open_sets k).preimage f.continuous
      cover := fun y _ => by
        obtain ⟨k,hk⟩ := mem_iUnion.mp (L.cover.cover (mem_univ (f y)))
        exact mem_iUnion.mpr ⟨k,hk⟩
      chart := fun y => L.cover.chart (f y)
      chart_mem := fun k y hy => preimage_mono (L.cover.chart_mem k (f y) hy) }
  sect j := (L.sect j).comp
    ⟨fun y => ⟨f y.1,y.2⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  unit j y := L.unit j _
  transition i j y hi hj := L.transition i j (f y) hi hj
  proj := L.proj.comp f
  spans j y := L.spans j ⟨f y.1,y.2⟩

theorem c1_pull {Y : Type} [TopologicalSpace Y] (f : C(Y,X)) :
    (L.pull f).c1 = rationalCohomologyMap (TopCat.ofHom f) 2 L.c1 := by
  set D := (L.pull f).cover with hD
  have hf : ∀ k, ∃ k', f '' D.sets k ⊆ L.cover.sets k' := fun k =>
    ⟨k,image_subset_iff.mpr fun _ hy => hy⟩
  set τ : (D.small : SSet.{0}) ⟶ (L.cover.small : SSet.{0}) :=
    smallSingularSubcomplex_map (A := TopCat.of Y) (B := TopCat.of X)
      (TopCat.ofHom f) D.sets L.cover.sets hf with hτ
  have square : τ ≫ L.cover.small.ι = D.small.ι ≫ TopCat.toSSet.map (TopCat.ofHom f) := rfl
  have c : D.classifying = τ ≫ L.cover.classifying := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    exact AdditiveBarSimplex.extensionality _ _ (funext fun i => rfl)
  have h : simplicialClassPullback D.small.ι 2 (dualClass Y 2 (L.pull f).c1) =
      simplicialClassPullback D.small.ι 2
        (dualClass Y 2 (rationalCohomologyMap (TopCat.ofHom f) 2 L.c1)) := by
    change simplicialClassPullback D.small.ι 2 (dualClass Y 2 D.firstChern) = _
    rw [cover_dualClass,c,barClass_comp,← cover_dualClass,dualClass_map,
      simplicialClassPullback_comp,square,← simplicialClassPullback_comp]
    rfl
  exact (freeSingularHomologyIso (TopCat.of Y) 2).toLinearEquiv.dualMap.injective
    (restrict_injective D.sets D.open_sets D.cover 2 h)

def tensorVec {a b : ℕ} (v : Fin a → ℂ) (w : Fin b → ℂ) : Fin (a*b) → ℂ :=
  fun i => v (finProdFinEquiv.symm i).1 * w (finProdFinEquiv.symm i).2

theorem tensorVec_dot {a b : ℕ} (v : Fin a → ℂ) (w : Fin b → ℂ) :
    star (tensorVec v w) ⬝ᵥ tensorVec v w = (star v ⬝ᵥ v) * (star w ⬝ᵥ w) := by
  unfold dotProduct
  rw [Finset.sum_mul_sum,← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ fun z => ?_).symm
  unfold tensorVec
  simp only [Pi.star_apply,Equiv.symm_apply_apply,star_mul']
  ring

theorem continuous_tensorVec {Z : Type*} [TopologicalSpace Z] {a b : ℕ} {v : Z → Fin a → ℂ}
    {w : Z → Fin b → ℂ} (hv : Continuous v) (hw : Continuous w) :
    Continuous fun z => tensorVec (v z) (w z) :=
  continuous_pi fun _ => ((continuous_apply _).comp hv).mul ((continuous_apply _).comp hw)

def tensor (M : LineData X) : LineData X where
  n := L.n * M.n
  J := L.J × M.J
  atlas :=
    { base := fun j => L.atlas.base j.1 ∩ M.atlas.base j.2
      open_base := fun j => (L.atlas.open_base j.1).inter (M.atlas.open_base j.2)
      cover := fun x _ => by
        obtain ⟨a,ha⟩ := L.exists_base x
        obtain ⟨b,hb⟩ := M.exists_base x
        exact mem_iUnion.mpr ⟨(a,b),ha,hb⟩
      transition := fun i j =>
        (L.atlas.transition i.1 j.1).comp
            ⟨fun x => ⟨x.1,x.2.1.1,x.2.2.1⟩,continuous_subtype_val.subtype_mk _⟩ +
          (M.atlas.transition i.2 j.2).comp
            ⟨fun x => ⟨x.1,x.2.1.2,x.2.2.2⟩,continuous_subtype_val.subtype_mk _⟩
      transition_self := fun i x => by
        change L.atlas.transition i.1 i.1 ⟨x.1,x.2.1,x.2.1⟩ +
          M.atlas.transition i.2 i.2 ⟨x.1,x.2.2,x.2.2⟩ = 0
        rw [L.atlas.transition_self i.1 ⟨x.1,x.2.1⟩,M.atlas.transition_self i.2 ⟨x.1,x.2.2⟩,
          add_zero]
      transition_trans := fun i j k x hi hj hk => by
        change L.atlas.transition i.1 k.1 ⟨x,hi.1,hk.1⟩ +
              M.atlas.transition i.2 k.2 ⟨x,hi.2,hk.2⟩ =
          (L.atlas.transition j.1 k.1 ⟨x,hj.1,hk.1⟩ + M.atlas.transition j.2 k.2 ⟨x,hj.2,hk.2⟩) +
            (L.atlas.transition i.1 j.1 ⟨x,hi.1,hj.1⟩ +
              M.atlas.transition i.2 j.2 ⟨x,hi.2,hj.2⟩)
        rw [L.atlas.transition_trans i.1 j.1 k.1 x hi.1 hj.1 hk.1,
          M.atlas.transition_trans i.2 j.2 k.2 x hi.2 hj.2 hk.2]
        abel }
  K := L.K × M.K
  cover :=
    { sets := fun k => L.cover.sets k.1 ∩ M.cover.sets k.2
      open_sets := fun k => (L.cover.open_sets k.1).inter (M.cover.open_sets k.2)
      cover := fun x _ => by
        obtain ⟨a,ha⟩ := mem_iUnion.mp (L.cover.cover (mem_univ x))
        obtain ⟨b,hb⟩ := mem_iUnion.mp (M.cover.cover (mem_univ x))
        exact mem_iUnion.mpr ⟨(a,b),ha,hb⟩
      chart := fun x => (L.cover.chart x,M.cover.chart x)
      chart_mem := fun k x hx => inter_subset_inter (L.cover.chart_mem k.1 x hx.1)
        (M.cover.chart_mem k.2 x hx.2) }
  sect j := ⟨fun x => tensorVec (L.sect j.1 ⟨x.1,x.2.1⟩) (M.sect j.2 ⟨x.1,x.2.2⟩),
    continuous_tensorVec ((L.sect j.1).continuous.comp (continuous_subtype_val.subtype_mk _))
      ((M.sect j.2).continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  unit j x := by
    change star (tensorVec _ _) ⬝ᵥ tensorVec _ _ = 1
    rw [tensorVec_dot,L.unit,M.unit,mul_one]
  transition i j x hi hj := by
    change tensorVec (L.sect j.1 ⟨x,hj.1⟩) (M.sect j.2 ⟨x,hj.2⟩) =
      (realCircleHomeomorph (L.atlas.transition i.1 j.1 ⟨x,hi.1,hj.1⟩ +
        M.atlas.transition i.2 j.2 ⟨x,hi.2,hj.2⟩) : ℂ) •
          tensorVec (L.sect i.1 ⟨x,hi.1⟩) (M.sect i.2 ⟨x,hi.2⟩)
    rw [L.transition i.1 j.1 x hi.1 hj.1,M.transition i.2 j.2 x hi.2 hj.2,
      realCircleHomeomorph_add,Circle.coe_mul]
    funext a
    simp only [tensorVec,Pi.smul_apply,smul_eq_mul]
    ring
  proj := ⟨fun x => fun a b => L.proj x (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 *
      M.proj x (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2,
    continuous_matrix fun _ _ => (L.proj.continuous.matrix_elem _ _).mul
      (M.proj.continuous.matrix_elem _ _)⟩
  spans j x := by
    refine Matrix.ext fun a b => ?_
    change L.proj x.1 _ _ * M.proj x.1 _ _ = _
    rw [L.spans j.1 ⟨x.1,x.2.1⟩,M.spans j.2 ⟨x.1,x.2.2⟩]
    change (_ * _) * (_ * _) = tensorVec _ _ a * star (tensorVec _ _ b)
    unfold tensorVec
    rw [star_mul']
    simp only [Pi.star_apply]
    change _ = (L.sect j.1 _ _ * M.sect j.2 _ _) * (_ * _)
    ring

theorem c1_tensor (M : LineData X) : (L.tensor M).c1 = L.c1 + M.c1 := by
  set D := (L.tensor M).cover with hD
  let DL : L.atlas.OpenCover (L.K × M.K) :=
    { sets := D.sets
      open_sets := D.open_sets
      cover := D.cover
      chart := L.cover.chart
      chart_mem := fun k x hx => inter_subset_left.trans (L.cover.chart_mem k.1 x hx.1) }
  let DM : M.atlas.OpenCover (L.K × M.K) :=
    { sets := D.sets
      open_sets := D.open_sets
      cover := D.cover
      chart := M.cover.chart
      chart_mem := fun k x hx => inter_subset_right.trans (M.cover.chart_mem k.2 x hx.2) }
  let u : (D.small : SSet.{0}) ⟶ additiveBarSimplicialSet RealCircle := DL.classifying
  let v : (D.small : SSet.{0}) ⟶ additiveBarSimplicialSet RealCircle := DM.classifying
  have c : D.classifying = barAdd u v := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    exact AdditiveBarSimplex.extensionality _ _ (funext fun i => rfl)
  have l : L.c1 = DL.firstChern := CircleAtlas.OpenCover.firstChern_independent _ _
  have m : M.c1 = DM.firstChern := CircleAtlas.OpenCover.firstChern_independent _ _
  have eu : barClass u = simplicialClassPullback D.small.ι 2 (dualClass X 2 L.c1) := by
    rw [l]
    exact (cover_dualClass DL).symm
  have ev : barClass v = simplicialClassPullback D.small.ι 2 (dualClass X 2 M.c1) := by
    rw [m]
    exact (cover_dualClass DM).symm
  have h : simplicialClassPullback D.small.ι 2 (dualClass X 2 (L.tensor M).c1) =
      simplicialClassPullback D.small.ι 2 (dualClass X 2 (L.c1 + M.c1)) := by
    change simplicialClassPullback D.small.ι 2 (dualClass X 2 D.firstChern) = _
    rw [cover_dualClass,c,barClass_add,map_add,classPullback_add,eu,ev]
  exact (freeSingularHomologyIso (TopCat.of X) 2).toLinearEquiv.dualMap.injective
    (restrict_injective D.sets D.open_sets D.cover 2 h)

def tautological : LineData (ComplexProjectiveSpace 2) where
  n := 2
  J := Fin 2
  atlas := complexProjectiveCircleAtlas 2
  K := Fin 3
  cover := projectiveLineCover
  sect j := ⟨fun x => (complexProjectiveChartLift j x).1,
    continuous_subtype_val.comp (complexProjectiveChartLift_continuous j)⟩
  unit j x := by
    have h := (complexProjectiveChartLift j x).2
    have e : ∑ a, ((Complex.normSq ((complexProjectiveChartLift j x).1 a) : ℝ) : ℂ) = 1 := by
      exact_mod_cast h
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) e
    exact Complex.normSq_eq_conj_mul_self.symm
  transition i j x hi hj := by
    have t : (realCircleHomeomorph ((complexProjectiveCircleAtlas 2).transition i j
        ⟨x,hi,hj⟩) : ℂ) = (complexProjectiveTransitionCircle i j ⟨x,hi,hj⟩ : ℂ) := by
      change (realCircleHomeomorph (realCircleHomeomorph.symm
        (complexProjectiveTransitionCircle i j ⟨x,hi,hj⟩)) : ℂ) = _
      rw [Homeomorph.apply_symm_apply]
    have base : complexProjectiveProjection 2 (complexProjectiveChartLift j ⟨x,hj⟩) = x :=
      complexProjectiveChartLift_section j ⟨x,hj⟩
    have mem : complexProjectiveProjection 2 (complexProjectiveChartLift j ⟨x,hj⟩) ∈
        complexProjectiveChartDomain 2 i := by
      rw [base]
      exact hi
    have r := complexProjectiveLocal_restore i
      ⟨complexProjectiveChartLift j ⟨x,hj⟩,mem⟩
    change (complexProjectiveChartLift j ⟨x,hj⟩).1 = _ • (complexProjectiveChartLift i ⟨x,hi⟩).1
    rw [t]
    have b : complexProjectiveLocalBase i ⟨complexProjectiveChartLift j ⟨x,hj⟩,mem⟩ =
        ⟨x,hi⟩ := Subtype.ext base
    rw [b] at r
    exact (congrArg Subtype.val r).symm
  proj := ⟨fun p => p.1,continuous_subtype_val⟩
  spans j x := by
    have h := complexProjectiveChartLift_section j x
    exact (congrArg Subtype.val h).symm

theorem c1_tautological : tautological.c1 = complexProjectiveFirstChernClass 1 :=
  projectiveLineCover_firstChern

end LineData

end Novikov.Serre
