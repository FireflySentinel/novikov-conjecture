module

public import Novikov.SerreClass.PlaneStable
public import Novikov.SerreClass.Projection.Whitney
public import Novikov.ProjectivePontryaginNumbers
public import Novikov.ProjectiveProductPontryagin
public import Novikov.LinearClassifying

@[expose] public section

noncomputable section

open Matrix Set Function CategoryTheory Opposite AlgebraicTopology Novikov.PontryaginDef
open scoped Simplicial Topology unitInterval

namespace Novikov.Serre

abbrev Even' (X : Type) [TopologicalSpace X] :=
  simplicialEvenCohomologyRing (TopCat.toSSet.obj (TopCat.of X))

theorem cohomologyMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (a : rationalCohomology Z n) :
    rationalCohomologyMap (f ≫ g) n a =
      rationalCohomologyMap f n (rationalCohomologyMap g n a) := by
  have h : rationalHomologyMap (f ≫ g) n =
      (rationalHomologyMap g n).comp (rationalHomologyMap f n) := by
    unfold rationalHomologyMap
    rw [Functor.map_comp]
    rfl
  unfold rationalCohomologyMap
  rw [h]
  rfl

theorem cohomologyMap_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (h : f.Homotopic g) (n : ℕ) (a : rationalCohomology (TopCat.of Y) n) :
    rationalCohomologyMap (TopCat.ofHom f) n a = rationalCohomologyMap (TopCat.ofHom g) n a := by
  obtain ⟨H⟩ := h
  have e : rationalHomologyMap (TopCat.ofHom f) n = rationalHomologyMap (TopCat.ofHom g) n :=
    congrArg ModuleCat.Hom.hom (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := ModuleCat.{0} ℚ) (f := TopCat.ofHom f) (g := TopCat.ofHom g) H
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n)
  unfold rationalCohomologyMap
  rw [e]

theorem cohomologyMap_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y : Y)
    (n : ℕ) (hn : 0 < n) (a : rationalCohomology (TopCat.of Y) n) :
    rationalCohomologyMap (TopCat.ofHom (ContinuousMap.const X y)) n a = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have e : TopCat.ofHom (ContinuousMap.const X y) =
      TopCat.ofHom (ContinuousMap.const X PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const PUnit.{1} y) := rfl
  have zero : Limits.IsZero (rationalHomology (TopCat.of PUnit.{1}) (m+1)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℚ) (m+1) (ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.of PUnit.{1}) (by omega)
  have : Subsingleton (rationalHomology (TopCat.of PUnit.{1}) (m+1)) :=
    ModuleCat.subsingleton_of_isZero zero
  rw [e,cohomologyMap_comp]
  have z : rationalCohomologyMap (TopCat.ofHom (ContinuousMap.const PUnit.{1} y)) (m+1) a = 0 :=
    LinearMap.ext fun w => by
      rw [Subsingleton.elim w 0,map_zero,map_zero]
  rw [z,map_zero]

def dualClass (X : Type) [TopologicalSpace X] (n : ℕ) :
    rationalCohomology (TopCat.of X) n →ₗ[ℚ]
      simplicialFreeCohomology (TopCat.toSSet.obj (TopCat.of X)) n :=
  (freeSingularHomologyIso (TopCat.of X) n).toLinearEquiv.dualMap.toLinearMap

theorem dualClass_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (n : ℕ) (a : rationalCohomology (TopCat.of Y) n) :
    dualClass X n (rationalCohomologyMap (TopCat.ofHom f) n a) =
      simplicialClassPullback (TopCat.toSSet.map (TopCat.ofHom f)) n (dualClass Y n a) := by
  refine LinearMap.ext fun z => ?_
  change a (rationalHomologyMap (TopCat.ofHom f) n
      ((freeSingularHomologyIso (TopCat.of X) n).toLinearEquiv z)) =
    simplicialClassPullback (TopCat.toSSet.map (TopCat.ofHom f)) n (dualClass Y n a) z
  rw [simplicialClassPullback_apply_homology]
  obtain ⟨w,rfl⟩ := (freeSingularHomologyIso (TopCat.of X) n).toLinearEquiv.symm.surjective z
  change a (rationalHomologyMap (TopCat.ofHom f) n
      ((freeSingularHomologyIso (TopCat.of X) n).toLinearEquiv
        ((freeSingularHomologyIso (TopCat.of X) n).toLinearEquiv.symm w))) =
    a ((freeSingularHomologyIso (TopCat.of Y) n).toLinearEquiv
      (HomologicalComplex.homologyMap
        (freeSimplicialComplexMap (TopCat.toSSet.map (TopCat.ofHom f))) n
        (rationalSingularHomologyToFree (TopCat.of X) n w)))
  rw [rationalSingularHomologyToFree_natural,LinearEquiv.apply_symm_apply]
  exact congrArg a ((freeSingularHomologyIso (TopCat.of Y) n).toLinearEquiv.apply_symm_apply _).symm

theorem restrict_injective {X : Type} [TopologicalSpace X] {ι : Type} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hc : (univ : Set X) ⊆ ⋃ i, U i) (n : ℕ) :
    Injective (simplicialClassPullback (smallSingularSubcomplex (TopCat.of X) U).ι n) := by
  intro a b h
  refine LinearMap.ext fun z => ?_
  let E := (smallSingularSubcomplexHomologyIso (T := TopCat.of X) U hU hc n).toLinearEquiv
  obtain ⟨w,hw⟩ := E.surjective ((freeSingularHomologyIso (TopCat.of X) n).toLinearEquiv z)
  have e : freeHomologyMap (smallSingularSubcomplex (TopCat.of X) U).ι n w = z :=
    (freeSingularHomologyIso (TopCat.of X) n).toLinearEquiv.injective hw
  have h' := LinearMap.congr_fun h w
  rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology] at h'
  change a (freeHomologyMap _ n w) = b (freeHomologyMap _ n w) at h'
  rwa [e] at h'

theorem frames_class {X : Type} [TopologicalSpace X] {q k d : ℕ} (hq : q = k+d)
    (f : C(X, OrientedPlane q k)) {ι : Type} (U : ι → Set X)
    (hf : ∀ i, ∃ w, f '' U i ⊆ planeCover w)
    (φ : (smallSingularSubcomplex (TopCat.of X) U : SSet.{0}) ⟶ frameNerve q d)
    (hφ : ∀ (n : SimplexCategoryᵒᵖ) (z : (smallSingularSubcomplex (TopCat.of X) U : SSet.{0}).obj n)
      (i : Fin (n.unop.len+1)) (x : Weight n.unop),
      (show FrameSimplex q d n.unop from φ.app n z).frame i x *
          leftInverse ((show FrameSimplex q d n.unop from φ.app n z).frame i x) =
        complementMatrix (f ((TopCat.of X).toSSetObjEquiv n z.val x)))
    {j : ℕ} (c : LinearStableCochain j) :
    simplicialClassPullback (smallSingularSubcomplex (TopCat.of X) U).ι j
        (dualClass X j (rationalCohomologyMap (TopCat.ofHom f) j (planeTangentClass hq c))) =
      simplicialClassPullback φ j (simplicialFreeCohomologyClass (frameCochain c)) := by
  set τ := smallSingularSubcomplex_map (A := TopCat.of X)
    (B := TopCat.of (OrientedPlane q k)) (TopCat.ofHom f) U planeCover hf with hτ
  have square : τ ≫ (planeSmall q k).ι =
      (smallSingularSubcomplex (TopCat.of X) U).ι ≫ TopCat.toSSet.map (TopCat.ofHom f) := rfl
  have r : restrictedClass hq c = simplicialClassPullback (planeSmall q k).ι j
      (dualClass (OrientedPlane q k) j (planeTangentClass hq c)) := rfl
  rw [dualClass_map,simplicialClassPullback_comp,← square,← simplicialClassPullback_comp,← r,
    restrictedClass_frames hq,simplicialClassPullback_comp]
  refine LinearMap.ext fun z => ?_
  rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology,
    freeSimplicialHomologyMap_homotopy (frameHomotopy (τ ≫ planeFrames hq) φ
      fun n s i l x => ?_)]
  refine (planeFrameSimplex_projector hq (n := n.unop) (τ.app n s) i x).trans ?_
  exact (hφ n s l x).symm ▸ rfl

variable (c : ∀ j : ℕ, LinearStableCochain (4*(j+1)))

def planeClass {X : Type} [TopologicalSpace X] {q k : ℕ} (h : k ≤ q)
    (f : C(X, OrientedPlane q k)) (j : ℕ) : rationalCohomology (TopCat.of X) (4*(j+1)) :=
  rationalCohomologyMap (TopCat.ofHom f) (4*(j+1))
    (planeTangentClass (q := q) (k := k) (d := q-k) (by omega) (c j))

theorem planeTangentClass_eq_planeClass {X : Type} [TopologicalSpace X] {q k d : ℕ}
    (hq : q = k+d) (f : C(X, OrientedPlane q k)) (j : ℕ) :
    rationalCohomologyMap (TopCat.ofHom f) (4*(j+1))
      (planeTangentClass hq (c j)) = planeClass c (by omega) f j := by
  obtain rfl : d = q-k := by omega
  rfl

def total {X : Type} [TopologicalSpace X] {q k : ℕ} (h : k ≤ q) (f : C(X, OrientedPlane q k)) :
    PowerSeries (Even' X) :=
  PowerSeries.mk fun n => match n with
    | 0 => 1
    | j+1 => evenClass (TopCat.of X) (planeClass c h f j)

theorem coeff_total_zero {X : Type} [TopologicalSpace X] {q k : ℕ} (h : k ≤ q)
    (f : C(X, OrientedPlane q k)) : PowerSeries.coeff 0 (total c h f) = 1 :=
  PowerSeries.coeff_mk _ _

theorem coeff_total_succ {X : Type} [TopologicalSpace X] {q k : ℕ} (h : k ≤ q)
    (f : C(X, OrientedPlane q k)) (j : ℕ) :
    PowerSeries.coeff (j+1) (total c h f) = evenClass (TopCat.of X) (planeClass c h f j) :=
  PowerSeries.coeff_mk _ _

theorem total_ext {X : Type} [TopologicalSpace X] {q k q' k' : ℕ} {h : k ≤ q} {h' : k' ≤ q'}
    {f : C(X, OrientedPlane q k)} {f' : C(X, OrientedPlane q' k')}
    (e : ∀ j, planeClass c h f j = planeClass c h' f' j) : total c h f = total c h' f' := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => rw [coeff_total_zero,coeff_total_zero]
  | succ j => rw [coeff_total_succ,coeff_total_succ,e]

theorem total_homotopic {X : Type} [TopologicalSpace X] {q k : ℕ} (h : k ≤ q)
    {f g : C(X, OrientedPlane q k)} (e : f.Homotopic g) : total c h f = total c h g :=
  total_ext c fun _ => cohomologyMap_homotopic e _ _

theorem total_const {X : Type} [TopologicalSpace X] {q k : ℕ} (h : k ≤ q)
    (w : OrientedPlane q k) : total c h (ContinuousMap.const X w) = 1 := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => rw [coeff_total_zero,PowerSeries.coeff_one,ite_eq_left rfl]
  | succ j =>
    rw [coeff_total_succ,PowerSeries.coeff_one,ite_eq_right (by omega),planeClass,
      cohomologyMap_const w _ (by omega),
      evenClass_of (TopCat.of X) (n := 2*(j+1)) (by omega)]
    have z : ∀ e : 4*(j+1) = 2*(2*(j+1)),
        (e ▸ (0 : rationalCohomology (TopCat.of X) (4*(j+1)))) =
          (0 : rationalCohomology (TopCat.of X) (2*(2*(j+1)))) := fun e => by
      have : ∀ m (e : 4*(j+1) = m),
          (e ▸ (0 : rationalCohomology (TopCat.of X) (4*(j+1)))) =
            (0 : rationalCohomology (TopCat.of X) m) := by
        rintro m rfl
        rfl
      exact this _ e
    rw [z]
    unfold rationalEvenClass
    rw [map_zero,map_zero]

theorem total_pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q k : ℕ} (h : k ≤ q)
    (f : C(Y, OrientedPlane q k)) (g : C(X,Y)) :
    total c h (f.comp g) =
      PowerSeries.map (simplicialEvenPullback (TopCat.toSSet.map (TopCat.ofHom g)))
        (total c h f) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map]
  cases n with
  | zero => rw [coeff_total_zero,coeff_total_zero,map_one]
  | succ j =>
    rw [coeff_total_succ,coeff_total_succ,
      evenClass_of (TopCat.of X) (n := 2*(j+1)) (by omega),
      evenClass_of (TopCat.of Y) (n := 2*(j+1)) (by omega)]
    have key : ∀ (m : ℕ) (e : 4*(j+1) = m) (a : rationalCohomology (TopCat.of Y) (4*(j+1))),
        (e ▸ rationalCohomologyMap (TopCat.ofHom g) (4*(j+1)) a :
            rationalCohomology (TopCat.of X) m) =
          rationalCohomologyMap (TopCat.ofHom g) m (e ▸ a) := by
      rintro m rfl a
      rfl
    have split : planeClass c h (f.comp g) j =
        rationalCohomologyMap (TopCat.ofHom g) (4*(j+1)) (planeClass c h f j) :=
      cohomologyMap_comp (TopCat.ofHom g) (TopCat.ofHom f) _ _
    rw [split,key,rationalEvenClass_map]

theorem total_projector {X : Type} [TopologicalSpace X] {q k k' : ℕ} (e : k = k') (h : k ≤ q)
    (h' : k' ≤ q) (f : C(X, OrientedPlane q k)) (f' : C(X, OrientedPlane q k'))
    (P : ∀ x, complementMatrix (f x) = complementMatrix (f' x)) : total c h f = total c h' f' := by
  subst e
  refine total_ext c fun j => ?_
  let U : OrientedPlane q k × OrientedPlane q k → Set X := fun w =>
    f ⁻¹' planeCover w.1 ∩ f' ⁻¹' planeCover w.2
  have open_ : ∀ w, IsOpen (U w) := fun w =>
    ((isOpen_planeCover w.1).preimage f.continuous).inter
      ((isOpen_planeCover w.2).preimage f'.continuous)
  have cover : (univ : Set X) ⊆ ⋃ w, U w := fun x _ =>
    mem_iUnion.mpr ⟨(f x,f' x),mem_planeCover _,mem_planeCover _⟩
  have hf' : ∀ w, ∃ v, f' '' U w ⊆ planeCover v := fun w =>
    ⟨w.2,image_subset_iff.mpr fun x hx => hx.2⟩
  have hf : ∀ w, ∃ v, f '' U w ⊆ planeCover v := fun w =>
    ⟨w.1,image_subset_iff.mpr fun x hx => hx.1⟩
  have hq : q = k+(q-k) := by omega
  set φ : (smallSingularSubcomplex (TopCat.of X) U : SSet.{0}) ⟶ frameNerve q (q-k) :=
    smallSingularSubcomplex_map (A := TopCat.of X) (B := TopCat.of (OrientedPlane q k))
      (TopCat.ofHom f') U planeCover hf' ≫ planeFrames hq with hφ
  have a := frames_class hq f' U hf' φ (fun n z i x =>
    planeFrameSimplex_projector hq (n := n.unop) _ i x) (c j)
  have b := frames_class hq f U hf φ (fun n z i x =>
    (planeFrameSimplex_projector hq (n := n.unop) _ i x).trans (P _).symm)
    (c j)
  exact (freeSingularHomologyIso (TopCat.of X) (4*(j+1))).toLinearEquiv.dualMap.injective
    (restrict_injective U open_ cover _ (b.trans a.symm))

theorem total_planeSum (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) {X : Type} [TopologicalSpace X] {q k q' k' : ℕ} (h : k ≤ q) (h' : k' ≤ q')
    (hs : k+k' ≤ q+q') (f : C(X, OrientedPlane q k)) (f' : C(X, OrientedPlane q' k')) :
    total c hs ((planeSum q k q' k').comp (f.prodMk f')) = total c h f * total c h' f' := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    rw [coeff_total_zero,PowerSeries.coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,
      coeff_total_zero,coeff_total_zero,mul_one]
  | succ i =>
    have sum' : q+q' = (k+k')+((q-k)+(q'-k')) := by omega
    have W := planeTangentClass_planeSum (i := i) (q := q) (k := k) (d := q-k) (q' := q')
      (k' := k') (d' := q'-k') (by omega) (by omega) sum' c hc hn
    have left : planeClass c hs ((planeSum q k q' k').comp (f.prodMk f')) i =
        planeClass c h f i + planeClass c h' f' i +
          ∑ a : Fin i, rationalCupProduct (TopCat.of X) (4*(a.val+1)) (4*(i-a.val)) (4*(i+1))
            (by have := a.isLt; omega) (planeClass c h f a.val)
            ((show 4*(i-a.val-1+1) = 4*(i-a.val) by have := a.isLt; omega) ▸
              planeClass c h' f' (i-a.val-1)) := by
      have e : TopCat.ofHom ((planeSum q k q' k').comp (f.prodMk f')) =
          TopCat.ofHom (f.prodMk f') ≫ TopCat.ofHom (planeSum q k q' k') := rfl
      have e1 : TopCat.ofHom f =
          TopCat.ofHom (f.prodMk f') ≫ TopCat.ofHom ContinuousMap.fst := rfl
      have e2 : TopCat.ofHom f' =
          TopCat.ofHom (f.prodMk f') ≫ TopCat.ofHom ContinuousMap.snd := rfl
      rw [← planeTangentClass_eq_planeClass c sum',e,cohomologyMap_comp,W,map_add,map_add,
        ← cohomologyMap_comp,← cohomologyMap_comp,← e1,← e2,map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [rationalCupProduct_pullback,← cohomologyMap_comp,← e1]
      congr 1
      have key : ∀ (m : ℕ) (t : 4*(i-a.val-1+1) = m)
          (b : rationalCohomology (TopCat.of (OrientedPlane q' k')) (4*(i-a.val-1+1))),
          rationalCohomologyMap (TopCat.ofHom (f.prodMk f')) m
              (t ▸ rationalCohomologyMap (TopCat.ofHom ContinuousMap.snd) (4*(i-a.val-1+1)) b) =
            t ▸ rationalCohomologyMap (TopCat.ofHom f') (4*(i-a.val-1+1)) b := by
        rintro m rfl b
        dsimp only
        rw [← cohomologyMap_comp,← e2]
      exact key _ _ _
    have cast_even : ∀ (m m' : ℕ) (t : m = m') (b : rationalCohomology (TopCat.of X) m),
        evenClass (TopCat.of X) (t ▸ b) = evenClass (TopCat.of X) b := by
      rintro m m' rfl b
      rfl
    have add : ∀ (m : ℕ), Even m → ∀ a b : rationalCohomology (TopCat.of X) m,
        evenClass (TopCat.of X) (a+b) =
          evenClass (TopCat.of X) a + evenClass (TopCat.of X) b := by
      rintro m ⟨r,hr⟩ a b
      have t : m = 2*r := by omega
      subst t
      rw [evenClass_of _ (n := r) rfl,evenClass_of _ (n := r) rfl,evenClass_of _ (n := r) rfl]
      exact rationalEvenClass_add _ _ _ _
    have ev : Even (4*(i+1)) := ⟨2*(i+1),by omega⟩
    have zero : evenClass (TopCat.of X) (0 : rationalCohomology (TopCat.of X) (4*(i+1))) = 0 := by
      have := add _ ev 0 0
      rw [add_zero] at this
      exact left_eq_add.mp this
    have sum : ∀ (s : Finset (Fin i))
        (g : Fin i → rationalCohomology (TopCat.of X) (4*(i+1))),
        evenClass (TopCat.of X) (∑ a ∈ s, g a) = ∑ a ∈ s, evenClass (TopCat.of X) (g a) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty,Finset.sum_empty,zero]
      | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,add _ ev,ih]
    rw [coeff_total_succ,left,add _ ev,add _ ev,sum,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ',
      Finset.sum_range_succ]
    rw [Nat.sub_zero,Nat.sub_self,coeff_total_zero,coeff_total_zero,one_mul,mul_one,
      coeff_total_succ,coeff_total_succ,← Fin.sum_univ_eq_sum_range
        (fun a => PowerSeries.coeff (a+1) (total c h f) *
          PowerSeries.coeff (i+1-(a+1)) (total c h' f'))]
    have terms : ∀ a : Fin i,
        evenClass (TopCat.of X) (rationalCupProduct (TopCat.of X) (4*(a.val+1)) (4*(i-a.val))
          (4*(i+1)) (by have := a.isLt; omega) (planeClass c h f a.val)
          ((show 4*(i-a.val-1+1) = 4*(i-a.val) by have := a.isLt; omega) ▸
            planeClass c h' f' (i-a.val-1))) =
        PowerSeries.coeff (a.val+1) (total c h f) *
          PowerSeries.coeff (i+1-(a.val+1)) (total c h' f') := by
      intro a
      have t : i+1-(a.val+1) = (i-a.val-1)+1 := by have := a.isLt; omega
      rw [evenClass_cup (TopCat.of X) _ ⟨2*(a.val+1),by omega⟩ ⟨2*(i-a.val),by omega⟩,
        cast_even,t,coeff_total_succ,coeff_total_succ]
    rw [Finset.sum_congr rfl fun a _ => terms a]
    ring

theorem frame_rank_le {q k : ℕ} (A : Frame q k) : k ≤ q := by
  have h : (A.1ᵀ * A.1).rank = k := by
    rw [A.2,rank_one,Fintype.card_fin]
  calc k = (A.1ᵀ * A.1).rank := h.symm
    _ ≤ A.1.rank := rank_mul_le_right _ _
    _ ≤ q := A.1.rank_le_card_height.trans_eq (Fintype.card_fin q)

end Novikov.Serre
