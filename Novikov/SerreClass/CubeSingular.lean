module

public import Novikov.SerreClass.AcyclicModels
public import Novikov.SerreClass.Cube
public import Novikov.SerreClass.Fibration
public import NovikovDefinitions.HigherSignature
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex Opposite
open scoped Simplicial

namespace Novikov.Serre

variable {R : Type} [CommRing R]

universe u

open AcyclicModels

theorem cubeComplex_d_hom (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (cubeComplex R X).d (n + 1) n = ModuleCat.ofHom (boundary R X n) :=
  cubeComplexD_succ n

def cubeFunctor (R : Type) [CommRing R] : Complexes.{u} R where
  obj X := cubeComplex R X
  map {X Y} f :=
    { f := fun n => ModuleCat.ofHom (pushChains f.hom n)
      comm' := fun i n (hij : n + 1 = i) => by
        subst hij
        rw [cubeComplex_d_hom, cubeComplex_d_hom]
        exact ModuleCat.hom_ext (boundary_pushChains f.hom n) }
  map_id X := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (pushChains_id n)
  map_comp f g := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (pushChains_comp g.hom f.hom n)

theorem cubeFunctor_d (X : TopCat.{u}) (n : ℕ) (x : ((cubeFunctor R).obj X).X (n + 1)) :
    ((cubeFunctor R).obj X).d (n + 1) n x = boundary R X n x :=
  ConcreteCategory.congr_hom (cubeComplex_d_hom X n) x

abbrev cubeModel (n : ℕ) : TopCat.{u} := TopCat.of (ULift.{u} (Fin n → unitInterval))

def modelCube (n : ℕ) : Cube (cubeModel.{u} n) n := ⟨ULift.up, continuous_uliftUp⟩

def cubeHom {X : TopCat.{u}} {n : ℕ} (w : Cube X n) : cubeModel.{u} n ⟶ X :=
  TopCat.ofHom (w.comp ⟨ULift.down, continuous_uliftDown⟩)

def splitCube {X : TopCat.{u}} (n : ℕ) : Cube X n → ((cubeModel.{u} n ⟶ X) →₀ R) :=
  match n with
  | 0 => fun w => Finsupp.single (cubeHom w) 1
  | m + 1 => fun w => Finsupp.single (cubeHom w) 1 -
      Finsupp.single (cubeHom (degen (face (Fin.last m) false w))) 1

theorem splitCube_degenerate {X : TopCat.{u}} {n : ℕ} (w : Cube X n) (h : Degenerate w) :
    (splitCube n w : (cubeModel.{u} n ⟶ X) →₀ R) = 0 := by
  cases n with
  | zero => exact h.elim
  | succ n =>
    obtain ⟨v, rfl⟩ := h
    simp only [splitCube, face_last_degen, sub_self]

def cubeBasis (n : ℕ) : ModelBasis (cubeFunctor.{u} R) n where
  model := cubeModel n
  element := cube (modelCube n)
  coeff X := NChains.lift (splitCube n) splitCube_degenerate
  natural {X Y} f x := by
    have h : (NChains.lift (splitCube (X := Y) n) splitCube_degenerate).comp (pushChains f.hom n) =
        (Finsupp.lmapDomain R R fun a : cubeModel n ⟶ X => a ≫ f).comp
          (NChains.lift (splitCube (X := X) n) splitCube_degenerate) := by
      refine NChains.hom_ext fun w => ?_
      simp only [LinearMap.comp_apply, pushChains_cube, NChains.lift_cube,
        Finsupp.lmapDomain_apply]
      cases n with
      | zero =>
        simp only [splitCube, Finsupp.mapDomain_single]
        rfl
      | succ n =>
        simp only [splitCube, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
        rfl
    exact LinearMap.congr_fun h x
  expand X x := by
    have h : (Finsupp.linearCombination R fun a : cubeModel n ⟶ X =>
          pushChains a.hom n (cube (modelCube n))).comp
        (NChains.lift (splitCube (X := X) n) splitCube_degenerate) = LinearMap.id := by
      refine NChains.hom_ext fun w => ?_
      rw [LinearMap.comp_apply, NChains.lift_cube, LinearMap.id_apply]
      cases n with
      | zero =>
        rw [splitCube, Finsupp.linearCombination_single, one_smul, pushChains_cube]
        rfl
      | succ n =>
        rw [splitCube, map_sub, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul, pushChains_cube, pushChains_cube]
        have e1 : (cubeHom w).hom.comp (modelCube (n + 1)) = w := rfl
        have e2 : (cubeHom (degen (face (Fin.last n) false w))).hom.comp (modelCube (n + 1)) =
          degen (face (Fin.last n) false w) := rfl
        rw [e1, e2, cube_degen, sub_zero]
    exact LinearMap.congr_fun h x

section Cone

variable {M : Type u} [TopologicalSpace M] (H : C(unitInterval × M, M))

def coneCube {n : ℕ} (w : Cube M n) : Cube M (n + 1) :=
  ⟨fun t => H (t 0, w (Fin.tail t)),
    H.continuous.comp ((continuous_apply 0).prodMk
      (w.continuous.comp (continuous_pi fun i => continuous_apply i.succ)))⟩

theorem face_succ_coneCube {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (w : Cube M (n + 1)) :
    face i.succ ε (coneCube H w) = coneCube H (face i ε w) := by
  refine ContinuousMap.ext fun t => ?_
  change H (faceInclusion i.succ ε t 0, w (Fin.tail (faceInclusion i.succ ε t))) =
    H (t 0, w (faceInclusion i ε (Fin.tail t)))
  have h : faceInclusion i.succ ε t = Fin.cons (t 0) (faceInclusion i ε (Fin.tail t)) := by
    conv_lhs => rw [← Fin.cons_self_tail t]
    rw [faceInclusion_apply, faceInclusion_apply, Fin.insertNth_succ_cons]
  rw [h, Fin.cons_zero, Fin.tail_cons]

theorem face_zero_coneCube {n : ℕ} (ε : Bool) (w : Cube M n) (t : Fin n → unitInterval) :
    face 0 ε (coneCube H w) t = H (endPoint ε, w t) := by
  change H (faceInclusion 0 ε t 0, w (Fin.tail (faceInclusion 0 ε t))) = _
  rw [faceInclusion_apply, Fin.insertNth_zero', Fin.cons_zero, Fin.tail_cons]

theorem coneCube_degen {n : ℕ} (v : Cube M n) : coneCube H (degen v) = degen (coneCube H v) :=
  rfl

def cone (n : ℕ) : NChains R M n →ₗ[R] NChains R M (n + 1) :=
  NChains.lift (fun w => cube (coneCube H w)) fun w hw => by
    cases n with
    | zero => exact hw.elim
    | succ n =>
      obtain ⟨v, rfl⟩ := hw
      rw [coneCube_degen, cube_degen]

theorem boundary_cone (p : M) (h0 : ∀ x, H (0, x) = p) (h1 : ∀ x, H (1, x) = x) (n : ℕ)
    (c : NChains R M (n + 1)) :
    boundary R M (n + 1) (cone H (n + 1) c) = -c - cone H n (boundary R M n c) := by
  have h : (boundary R M (n + 1)).comp (cone H (n + 1)) =
      -LinearMap.id - (cone H n).comp (boundary R M n) := by
    refine NChains.hom_ext fun w => ?_
    have z : (cube (face 0 false (coneCube H w)) : NChains R M (n + 1)) = 0 := by
      refine cube_degenerate ⟨ContinuousMap.const _ p, ContinuousMap.ext fun t => ?_⟩
      rw [face_zero_coneCube]
      exact h0 _
    have o : face 0 true (coneCube H w) = w := by
      refine ContinuousMap.ext fun t => ?_
      rw [face_zero_coneCube]
      exact h1 _
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_apply,
      cone, NChains.lift_cube, boundary_cube]
    rw [cubeBoundary_eq_sum, cubeBoundary_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
      one_smul, z, o, zero_sub, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [face_succ_coneCube, face_succ_coneCube, map_smul, map_sub, NChains.lift_cube,
      NChains.lift_cube, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  exact LinearMap.congr_fun h c

end Cone

theorem exists_contraction (M : Type u) [TopologicalSpace M] [ContractibleSpace M] :
    ∃ (p : M) (H : C(unitInterval × M, M)), (∀ x, H (0, x) = p) ∧ ∀ x, H (1, x) = x := by
  obtain ⟨p, ⟨F⟩⟩ := id_nullhomotopic M
  exact ⟨p, F.symm.toContinuousMap, fun x => F.symm.apply_zero x, fun x => F.symm.apply_one x⟩

theorem cubeFunctor_acyclic (M : TopCat.{u}) [ContractibleSpace M] : Acyclic (cubeFunctor R) M := by
  obtain ⟨p, H, h0, h1⟩ := exists_contraction M
  intro n z hz
  change NChains R M (n + 1) at z
  replace hz : boundary R M n z = 0 := (cubeFunctor_d M n z).symm.trans hz
  refine ⟨-cone H (n + 1) z, (cubeFunctor_d M (n + 1) _).trans ?_⟩
  change boundary R M (n + 1) (-cone H (n + 1) z) = z
  rw [map_neg, boundary_cone H p h0 h1, hz, map_zero, sub_zero, neg_neg]

abbrev coefficientModule (R : Type) [CommRing R] : ModuleCat.{u} R := ModuleCat.of R (ULift.{u} R)

abbrev singularFunctor (R : Type) [CommRing R] : Complexes.{u} R :=
  TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (coefficientModule.{u} R)

abbrev simplexModel (n : ℕ) : TopCat.{u} :=
  TopCat.of (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n + 1))))

def simplexOf {X : TopCat.{u}} {n : ℕ} (w : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    (TopCat.toSSet.obj X) _⦋n⦌ :=
  (X.toSSetObjEquiv (op ⦋n⦌)).symm w

def simplexMap {X : TopCat.{u}} {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) :=
  X.toSSetObjEquiv (op ⦋n⦌) s

def simplexHom {X : TopCat.{u}} {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌) : simplexModel.{u} n ⟶ X :=
  TopCat.ofHom ((simplexMap s).comp ⟨ULift.down, continuous_uliftDown⟩)

def modelSimplex (n : ℕ) : (TopCat.toSSet.obj (simplexModel.{u} n)) _⦋n⦌ :=
  simplexOf ⟨ULift.up, continuous_uliftUp⟩

def chain {X : TopCat.{u}} {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n⦌) : ((singularFunctor R).obj X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex s (R := (coefficientModule.{u} R)) (ULift.up 1)

theorem singularFunctor_map_ι {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : (TopCat.toSSet.obj X) _⦋n⦌) (r : ULift.{u} R) :
    ((singularFunctor R).map f).f n ((TopCat.toSSet.obj X).ιChainComplex s
        (R := (coefficientModule.{u} R)) r) =
      (TopCat.toSSet.obj Y).ιChainComplex ((TopCat.toSSet.map f).app _ s)
        (R := (coefficientModule.{u} R)) r :=
  ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map f)
    (R := (coefficientModule.{u} R)) (x := s)) r

theorem singular_ext {X : TopCat.{u}} {n : ℕ} {V : ModuleCat.{u} R}
    {f g : ((singularFunctor R).obj X).X n ⟶ V}
    (h : ∀ (s : (TopCat.toSSet.obj X) _⦋n⦌) (r : ULift.{u} R),
      f ((TopCat.toSSet.obj X).ιChainComplex s (R := (coefficientModule.{u} R)) r) =
        g ((TopCat.toSSet.obj X).ιChainComplex s (R := (coefficientModule.{u} R)) r)) : f = g :=
  SSet.chainComplex_hom_ext fun s => ModuleCat.hom_ext (LinearMap.ext (h s))

def splitSimplex (X : TopCat.{u}) (n : ℕ) : ((singularFunctor R).obj X).X n ⟶
    ModuleCat.of R ((simplexModel.{u} n ⟶ X) →₀ R) :=
  Limits.Sigma.desc fun s : (TopCat.toSSet.obj X) _⦋n⦌ =>
    ModuleCat.ofHom ((Finsupp.lsingle (simplexHom s)).comp ULift.moduleEquiv.toLinearMap)

theorem splitSimplex_ι (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (r : ULift.{u} R) :
    splitSimplex X n ((TopCat.toSSet.obj X).ιChainComplex s (R := (coefficientModule.{u} R)) r) =
      Finsupp.single (simplexHom s) r.down :=
  ConcreteCategory.congr_hom (Limits.Sigma.ι_comp_desc (fun s : (TopCat.toSSet.obj X) _⦋n⦌ =>
    ModuleCat.ofHom ((Finsupp.lsingle (simplexHom s)).comp ULift.moduleEquiv.toLinearMap)) s) r

def simplexBasis (n : ℕ) : ModelBasis (singularFunctor.{u} R) n where
  model := simplexModel n
  element := chain (modelSimplex n)
  coeff X := (splitSimplex X n).hom
  natural {X Y} f x := by
    have h : ((singularFunctor R).map f).f n ≫ splitSimplex Y n = splitSimplex X n ≫
        ModuleCat.ofHom (Finsupp.lmapDomain R R fun a : simplexModel n ⟶ X => a ≫ f) := by
      refine singular_ext fun s r => ?_
      change splitSimplex Y n (((singularFunctor R).map f).f n _) =
        Finsupp.mapDomain _ (splitSimplex X n _)
      rw [singularFunctor_map_ι, splitSimplex_ι, splitSimplex_ι, Finsupp.mapDomain_single]
      rfl
    exact ConcreteCategory.congr_hom h x
  expand X x := by
    have h : splitSimplex X n ≫ ModuleCat.ofHom (Finsupp.linearCombination R
          fun a : simplexModel n ⟶ X => ((singularFunctor R).map a).f n (chain (modelSimplex n))) =
        𝟙 _ := by
      refine singular_ext fun s r => ?_
      change Finsupp.linearCombination R _ (splitSimplex X n _) = _
      rw [splitSimplex_ι, Finsupp.linearCombination_single, chain, singularFunctor_map_ι]
      have e : (TopCat.toSSet.map (simplexHom s)).app _ (modelSimplex n) = s :=
        (X.toSSetObjEquiv (op ⦋n⦌)).injective rfl
      rw [e, ← map_smul]
      refine congrArg _ (ULift.down_injective ?_)
      exact mul_one r.down
    exact ConcreteCategory.congr_hom h x

theorem singularFunctor_acyclic (M : TopCat.{u}) [ContractibleSpace M] :
    Acyclic (singularFunctor R) M := by
  intro n z hz
  obtain ⟨p, H, h0, h1⟩ := exists_contraction M
  let c : M ⟶ TopCat.of PUnit.{u + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let i : TopCat.of PUnit.{u + 1} ⟶ M := TopCat.ofHom (ContinuousMap.const _ p)
  have G : TopCat.Homotopy (c ≫ i) (𝟙 M) :=
    { toContinuousMap := H
      map_zero_left := h0
      map_one_left := h1 }
  have hz0 : Limits.IsZero (((singularFunctor R).obj (TopCat.of PUnit.{u + 1})).homology (n + 1)) :=
    (AlgebraicTopology.singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace
      (ModuleCat.{u} R) (n + 1) (coefficientModule.{u} R) (TopCat.of PUnit.{u + 1})
      (Nat.succ_ne_zero n)).isZero_homology
  have hid : 𝟙 (((singularFunctor R).obj M).homology (n + 1)) = 0 := by
    have e := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor G
      (coefficientModule.{u} R) (n + 1)
    change homologyMap ((singularFunctor R).map (c ≫ i)) (n + 1) =
      homologyMap ((singularFunctor R).map (𝟙 M)) (n + 1) at e
    rw [(singularFunctor R).map_comp, homologyMap_comp, (singularFunctor R).map_id, homologyMap_id] at e
    rw [← e, hz0.eq_of_tgt (homologyMap ((singularFunctor R).map c) (n + 1)) 0, Limits.zero_comp]
  have hex : ((singularFunctor R).obj M).ExactAt (n + 1) :=
    (exactAt_iff_isZero_homology _ _).mpr ((Limits.IsZero.iff_id_eq_zero _).mpr hid)
  rw [exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  exact hex z hz

instance (n : ℕ) : ContractibleSpace (cubeModel.{u} n) := by
  have : ContractibleSpace (Fin n → unitInterval) := by
    refine (contractible_iff_id_nullhomotopic _).mpr ⟨fun _ => 0, ⟨?_⟩⟩
    exact
      { toFun := fun z i => segment (z.2 i) 0 z.1
        continuous_toFun := continuous_pi fun i => by
          have h : Continuous fun a : unitInterval × (Fin n → unitInterval) =>
              (a.2 i, (0 : unitInterval), a.1) :=
            ((continuous_apply i).comp continuous_snd).prodMk
              (continuous_const.prodMk continuous_fst)
          exact (continuous_segment.comp h :)
        map_zero_left := fun t => funext fun i => segment_zero (t i) 0
        map_one_left := fun t => funext fun i => segment_one (t i) 0 }
  exact Homeomorph.ulift.contractibleSpace

instance (n : ℕ) : ContractibleSpace (Convexity.StdSimplex ℝ (Fin (n + 1))) := by
  let e : Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ Set.range
      (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) => (t.weights : Fin (n + 1) → ℝ)) :=
    (Homeomorph.Set.univ _).symm.trans
      (((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).homeomorphImage
        Set.univ).trans (Homeomorph.setCongr Set.image_univ))
  have hc : Convex ℝ (Set.range
      (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) => (t.weights : Fin (n + 1) → ℝ))) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx hy ⊢
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · change (∑ i : Fin (n + 1), (a * x i + b * y i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2, mul_one,
        mul_one, hab]
  have : ContractibleSpace (Set.range
      (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) => (t.weights : Fin (n + 1) → ℝ))) :=
    hc.contractibleSpace ⟨_, Set.mem_range_self (Convexity.StdSimplex.single 0)⟩
  exact e.contractibleSpace

instance (n : ℕ) : ContractibleSpace (simplexModel.{u} n) :=
  Homeomorph.ulift.contractibleSpace

def pointCube {X : TopCat.{u}} (x : X) : Cube X 0 := ContinuousMap.const _ x

def pointSimplex {X : TopCat.{u}} (x : X) : (TopCat.toSSet.obj X) _⦋0⦌ :=
  simplexOf (ContinuousMap.const _ x)

def simplexToCubeZero : NaturalFamily (singularFunctor.{u} R) (cubeFunctor.{u} R) 0 0 :=
  (simplexBasis 0).extend (cube (pointCube (X := simplexModel 0)
    ⟨Convexity.StdSimplex.single 0⟩))

def cubeToSimplexZero : NaturalFamily (cubeFunctor.{u} R) (singularFunctor.{u} R) 0 0 :=
  (cubeBasis 0).extend (chain (pointSimplex (X := cubeModel 0) ⟨fun i => i.elim0⟩))

theorem simplex_zero_eq {X : TopCat.{u}} (s : (TopCat.toSSet.obj X) _⦋0⦌) :
    s = pointSimplex (simplexMap s (Convexity.StdSimplex.single 0)) := by
  refine (X.toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun w => ?_)
  change simplexMap s w = simplexMap s (Convexity.StdSimplex.single 0)
  exact congrArg _ (Subsingleton.elim _ _)

theorem simplexToCubeZero_chain (X : TopCat.{u}) (s : (TopCat.toSSet.obj X) _⦋0⦌) :
    (simplexToCubeZero (R := R)).1 X (chain s) =
      cube (pointCube (simplexMap s (Convexity.StdSimplex.single 0))) := by
  change Finsupp.linearCombination R _ (splitSimplex X 0 (chain s)) = _
  rw [chain, splitSimplex_ι]
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  refine (one_smul R _).trans ?_
  exact pushChains_cube (simplexHom s).hom _

theorem cubeToSimplexZero_cube (X : TopCat.{u}) (w : Cube X 0) :
    (cubeToSimplexZero (R := R)).1 X (cube w) = chain (pointSimplex (w fun i => i.elim0)) := by
  change Finsupp.linearCombination R _ (NChains.lift (splitCube 0) splitCube_degenerate (cube w)) = _
  rw [NChains.lift_cube, splitCube]
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  refine (one_smul R _).trans ?_
  refine (singularFunctor_map_ι (cubeHom w) _ _).trans ?_
  refine congrArg chain ((X.toSSetObjEquiv (op ⦋0⦌)).injective (ContinuousMap.ext fun t => rfl))

def pathCube {X : TopCat.{u}} {a b : X} (γ : Path a b) : Cube X 1 :=
  γ.toContinuousMap.comp ⟨fun t => t 0, continuous_apply 0⟩

theorem boundary_pathCube {X : TopCat.{u}} {a b : X} (γ : Path a b) :
    boundary R X 0 (cube (pathCube γ)) = cube (pointCube a) - cube (pointCube b) := by
  have h0 : face 0 false (pathCube γ) = pointCube a := by
    refine ContinuousMap.ext fun t => ?_
    change γ (faceInclusion 0 false t 0) = a
    rw [faceInclusion_apply, Fin.insertNth_zero', Fin.cons_zero]
    exact γ.source
  have h1 : face 0 true (pathCube γ) = pointCube b := by
    refine ContinuousMap.ext fun t => ?_
    change γ (faceInclusion 0 true t 0) = b
    rw [faceInclusion_apply, Fin.insertNth_zero', Fin.cons_zero]
    exact γ.target
  rw [boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    h0, h1]

theorem singular_d_chain_one {X : TopCat.{u}} (s : (TopCat.toSSet.obj X) _⦋1⦌) :
    ((singularFunctor R).obj X).d 1 0 (chain s) =
      chain ((TopCat.toSSet.obj X).δ 0 s) - chain ((TopCat.toSSet.obj X).δ 1 s) := by
  have h := ConcreteCategory.congr_hom ((TopCat.toSSet.obj X).ιChainComplex_d
    (R := (coefficientModule.{u} R)) s) (ULift.up (1 : R))
  refine h.trans ?_
  simp [Fin.sum_univ_two, chain, sub_eq_add_neg]

def pathSimplex {X : TopCat.{u}} {a b : X} (γ : Path a b) : (TopCat.toSSet.obj X) _⦋1⦌ :=
  simplexOf (γ.toContinuousMap.comp
    ⟨Convexity.StdSimplex.homeomorphI, Convexity.StdSimplex.homeomorphI.continuous⟩)

theorem exists_cube_simplex_maps :
    (∃ τ : singularFunctor.{u} R ⟶ (cubeFunctor.{u} R), ∀ X, ((τ.app X).f 0).hom =
      simplexToCubeZero.1 X) := by
  refine exists_chainMap simplexBasis (fun n => cubeFunctor_acyclic (simplexModel n))
    simplexToCubeZero ?_
  let s := modelSimplex.{u} 1
  let a : simplexModel.{u} 1 :=
    simplexMap ((TopCat.toSSet.obj (simplexModel 1)).δ 0 s) (Convexity.StdSimplex.single 0)
  let b : simplexModel.{u} 1 :=
    simplexMap ((TopCat.toSSet.obj (simplexModel 1)).δ 1 s) (Convexity.StdSimplex.single 0)
  refine ⟨cube (pathCube (PathConnectedSpace.somePath a b)), ?_⟩
  change ((cubeFunctor R).obj (simplexModel 1)).d 1 0 (cube _) = simplexToCubeZero.1 (simplexModel 1)
    (((singularFunctor R).obj (simplexModel 1)).d 1 0 (chain s))
  rw [singular_d_chain_one, map_sub, simplexToCubeZero_chain, simplexToCubeZero_chain]
  exact (cubeFunctor_d _ _ _).trans (boundary_pathCube _)

theorem exists_simplex_cube_maps :
    (∃ τ : cubeFunctor.{u} R ⟶ (singularFunctor.{u} R), ∀ X, ((τ.app X).f 0).hom =
      cubeToSimplexZero.1 X) := by
  refine exists_chainMap cubeBasis (fun n => singularFunctor_acyclic (cubeModel n))
    cubeToSimplexZero ?_
  let e := modelCube.{u} 1
  let a : cubeModel.{u} 1 := face 0 false e fun i => i.elim0
  let b : cubeModel.{u} 1 := face 0 true e fun i => i.elim0
  refine ⟨chain (pathSimplex (X := cubeModel.{u} 1) (PathConnectedSpace.somePath b a)), ?_⟩
  change ((singularFunctor R).obj (cubeModel 1)).d 1 0 (chain _) = cubeToSimplexZero.1 (cubeModel 1)
    (((cubeFunctor R).obj (cubeModel 1)).d 1 0 (cube e))
  have ed : ((cubeFunctor R).obj (cubeModel.{u} 1)).d 1 0 (cube e) = boundary R (cubeModel 1) 0 (cube e) :=
    cubeFunctor_d _ _ _
  rw [singular_d_chain_one, ed, boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_one,
    Fin.val_zero, pow_zero, one_smul]
  have h0 : (TopCat.toSSet.obj (cubeModel.{u} 1)).δ 0
      (pathSimplex (X := cubeModel.{u} 1) (PathConnectedSpace.somePath b a)) = pointSimplex a := by
    rw [simplex_zero_eq ((TopCat.toSSet.obj (cubeModel.{u} 1)).δ 0 _)]
    refine congrArg pointSimplex ?_
    change PathConnectedSpace.somePath b a (Convexity.StdSimplex.homeomorphI
      (Convexity.StdSimplex.map (SimplexCategory.δ (0 : Fin 2))
        (Convexity.StdSimplex.single 0))) = a
    rw [Convexity.StdSimplex.map_single, show (SimplexCategory.δ (0 : Fin 2)) (0 : Fin 1) =
      (1 : Fin 2) from rfl, Convexity.StdSimplex.homeomorphI_single_one]
    exact (PathConnectedSpace.somePath b a).target
  have h1 : (TopCat.toSSet.obj (cubeModel.{u} 1)).δ 1
      (pathSimplex (X := cubeModel.{u} 1) (PathConnectedSpace.somePath b a)) = pointSimplex b := by
    rw [simplex_zero_eq ((TopCat.toSSet.obj (cubeModel.{u} 1)).δ 1 _)]
    refine congrArg pointSimplex ?_
    change PathConnectedSpace.somePath b a (Convexity.StdSimplex.homeomorphI
      (Convexity.StdSimplex.map (SimplexCategory.δ (1 : Fin 2))
        (Convexity.StdSimplex.single 0))) = b
    rw [Convexity.StdSimplex.map_single, show (SimplexCategory.δ (1 : Fin 2)) (0 : Fin 1) =
      (0 : Fin 2) from rfl, Convexity.StdSimplex.homeomorphI_single_zero]
    exact (PathConnectedSpace.somePath b a).source
  rw [h0, h1]
  refine Eq.trans ?_ (map_sub (cubeToSimplexZero.1 (cubeModel 1))
    (cube (face 0 false e) : NChains R (cubeModel.{u} 1) 0) (cube (face 0 true e))).symm
  exact (congrArg₂ (· - ·) (cubeToSimplexZero_cube _ _) (cubeToSimplexZero_cube _ _)).symm

def cubeToSimplex : cubeFunctor.{u} R ⟶ (singularFunctor.{u} R) := exists_simplex_cube_maps.choose

def simplexToCube : singularFunctor.{u} R ⟶ (cubeFunctor.{u} R) := exists_cube_simplex_maps.choose

theorem cubeToSimplex_zero (X : TopCat.{u}) (x : NChains R X 0) :
    (cubeToSimplex.app X).f 0 x = cubeToSimplexZero.1 X x :=
  LinearMap.congr_fun (exists_simplex_cube_maps.choose_spec X) x

theorem simplexToCube_zero (X : TopCat.{u}) (x : ((singularFunctor R).obj X).X 0) :
    (simplexToCube.app X).f 0 x = simplexToCubeZero.1 X x :=
  LinearMap.congr_fun (exists_cube_simplex_maps.choose_spec X) x

theorem cube_roundtrip_zero (X : TopCat.{u}) (w : Cube X 0) :
    ((simplexToCube (R := R)).app X).f 0 (((cubeToSimplex (R := R)).app X).f 0 (cube w)) = cube w := by
  rw [cubeToSimplex_zero]
  rw [cubeToSimplexZero_cube, simplexToCube_zero]
  refine (simplexToCubeZero_chain X _).trans (congrArg cube (ContinuousMap.ext fun t => ?_))
  exact congrArg w (funext fun i => i.elim0)

theorem simplex_roundtrip_zero (X : TopCat.{u}) (s : (TopCat.toSSet.obj X) _⦋0⦌) :
    ((cubeToSimplex (R := R)).app X).f 0 (((simplexToCube (R := R)).app X).f 0 (chain (R := R) s)) =
      chain s := by
  rw [simplexToCube_zero]
  rw [simplexToCubeZero_chain]
  refine (cubeToSimplex_zero X _).trans ((cubeToSimplexZero_cube X _).trans ?_)
  exact congrArg chain (simplex_zero_eq s).symm

instance (X : TopCat.{u}) (n : ℕ) : IsIso (homologyMap ((cubeToSimplex (R := R)).app X) n) := by
  have h1 : Nonempty (Homotopy (((cubeToSimplex (R := R)) ≫ simplexToCube).app X)
      ((𝟙 (cubeFunctor.{u} R) : cubeFunctor.{u} R ⟶ cubeFunctor.{u} R).app X)) := by
    refine exists_homotopy cubeBasis (fun n => cubeFunctor_acyclic (cubeModel n)) _ _ ⟨0, ?_⟩ X
    rw [map_zero]
    exact (sub_eq_zero.mpr (cube_roundtrip_zero (R := R) _ (modelCube 0))).symm
  have h2 : Nonempty (Homotopy (((simplexToCube (R := R)) ≫ cubeToSimplex).app X)
      ((𝟙 (singularFunctor.{u} R) : singularFunctor.{u} R ⟶ singularFunctor.{u} R).app X)) := by
    refine exists_homotopy simplexBasis (fun n => singularFunctor_acyclic (simplexModel n)) _ _
      ⟨0, ?_⟩ X
    rw [map_zero]
    exact (sub_eq_zero.mpr (simplex_roundtrip_zero (R := R) _ (modelSimplex 0))).symm
  obtain ⟨h1⟩ := h1
  obtain ⟨h2⟩ := h2
  refine ⟨homologyMap ((simplexToCube (R := R)).app X) n, ?_, ?_⟩
  · rw [← homologyMap_comp]
    exact (h1.homologyMap_eq n).trans (homologyMap_id _ n)
  · rw [← homologyMap_comp]
    exact (h2.homologyMap_eq n).trans (homologyMap_id _ n)

def cubeHomologyIso (R : Type) [CommRing R] (X : TopCat.{u}) (n : ℕ) :
    ((cubeFunctor R).obj X).homology n ≅ ((singularFunctor R).obj X).homology n :=
  asIso (homologyMap ((cubeToSimplex (R := R)).app X) n)

theorem cubeHomologyIso_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    homologyMap ((cubeFunctor R).map f) n ≫ (cubeHomologyIso R Y n).hom =
      (cubeHomologyIso R X n).hom ≫ homologyMap ((singularFunctor R).map f) n := by
  change homologyMap ((cubeFunctor R).map f) n ≫ homologyMap ((cubeToSimplex (R := R)).app Y) n =
    homologyMap ((cubeToSimplex (R := R)).app X) n ≫ homologyMap ((singularFunctor R).map f) n
  rw [← homologyMap_comp, ← homologyMap_comp, (cubeToSimplex (R := R)).naturality]

end Novikov.Serre
