module

public import Novikov.SerreClass.DuffySimplex
public import Novikov.SerreClass.CHurewicz
public import Novikov.SerreClass.CubeSingular

@[expose] public section

noncomputable section

open CategoryTheory Opposite Function Set HomologicalComplex
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped Classical Simplicial unitInterval Topology

namespace Novikov.Serre

variable {X : Type} [TopologicalSpace X] {x : X}

def coords (n : ℕ) : C(Duffy.Std n, Simplex n) :=
  ⟨Duffy.coordinates n,(Duffy.coordinates n).continuous⟩

def coordsInv (n : ℕ) : C(Simplex n, Duffy.Std n) :=
  ⟨(Duffy.coordinates n).symm,(Duffy.coordinates n).symm.continuous⟩

theorem coords_coordsInv (n : ℕ) (p : Simplex n) : coords n (coordsInv n p) = p :=
  (Duffy.coordinates n).apply_symm_apply p

theorem coordsInv_coords (n : ℕ) (s : Duffy.Std n) : coordsInv n (coords n s) = s :=
  (Duffy.coordinates n).symm_apply_apply s

theorem coords_face (n : ℕ) (i : Fin (n+2)) (s : Duffy.Std n) :
    coords (n+1) (Duffy.face i s) = facet i (coords n s) := by
  refine DFunLike.ext _ _ fun j => ?_
  obtain rfl | ⟨k,rfl⟩ := Fin.eq_self_or_eq_succAbove i j
  · exact (Duffy.face_zero _ s).trans (SimplexCone.facet_apply_self _ _).symm
  · exact (Duffy.face_succAbove i s k).trans (SimplexCone.facet_apply_succAbove i (coords n s) k).symm

def toBased {n : ℕ} (f : Duffy.SphereMap n X x) : BasedSimplex x n :=
  ⟨f.1.comp (coordsInv n),fun p hp => f.2 _ (by
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,(DFunLike.congr_fun (coords_coordsInv n p) i).trans hi⟩)⟩

def ofBased {n : ℕ} (f : BasedSimplex x n) : Duffy.SphereMap n X x :=
  ⟨f.simplex.comp (coords n),fun _ hs => f.boundary_eq _ hs⟩

theorem ofBased_toBased {n : ℕ} (f : Duffy.SphereMap n X x) : ofBased (toBased f) = f :=
  Duffy.SphereMap.ext fun s => congrArg f.1 (coordsInv_coords n s)

theorem homotopic_of_class {n : ℕ} {f g : BasedSimplex x n}
    (h : Duffy.homotopyClass (ofBased f) = Duffy.homotopyClass (ofBased g)) :
    f.simplex.HomotopicRel g.simplex (SimplexBoundary.boundary n) := by
  obtain ⟨H⟩ := (Duffy.class_eq_iff _ _).mp h
  refine ⟨{
    toContinuousMap := H.toContinuousMap.comp
      ((ContinuousMap.id I).prodMap (coordsInv n))
    map_zero_left := fun p => (H.apply_zero _).trans (congrArg f.simplex (coords_coordsInv n p))
    map_one_left := fun p => (H.apply_one _).trans (congrArg g.simplex (coords_coordsInv n p))
    prop' := fun t p hp => ?_ }⟩
  refine (H.eq_fst t ?_).trans (congrArg f.simplex (coords_coordsInv n p))
  obtain ⟨i,hi⟩ := hp
  exact ⟨i,(DFunLike.congr_fun (coords_coordsInv n p) i).trans hi⟩

theorem class_of_homotopic {n : ℕ} {f g : BasedSimplex x n}
    (h : f.simplex.HomotopicRel g.simplex (SimplexBoundary.boundary n)) :
    Duffy.homotopyClass (ofBased f) = Duffy.homotopyClass (ofBased g) := by
  obtain ⟨H⟩ := h
  refine (Duffy.class_eq_iff _ _).mpr ⟨{
    toContinuousMap := H.toContinuousMap.comp ((ContinuousMap.id I).prodMap (coords n))
    map_zero_left := fun s => H.apply_zero _
    map_one_left := fun s => H.apply_one _
    prop' := fun t s hs => H.eq_fst t hs }⟩

def classValue {n : ℕ} : BasedSimplex.HomotopyClasses x n → π_ n X x :=
  Quotient.lift (fun f => Duffy.homotopyClass (ofBased f)) fun _ _ h => class_of_homotopic h

theorem classValue_surjective (n : ℕ) : Surjective (classValue (X := X) (x := x) (n := n)) := by
  intro a
  obtain ⟨q,rfl⟩ := Quotient.exists_rep a
  refine ⟨(toBased (Duffy.ofLoop q)).homotopyClass,?_⟩
  change Duffy.homotopyClass (ofBased (toBased (Duffy.ofLoop q))) = _
  rw [ofBased_toBased]
  exact congrArg (Quotient.mk _) (Duffy.loop_ofLoop q)

theorem vanishes_of_subsingleton (n : ℕ) [Subsingleton (π_ n X x)] : Hurewicz.Vanishes x n :=
  fun _ => homotopic_of_class (Subsingleton.elim _ _)

theorem classValue_add (n : ℕ) (p q : BasedSimplex.HomotopyClasses x (n+2)) :
    classValue (p+q) = classValue p * classValue q := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep p
  obtain ⟨b,rfl⟩ := Quotient.exists_rep q
  let low : Fin (n+4) := ⟨n+1,by omega⟩
  let mid : Fin (n+4) := ⟨n+2,by omega⟩
  let high : Fin (n+4) := ⟨n+3,by omega⟩
  have lm : low ≠ mid := fun h => by
    have := congrArg Fin.val h
    simp only [low,mid] at this
    omega
  have hm : high ≠ mid := fun h => by
    have := congrArg Fin.val h
    simp only [high,mid] at this
    omega
  have hl : high ≠ low := fun h => by
    have := congrArg Fin.val h
    simp only [high,low] at this
    omega
  let F : Fin (n+4) → BasedSimplex x (n+2) := fun j =>
    if j = low then a else if j = high then b else BasedSimplex.const x (n+2)
  have compat : ∀ j w, j ≠ mid → w ≠ mid → ∀ u v : Simplex (n+2),
      facet j u = facet w v → (F j).simplex u = (F w).simplex v := by
    intro j w _ _ u v e
    by_cases h : j = w
    · subst h
      rw [(SimplexBoundary.isClosedEmbedding_facet j).injective e]
    · rw [(F j).boundary_eq u (SimplexBoundary.mem_boundary_of_overlap h e),
        (F w).boundary_eq v (SimplexBoundary.mem_boundary_of_overlap (Ne.symm h) e.symm)]
  obtain ⟨W,hW⟩ := SimplexBoundary.exists_horn_filler mid (fun j => (F j).simplex) compat
  have two : ∀ (p : Simplex (n+3)) (j k : Fin (n+4)), j ≠ k → p j = 0 → p k = 0 → j ≠ mid →
      W p = x := by
    intro p j k jk hj hk jm
    obtain ⟨u,hu⟩ := (SimplexBoundary.mem_range_facet p j).2 hj
    obtain ⟨l,hl'⟩ := Fin.exists_succAbove_eq (Ne.symm jk)
    have ub : u ∈ SimplexBoundary.boundary (n+2) := by
      refine ⟨l,?_⟩
      rw [← SimplexCone.facet_apply_succAbove j u l,hl',hu]
      exact hk
    rw [← hu]
    exact (DFunLike.congr_fun (hW j jm) u).trans ((F j).boundary_eq u ub)
  have double : ∀ (p : Simplex (n+3)) (j k : Fin (n+4)), j ≠ k → p j = 0 → p k = 0 → W p = x := by
    intro p j k jk hj hk
    by_cases h : j = mid
    · exact two p k j jk.symm hk hj fun e => jk (h.trans e.symm)
    · exact two p j k jk hj hk h
  let c : BasedSimplex x (n+2) := ⟨W.comp (facet mid),fun u hu => by
    obtain ⟨l,hl'⟩ := hu
    refine double _ mid (mid.succAbove l) (Fin.succAbove_ne mid l).symm
      (SimplexCone.facet_apply_self mid u) ?_
    rw [SimplexCone.facet_apply_succAbove]
    exact hl'⟩
  let G : Fin (n+4) → BasedSimplex x (n+2) := fun j => if j = mid then c else F j
  have filling : ∀ j, W.comp (facet j) = (G j).simplex := by
    intro j
    by_cases h : j = mid
    · subst h
      simp only [G,ite_true]
      rfl
    · simp only [G,ite_eq_right h]
      exact hW j h
  have sum := BasedSimplex.alternating_sum_eq_zero x (n+2) (by omega) G ⟨W,filling⟩
  have gl : G low = a := by simp only [G,F,ite_eq_right lm,ite_true]
  have gm : G mid = c := by simp only [G,ite_true]
  have gh : G high = b := by simp only [G,F,ite_eq_right hm,ite_eq_right hl,ite_true]
  have others : ∀ j ∈ (Finset.univ : Finset (Fin (n+4))), j ∉ ({low,mid,high} : Finset _) →
      (-1:ℤ)^j.val • (G j).homotopyClass = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    have : G j = BasedSimplex.const x (n+2) := by
      simp only [G,F,ite_eq_right hj.1,ite_eq_right hj.2.1,ite_eq_right hj.2.2]
    rw [this]
    exact smul_zero _
  have three : ∑ j ∈ ({low,mid,high} : Finset _), (-1:ℤ)^j.val • (G j).homotopyClass = 0 :=
    (Finset.sum_subset (Finset.subset_univ _) others).trans sum
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨lm,hl.symm⟩),
    Finset.sum_insert (by
      rw [Finset.mem_singleton]
      exact hm.symm),Finset.sum_singleton,gl,gm,gh] at three
  have value : c.homotopyClass = a.homotopyClass + b.homotopyClass := by
    have e1 : (-1:ℤ)^mid.val = -(-1:ℤ)^low.val := by
      change (-1:ℤ)^(n+2) = -(-1:ℤ)^(n+1)
      rw [pow_succ _ (n+1),mul_neg_one]
    have e2 : (-1:ℤ)^high.val = (-1:ℤ)^low.val := by
      change (-1:ℤ)^(n+3) = (-1:ℤ)^(n+1)
      rw [pow_succ _ (n+2),pow_succ _ (n+1),mul_neg_one,mul_neg_one,neg_neg]
    rw [e1,e2,neg_smul] at three
    have h : (-1:ℤ)^low.val • (a.homotopyClass + b.homotopyClass - c.homotopyClass) = 0 := by
      rw [smul_sub,smul_add,← three]
      abel
    have h' := congrArg (fun z => (-1:ℤ)^low.val • z) h
    simp only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_zero] at h'
    exact (sub_eq_zero.mp h').symm
  let Φ : C(Duffy.Std (n+3),X) := W.comp (coords (n+3))
  have boundary₂ : ∀ s ∈ Duffy.DuffyTriangle.DoubleBoundary (n+3), Φ s = x := by
    rintro s ⟨j,k,jk,hj,hk⟩
    exact double (coords (n+3) s) j k jk hj hk
  have face : ∀ (j : Fin (n+4)), Φ.comp (Duffy.face j) = (G j).simplex.comp (coords (n+2)) := by
    intro j
    ext s
    change W (coords (n+3) (Duffy.face j s)) = (G j).simplex (coords (n+2) s)
    rw [coords_face]
    exact DFunLike.congr_fun (filling j) _
  have early : ∀ j : Fin (n+4), j.val < n+1 →
      Φ.comp (Duffy.face j) = ContinuousMap.const _ x := by
    intro j hj
    have j1 : j ≠ low := fun e => by
      have := congrArg Fin.val e
      simp only [low] at this
      omega
    have j2 : j ≠ mid := fun e => by
      have := congrArg Fin.val e
      simp only [mid] at this
      omega
    have j3 : j ≠ high := fun e => by
      have := congrArg Fin.val e
      simp only [high] at this
      omega
    rw [face]
    simp only [G,F,ite_eq_right j1,ite_eq_right j2,ite_eq_right j3]
    rfl
  have three' := Duffy.SimplexAddition.three_face (n := n+1) Φ boundary₂ early
  have based : ∀ (i : Fin 3) (j : Fin (n+4)), j.val = n+1+i.val →
      Duffy.SimplexAddition.basedFace Φ boundary₂ (Duffy.DuffyTriangle.lastFace (n+1) i) =
        ofBased (G j) := by
    intro i j hj
    have e : Duffy.DuffyTriangle.lastFace (n+1) i = j :=
      Fin.ext ((Duffy.DuffyTriangle.lastFace_val (n+1) i).trans hj.symm)
    refine Subtype.ext ?_
    change Φ.comp (Duffy.face _) = (G j).simplex.comp (coords (n+2))
    rw [e]
    exact face j
  rw [based 0 low rfl,based 1 mid rfl,based 2 high rfl,gl,gm,gh] at three'
  change classValue (a.homotopyClass + b.homotopyClass) =
    classValue a.homotopyClass * classValue b.homotopyClass
  rw [← value]
  exact three'.trans (mul_comm _ _)

def classHom (n : ℕ) : BasedSimplex.HomotopyClasses x (n+2) →+ Additive (π_ (n+2) X x) :=
  AddMonoidHom.mk' (fun p => Additive.ofMul (classValue p)) fun p q => by
    rw [classValue_add]
    rfl

def singularSimplexOf {n : ℕ} (g : C(Simplex n, X)) : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  simplexOf (X := TopCat.of X) (g.comp (coords n))

section Coefficients

variable {R : Type} [CommRing R]

def toSingular (n : ℕ) : Chains R X n →ₗ[R] ((singularFunctor R).obj (TopCat.of X)).X n :=
  Finsupp.linearCombination R fun g => chain (singularSimplexOf g)

def ofSingular (n : ℕ) : ((singularFunctor R).obj (TopCat.of X)).X n →ₗ[R] Chains R X n :=
  (Finsupp.lmapDomain R R fun g : simplexModel n ⟶ TopCat.of X =>
      (g.hom.comp ⟨ULift.up,continuous_uliftUp⟩).comp (coordsInv n)).comp
    (splitSimplex (TopCat.of X) n).hom

theorem ofSingular_chain (n : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ofSingular n (chain (R := R) s) = Chains.generator ((simplexMap s).comp (coordsInv n)) := by
  change Finsupp.mapDomain _ (splitSimplex (TopCat.of X) n
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex s
      (R := coefficientModule R) (ULift.up 1))) = _
  rw [splitSimplex_ι,Finsupp.mapDomain_single]
  rfl

theorem simplexMap_singularSimplexOf {n : ℕ} (g : C(Simplex n, X)) :
    simplexMap (singularSimplexOf g) = g.comp (coords n) :=
  ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).apply_symm_apply _

theorem ofSingular_toSingular (n : ℕ) (z : Chains R X n) : ofSingular n (toSingular n z) = z := by
  have h : (ofSingular n).comp (toSingular n) = LinearMap.id (R := R) (M := Chains R X n) := by
    refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
    change ofSingular n (toSingular n (Finsupp.single g 1)) = Finsupp.single g 1
    rw [toSingular,Finsupp.linearCombination_single,one_smul,ofSingular_chain,
      simplexMap_singularSimplexOf,ContinuousMap.comp_assoc]
    have e : (coords n).comp (coordsInv n) = ContinuousMap.id _ :=
      ContinuousMap.ext (coords_coordsInv n)
    rw [e,ContinuousMap.comp_id]
    rfl
  exact LinearMap.congr_fun h z

theorem d_chain (n : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n+1⦌) :
    ((singularFunctor R).obj (TopCat.of X)).d (n+1) n (chain s) =
      ∑ i : Fin (n+2), (-1:R)^i.val • chain ((TopCat.toSSet.obj (TopCat.of X)).δ i s) := by
  have h := ConcreteCategory.congr_hom ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d
    (R := coefficientModule R) s) (ULift.up (1 : R))
  refine h.trans ?_
  simp [chain,← Int.cast_smul_eq_zsmul R]

theorem simplexMap_δ (n : ℕ) (i : Fin (n+2)) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n+1⦌) :
    simplexMap ((TopCat.toSSet.obj (TopCat.of X)).δ i s) = (simplexMap s).comp (Duffy.face i) :=
  rfl

theorem δ_singularSimplexOf (n : ℕ) (i : Fin (n+2)) (g : C(Simplex (n+1), X)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (singularSimplexOf g) =
      singularSimplexOf (g.comp (facet i)) := by
  apply ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).injective
  change simplexMap ((TopCat.toSSet.obj (TopCat.of X)).δ i (singularSimplexOf g)) =
    simplexMap (singularSimplexOf (g.comp (facet i)))
  rw [simplexMap_δ,simplexMap_singularSimplexOf,simplexMap_singularSimplexOf]
  exact ContinuousMap.ext fun s => congrArg g (coords_face n i s)

theorem toSingular_boundary (n : ℕ) (z : Chains R X (n+1)) :
    ((singularFunctor R).obj (TopCat.of X)).d (n+1) n (toSingular (n+1) z) =
      toSingular n (Chains.boundary R n z) := by
  have h : (((singularFunctor R).obj (TopCat.of X)).d (n+1) n).hom.comp (toSingular (n+1)) =
      (toSingular n).comp (Chains.boundary R n) := by
    refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
    change ((singularFunctor R).obj (TopCat.of X)).d (n+1) n
        (toSingular (n+1) (Finsupp.single g 1)) =
      toSingular n (Chains.boundary R n (Chains.generator g))
    rw [toSingular,Finsupp.linearCombination_single,one_smul,d_chain,Chains.boundary_generator,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,δ_singularSimplexOf]
    refine congrArg ((-1:R)^i.val • ·) ?_
    change _ = toSingular n (Finsupp.single (g.comp (facet i)) 1)
    rw [toSingular,Finsupp.linearCombination_single,one_smul]
  exact LinearMap.congr_fun h z

theorem ofSingular_boundary (n : ℕ) (w : ((singularFunctor R).obj (TopCat.of X)).X (n+1)) :
    ofSingular n (((singularFunctor R).obj (TopCat.of X)).d (n+1) n w) =
      Chains.boundary R n (ofSingular (n+1) w) := by
  have h : ((singularFunctor R).obj (TopCat.of X)).d (n+1) n ≫
        ModuleCat.ofHom (X := ((singularFunctor R).obj (TopCat.of X)).X n) (ofSingular n) =
      ModuleCat.ofHom (X := ((singularFunctor R).obj (TopCat.of X)).X (n+1))
        ((Chains.boundary R n).comp (ofSingular (n+1))) := by
    refine singular_ext fun s r => ?_
    have e : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex s (R := coefficientModule R) r =
        r.down • chain s := by
      have er : r = r.down • (ULift.up (1 : R)) := by
        apply ULift.down_injective
        change r.down = r.down * 1
        rw [mul_one]
      conv_lhs => rw [er]
      exact map_smul _ _ _
    rw [e,map_smul,map_smul]
    refine congrArg (r.down • ·) ?_
    change ofSingular n (((singularFunctor R).obj (TopCat.of X)).d (n+1) n (chain s)) =
      Chains.boundary R n (ofSingular (n+1) (chain s))
    rw [d_chain,map_sum,ofSingular_chain,Chains.boundary_generator]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,ofSingular_chain,simplexMap_δ]
    refine congrArg (fun f : C(Simplex n, X) => (-1:R)^i.val • (Chains.generator f : Chains R X n)) ?_
    refine ContinuousMap.ext fun p => congrArg (simplexMap s) ?_
    apply (Duffy.coordinates (n+1)).injective
    change coords (n+1) (Duffy.face i (coordsInv n p)) =
      coords (n+1) (coordsInv (n+1) (facet i p))
    rw [coords_face,coords_coordsInv,coords_coordsInv]
  exact ConcreteCategory.congr_hom h w

theorem chains_acyclic_of_cubical (n : ℕ)
    (hH : ∀ z : NChains R X (n+1), boundary R X n z = 0 →
      ∃ w : NChains R X (n+2), boundary R X (n+1) w = z)
    (z : Chains R X (n+1)) (hz : Chains.boundary R n z = 0) :
    ∃ w : Chains R X (n+2), Chains.boundary R (n+1) w = z := by
  have cube : ((cubeFunctor R).obj (TopCat.of X)).ExactAt (n+1) := by
    rw [exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
    intro u hu
    obtain ⟨w,hw⟩ := hH u ((cubeFunctor_d _ _ _).symm.trans hu)
    exact ⟨w,(cubeFunctor_d _ _ _).trans hw⟩
  have sing : ((singularFunctor R).obj (TopCat.of X)).ExactAt (n+1) := by
    rw [exactAt_iff_isZero_homology] at cube ⊢
    exact cube.of_iso (cubeHomologyIso R (TopCat.of X) (n+1)).symm
  rw [exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),ShortComplex.moduleCat_exact_iff] at sing
  have cyc : ((singularFunctor R).obj (TopCat.of X)).d (n+1) n (toSingular (n+1) z) = 0 := by
    rw [toSingular_boundary,hz,map_zero]
  obtain ⟨w,hw⟩ := sing (toSingular (n+1) z) cyc
  refine ⟨ofSingular (n+2) w,?_⟩
  change ((singularFunctor R).obj (TopCat.of X)).d (n+2) (n+1) w = toSingular (n+1) z at hw
  rw [← ofSingular_boundary,hw,ofSingular_toSingular]

end Coefficients

theorem isOfFinOrder_of_cubical_acyclic [PathConnectedSpace X] (r : ℕ)
    (hπ : ∀ i, i+1 < r → Subsingleton (π_ (i+1) X x)) (n : ℕ) (hn : n+3 < 2*r)
    (hH : ∀ z : NChains ℚ X (n+2), boundary ℚ X (n+1) z = 0 →
      ∃ w : NChains ℚ X (n+3), boundary ℚ X (n+2) w = z)
    (a : π_ (n+2) X x) : IsOfFinOrder a := by
  have hv : ∀ i < r, Hurewicz.Vanishes x i := by
    intro i hi
    cases i with
    | zero =>
      have : Subsingleton (π_ 0 X x) :=
        (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).subsingleton
      exact vanishes_of_subsingleton 0
    | succ i =>
      have := hπ i hi
      exact vanishes_of_subsingleton (i+1)
  obtain ⟨p,hp⟩ := classValue_surjective (X := X) (x := x) (n+2) a
  obtain ⟨f,rfl⟩ := Quotient.exists_rep p
  obtain ⟨k,hk,e⟩ := torsion_of_rationalHomology_vanishes x r (by omega) hv n hn
    (chains_acyclic_of_cubical (n+1) hH) f
  have h := congrArg (classHom (x := x) n) e
  rw [map_zsmul,map_zero] at h
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨k,hk,?_⟩
  rw [← hp]
  exact congrArg Additive.toMul h

end Novikov.Serre
