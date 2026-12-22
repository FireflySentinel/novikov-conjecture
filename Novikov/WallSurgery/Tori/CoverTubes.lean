module

public import Novikov.WallSurgery.Tori.CoverDegree
public import Novikov.WallSurgery.Odd.Defs

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter MulOpposite Matrix Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere IsSmoothOpenEmbedding)
open _root_.Novikov.Wall (SU blockMatrix LaurentRing OrientedGroupRing)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming NormalMap SphereDatum
  sphereToBall tubeModel appendStab)
open _root_.Novikov.WallSurgery.Even (Cover Orientation surgeryKernel deckAction
  oppositeActionHom FramingExtendsIn sphereSign sphereClass)
open _root_.Novikov.WallSurgery.Odd (FramedTube IsFramedTube tubeSign coreUnion coreComplementMap
  coreSphere sphereImage meridian parallel LiesOver basePoint tubeSplit)

variable {n : ℕ} {l : Fin n → ℕ}

local notation "w" => (1 : FreeAbelian n →* ℤˣ)

section Algebra

variable (l) (hl : ∀ i, l i ≠ 0)

def scaleRing : LaurentRing n →+* LaurentRing n := (untwisted (latticeScale l)).ringHom

def zeroCoset : ∀ i, Fin (l i) := fun i => ⟨0, Nat.pos_of_ne_zero (hl i)⟩

theorem cosetElement_zeroCoset : cosetElement (zeroCoset l hl) = 1 :=
  Multiplicative.toAdd.injective (funext fun _ => rfl)

def cosetCoordinates (z : LaurentRing n) : (∀ i, Fin (l i)) → LaurentRing n := fun u =>
  transferRingHom l hl z (finPiFinEquiv u) (finPiFinEquiv (zeroCoset l hl))

def cosetCombine (x : (∀ i, Fin (l i)) → LaurentRing n) : LaurentRing n :=
  ∑ u, monomial (cosetElement u) 1 * scaleRing l (x u)

theorem cosetCoordinates_add (a b : LaurentRing n) (u : ∀ i, Fin (l i)) :
    cosetCoordinates l hl (a + b) u = cosetCoordinates l hl a u + cosetCoordinates l hl b u := by
  unfold cosetCoordinates
  rw [map_add]
  rfl

theorem cosetCoordinates_zero (u : ∀ i, Fin (l i)) : cosetCoordinates l hl 0 u = 0 := by
  unfold cosetCoordinates
  rw [map_zero]
  rfl

theorem cosetCoordinates_sum {ι : Type*} (s : Finset ι) (a : ι → LaurentRing n)
    (u : ∀ i, Fin (l i)) :
    cosetCoordinates l hl (∑ i ∈ s, a i) u = ∑ i ∈ s, cosetCoordinates l hl (a i) u := by
  unfold cosetCoordinates
  rw [map_sum,Matrix.sum_apply]

theorem scaleRing_monomial (g : FreeAbelian n) (c : ℤ) :
    scaleRing l (monomial g c) = monomial (latticeScale l g) c :=
  ringHom_monomial (latticeScale l) g c

theorem cosetCoordinates_combine_monomial (u v : ∀ i, Fin (l i)) (a : LaurentRing n) :
    cosetCoordinates l hl (monomial (cosetElement u) 1 * scaleRing l a) v =
      if v = u then a else 0 := by
  induction a using laurent_induction with
  | zero => rw [map_zero,mul_zero,cosetCoordinates_zero,ite_self]
  | add x y hx hy =>
    rw [map_add,mul_add,cosetCoordinates_add,hx,hy]
    split_ifs
    · rfl
    · rw [add_zero]
  | single g c =>
    rw [scaleRing_monomial,monomial_mul_monomial,one_mul]
    unfold cosetCoordinates
    rw [transferRingHom_monomial]
    have h := coset_unique l hl (cosetElement u * latticeScale l g).toAdd (zeroCoset l hl) u
      g.toAdd fun i => by
        change ((u i : ℕ) : ℤ) + l i * g.toAdd i = (((u i : ℕ) : ℤ) + (l i : ℤ) * g.toAdd i) + 0
        rw [add_zero]
    rw [h.1,h.2]
    by_cases e : v = u
    · rw [ite_eq_left e.symm,ite_eq_left e]
      rfl
    · rw [ite_eq_right (Ne.symm e),ite_eq_right e]

theorem cosetCoordinates_combine (x : (∀ i, Fin (l i)) → LaurentRing n) :
    cosetCoordinates l hl (cosetCombine l x) = x := by
  funext v
  unfold cosetCombine
  rw [cosetCoordinates_sum]
  simp only [cosetCoordinates_combine_monomial,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem cosetCombine_coordinates (z : LaurentRing n) :
    cosetCombine l (cosetCoordinates l hl z) = z := by
  induction z using laurent_induction with
  | zero =>
    unfold cosetCombine
    simp only [cosetCoordinates_zero,map_zero,mul_zero,Finset.sum_const_zero]
  | add x y hx hy =>
    have e : cosetCombine l (cosetCoordinates l hl (x + y)) =
        cosetCombine l (cosetCoordinates l hl x) + cosetCombine l (cosetCoordinates l hl y) := by
      unfold cosetCombine
      simp only [cosetCoordinates_add,map_add,mul_add,Finset.sum_add_distrib]
    rw [e,hx,hy]
  | single g c =>
    set u := cosetRem l hl g.toAdd (zeroCoset l hl) with hu
    set q := Multiplicative.ofAdd (cosetQuot l g.toAdd (zeroCoset l hl)) with hq
    have hg : latticeScale l q * cosetElement u = g := by
      rw [hq,hu,latticeScale_cosetQuot,cosetElement_zeroCoset,mul_one]
    have e : monomial g c = monomial (cosetElement u) 1 * scaleRing l (monomial q c) := by
      rw [scaleRing_monomial,monomial_mul_monomial,one_mul,mul_comm (cosetElement u),hg]
    rw [e]
    unfold cosetCombine
    rw [Finset.sum_eq_single u]
    · rw [cosetCoordinates_combine_monomial,ite_eq_left rfl]
    · intro v _ hv
      rw [cosetCoordinates_combine_monomial,ite_eq_right hv,map_zero,mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

theorem cosetCoordinates_mul (a z : LaurentRing n) (u : ∀ i, Fin (l i)) :
    cosetCoordinates l hl (a * z) u =
      ∑ v, transferRingHom l hl a (finPiFinEquiv u) (finPiFinEquiv v) *
        cosetCoordinates l hl z v := by
  unfold cosetCoordinates
  rw [map_mul,Matrix.mul_apply]
  exact (Equiv.sum_comp finPiFinEquiv (fun m => transferRingHom l hl a (finPiFinEquiv u) m *
    transferRingHom l hl z m (finPiFinEquiv (zeroCoset l hl)))).symm

end Algebra

theorem cosetCoordinates_injective (hl : ∀ i, l i ≠ 0) :
    Injective fun z : LaurentRing n => cosetCoordinates l hl z := fun a b e => by
  rw [← cosetCombine_coordinates l hl a,← cosetCombine_coordinates l hl b]
  exact congrArg _ e

theorem cosetCoordinates_blockMatrix (hl : ∀ i, l i ≠ 0) {t r : ℕ} (a : SU w t r)
    (y : Fin r → LaurentRing n) (y' : Fin (r * ∏ i, l i) → LaurentRing n)
    (hy : ∀ i u, y' (finProdFinEquiv (i, finPiFinEquiv u)) = cosetCoordinates l hl (y i) u)
    (i : Fin r) (u : ∀ i, Fin (l i)) :
    cosetCoordinates l hl ((blockMatrix a.1).mulVec (Sum.elim y 0) (.inl i)) u =
        (blockMatrix ((transferRep l hl).suMap t r a).1).mulVec (Sum.elim y' 0)
          (.inl (finProdFinEquiv (i, finPiFinEquiv u))) ∧
      cosetCoordinates l hl ((blockMatrix a.1).mulVec (Sum.elim y 0) (.inr i)) u =
        (blockMatrix ((transferRep l hl).suMap t r a).1).mulVec (Sum.elim y' 0)
          (.inr (finProdFinEquiv (i, finPiFinEquiv u))) := by
  have side : ∀ s : Fin r ⊕ Fin r,
      cosetCoordinates l hl ((blockMatrix a.1).mulVec (Sum.elim y 0) s) u =
        ∑ i', ∑ v, ((transferRep l hl).toRingHom (a.1.val s (.inl i')))
          (finPiFinEquiv u) v * y' (finProdFinEquiv (i', v)) := by
    intro s
    have e : (blockMatrix a.1).mulVec (Sum.elim y 0) s = ∑ i', a.1.val s (.inl i') * y i' := by
      change ∑ x, a.1.val s x * Sum.elim y 0 x = _
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    rw [e,cosetCoordinates_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [cosetCoordinates_mul,← Equiv.sum_comp finPiFinEquiv fun v =>
      ((transferRep l hl).toRingHom (a.1.val s (.inl i'))) (finPiFinEquiv u) v *
        y' (finProdFinEquiv (i', v))]
    exact Finset.sum_congr rfl fun v _ => by rw [hy]; rfl
  have other : ∀ s : Fin r ⊕ Fin r,
      (blockMatrix ((transferRep l hl).suMap t r a).1).mulVec (Sum.elim y' 0)
          (_root_.Novikov.Wall.planeIndex r (∏ i, l i) (s, finPiFinEquiv u)) =
        ∑ i', ∑ v, ((transferRep l hl).toRingHom (a.1.val s (.inl i')))
          (finPiFinEquiv u) v * y' (finProdFinEquiv (i', v)) := by
    intro s
    change ∑ x, ((transferRep l hl).suMap t r a).1.val
      (_root_.Novikov.Wall.planeIndex r (∏ i, l i) (s, finPiFinEquiv u)) x * Sum.elim y' 0 x = _
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun v _ => ?_
    exact congrArg (· * y' (finProdFinEquiv (i', v)))
      ((transferRep l hl).val_suMap_apply a s (.inl i') (finPiFinEquiv u) v)
  exact ⟨(side (.inl i)).trans (other (.inl i)).symm,
    (side (.inr i)).trans (other (.inr i)).symm⟩

theorem exists_coset_preimage (hl : ∀ i, l i ≠ 0) {t r : ℕ} (a : SU w t r)
    (x : Fin (r * ∏ i, l i) ⊕ Fin (r * ∏ i, l i) → LaurentRing n)
    (z : Fin r ⊕ Fin r → LaurentRing n)
    (h₁ : ∀ i u, cosetCoordinates l hl (z (.inl i)) u =
      x (.inl (finProdFinEquiv (i, finPiFinEquiv u))))
    (h₂ : ∀ i u, cosetCoordinates l hl (z (.inr i)) u =
      x (.inr (finProdFinEquiv (i, finPiFinEquiv u)))) :
    (∃ y : Fin r → LaurentRing n, z = (blockMatrix a.1).mulVec (Sum.elim y 0)) ↔
      ∃ y' : Fin (r * ∏ i, l i) → LaurentRing n,
        x = (blockMatrix ((transferRep l hl).suMap t r a).1).mulVec (Sum.elim y' 0) := by
  have idx : ∀ m : Fin (r * ∏ i, l i), ∃ i u, m = finProdFinEquiv (i, finPiFinEquiv u) := by
    intro m
    obtain ⟨⟨i, v⟩, rfl⟩ := finProdFinEquiv.surjective m
    obtain ⟨u, rfl⟩ := finPiFinEquiv.surjective v
    exact ⟨i, u, rfl⟩
  constructor
  · rintro ⟨y, rfl⟩
    set y' : Fin (r * ∏ i, l i) → LaurentRing n := fun m =>
      cosetCoordinates l hl (y (finProdFinEquiv.symm m).1)
        (finPiFinEquiv.symm (finProdFinEquiv.symm m).2) with hy'
    have hy : ∀ i u, y' (finProdFinEquiv (i, finPiFinEquiv u)) = cosetCoordinates l hl (y i) u :=
      fun i u => by simp only [hy',Equiv.symm_apply_apply]
    refine ⟨y', funext fun m => ?_⟩
    rcases m with m | m
    · obtain ⟨i, u, rfl⟩ := idx m
      rw [← h₁]
      exact (cosetCoordinates_blockMatrix hl a y y' hy i u).1
    · obtain ⟨i, u, rfl⟩ := idx m
      rw [← h₂]
      exact (cosetCoordinates_blockMatrix hl a y y' hy i u).2
  · rintro ⟨y', rfl⟩
    set y : Fin r → LaurentRing n := fun i =>
      cosetCombine l fun u => y' (finProdFinEquiv (i, finPiFinEquiv u)) with hy
    have hy' : ∀ i u, y' (finProdFinEquiv (i, finPiFinEquiv u)) =
        cosetCoordinates l hl (y i) u := fun i u => by
      exact (congrFun (cosetCoordinates_combine l hl fun u =>
        y' (finProdFinEquiv (i, finPiFinEquiv u))) u).symm
    refine ⟨y, funext fun s => cosetCoordinates_injective hl (funext fun u => ?_)⟩
    dsimp only
    rcases s with i | i
    · rw [h₁]
      exact (cosetCoordinates_blockMatrix hl a y y' hy' i u).1.symm
    · rw [h₂]
      exact (cosetCoordinates_blockMatrix hl a y y' hy' i u).2.symm

section Action

variable {j k : ℕ} {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
  {φ : C(M, Target j n)} {φ' : C(M', Target j n)}
  (Ψ : C(Cover (targetCover j n) φ', Cover (targetCover j n) φ))
  (hΨ : ∀ (g : FreeAbelian n) c, Ψ (g • c) = latticeScale l g • Ψ c)

theorem monomial_smul_homology (g : FreeAbelian n) (c : ℤ)
    (x : Homology ℤ (Cover (targetCover j n) φ) k) :
    (op (monomial g c : LaurentRing n) : (OrientedGroupRing w)ᵐᵒᵖ) • x =
      c • deckAction (targetCover j n) φ k g⁻¹ x := by
  change (oppositeActionHom w (targetCover j n) φ k (op (monomial g c))) x = _
  have e : oppositeActionHom w (targetCover j n) φ k (op (monomial g c)) =
      c • deckAction (targetCover j n) φ k g⁻¹ := by
    change (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover (targetCover j n) φ) k))ᵐᵒᵖ
      (FreeAbelian n) _ (MonoidAlgebra.single g c)).unop = _
    rw [MonoidAlgebra.lift_single]
    rfl
  rw [e]
  rfl

include hΨ

theorem deckAction_natural (g : FreeAbelian n) (x : Homology ℤ (Cover (targetCover j n) φ') k) :
    (inducedMap ℤ Ψ).homologyMap k (deckAction (targetCover j n) φ' k g x) =
      deckAction (targetCover j n) φ k (latticeScale l g)
        ((inducedMap ℤ Ψ).homologyMap k x) := by
  have e : Ψ.comp (LefschetzDuality.translate (FreeAbelian n) g) =
      (LefschetzDuality.translate (FreeAbelian n) (latticeScale l g)).comp Ψ :=
    ContinuousMap.ext fun c => hΨ g c
  change ((inducedMap ℤ Ψ).homologyMap k).comp
      ((inducedMap ℤ (LefschetzDuality.translate (FreeAbelian n) g)).homologyMap k) x =
    ((inducedMap ℤ (LefschetzDuality.translate (FreeAbelian n)
      (latticeScale l g))).homologyMap k).comp ((inducedMap ℤ Ψ).homologyMap k) x
  rw [← ChainMap.homologyMap_comp,← ChainMap.homologyMap_comp,← inducedMap_comp,
    ← inducedMap_comp,e]

theorem scaleRing_smul_homology (a : LaurentRing n)
    (x : Homology ℤ (Cover (targetCover j n) φ') k) :
    (inducedMap ℤ Ψ).homologyMap k ((op a : (OrientedGroupRing w)ᵐᵒᵖ) • x) =
      (op (scaleRing l a) : (OrientedGroupRing w)ᵐᵒᵖ) • (inducedMap ℤ Ψ).homologyMap k x := by
  induction a using laurent_induction with
  | zero => rw [op_zero,zero_smul,map_zero,map_zero,op_zero,zero_smul]
  | add a b ha hb => rw [op_add,add_smul,map_add,map_add,op_add,add_smul,ha,hb]
  | single g c =>
    rw [scaleRing_monomial,monomial_smul_homology,monomial_smul_homology,map_zsmul,
      deckAction_natural Ψ hΨ,map_inv]

end Action

theorem homologyMap_homeomorph_symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) (x : Homology ℤ X k) :
    (inducedMap ℤ (e.symm : C(Y, X))).homologyMap k
      ((inducedMap ℤ (e : C(X, Y))).homologyMap k x) = x := by
  have c : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X :=
    ContinuousMap.ext e.symm_apply_apply
  change ((inducedMap ℤ (e.symm : C(Y, X))).homologyMap k).comp
    ((inducedMap ℤ (e : C(X, Y))).homologyMap k) x = x
  rw [← ChainMap.homologyMap_comp,← inducedMap_comp,c,inducedMap_id,ChainMap.homologyMap_id]
  rfl

theorem homologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (k : ℕ) (x : Homology ℤ X k) :
    (inducedMap ℤ g).homologyMap k ((inducedMap ℤ f).homologyMap k x) =
      (inducedMap ℤ (g.comp f)).homologyMap k x := by
  change ((inducedMap ℤ g).homologyMap k).comp ((inducedMap ℤ f).homologyMap k) x = _
  rw [← ChainMap.homologyMap_comp,← inducedMap_comp]

theorem isLocalDiffeomorph_of_comp {E H F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {T M M' : Type*} [TopologicalSpace T] [ChartedSpace G T] [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] {p : M' → M} {g : T → M'}
    (hp : IsLocalDiffeomorph I I ∞ p) (hg : Continuous g)
    (hc : IsLocalDiffeomorph J I ∞ (p ∘ g)) : IsLocalDiffeomorph J I ∞ g := by
  intro x
  set v := hp (g x) with hv
  have h₁ := hc x
  have h₂ := v.localInverse_isLocalDiffeomorphAt
  have e : (fun y => v.localInverse (p (g y))) =ᶠ[𝓝 x] g := by
    have h : ∀ᶠ z in 𝓝 (g x), v.localInverse (p z) = z := v.localInverse_eventuallyEq_left
    exact hg.continuousAt.eventually h
  refine isLocalDiffeomorphAt_congr ?_ e.symm
  exact isLocalDiffeomorphAt_chain (I₂ := I) (I₃ := I) (I₄ := I) inferInstance inferInstance
    inferInstance inferInstance (p ∘ g) v.localInverse id h₁ h₂
    ((Diffeomorph.refl I M' ∞).isLocalDiffeomorph _) (Filter.EventuallyEq.rfl)

section Tubes

variable {j t r s : ℕ} {M M' : CompactManifold.{0} (manifoldModel (2 * t + 1))}
  {pr : M'.carrier → M.carrier} {φ : C(M, Target j n)} {φ' : C(M', Target j n)}
  {ξ : ProjectionBundle (Target j n)}
  {A : (Fin (2 * t + 1) → ℝ) ≃L[ℝ] (Fin (2 * t + 1) → ℝ)}
  (hl : ∀ i, l i ≠ 0)
  (h : IsCoverLift (manifoldModel (2 * t + 1)) (manifoldModel (2 * t + 1)) l pr φ' φ)

def liftTube (f : FramedTube (targetCover j n) φ t) (u : ∀ i, Fin (l i)) :
    FramedTube (targetCover j n) φ' t :=
  ((coverSpaceEquiv h hl).symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')).comp
    ((LefschetzDuality.translate (FreeAbelian n) (cosetElement u)⁻¹).comp f)

theorem pr_liftTube (f : FramedTube (targetCover j n) φ t) (u : ∀ i, Fin (l i))
    (p : HandleSphere (t + 1) × EuclideanSpace ℝ (Fin (t + 1))) :
    pr (liftTube hl h f u p).1.1 = (f p).1.1 :=
  (congrArg (fun c : Cover (targetCover j n) φ => c.1.1)
    ((coverSpaceEquiv h hl).apply_symm_apply ((cosetElement u)⁻¹ • f p)) :)

theorem liftTube_fiber (f : FramedTube (targetCover j n) φ t) (u : ∀ i, Fin (l i))
    (p : HandleSphere (t + 1) × EuclideanSpace ℝ (Fin (t + 1))) :
    (liftTube hl h f u p).1.2 =
      (coverShift j hl).symm ((cosetElement u)⁻¹ • (f p).1.2) := rfl

theorem isSmoothOpenEmbedding_liftTube
    (f : FramedTube (targetCover j n) φ t) (u : ∀ i, Fin (l i))
    (hf : IsSmoothOpenEmbedding (tubeModel (t + 1) t) (manifoldModel (2 * t + 1))
      fun p => (f p).1.1) :
    IsSmoothOpenEmbedding (tubeModel (t + 1) t) (manifoldModel (2 * t + 1))
      fun p => (liftTube hl h f u p).1.1 := by
  have e : pr ∘ (fun p => (liftTube hl h f u p).1.1) = fun p => (f p).1.1 :=
    funext fun p => pr_liftTube hl h f u p
  have hc : Continuous fun p => (liftTube hl h f u p).1.1 :=
    (Cover.base (targetCover j n) φ').continuous.comp (liftTube hl h f u).continuous
  have hd : IsLocalDiffeomorph (tubeModel (t + 1) t) (manifoldModel (2 * t + 1)) ∞
      fun p => (liftTube hl h f u p).1.1 :=
    isLocalDiffeomorph_of_comp h.isLocalDiffeomorph hc (e ▸ hf.isLocalDiffeomorph)
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hc (fun a b hab => ?_)
    hd.isOpenMap, hd⟩
  refine hf.isOpenEmbedding.injective ?_
  rw [← pr_liftTube hl h f u a,← pr_liftTube hl h f u b]
  exact congrArg pr hab

theorem exists_disc_lift (hl : ∀ i, l i ≠ 0) {q : ℕ}
    (g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Target j n))
    (a : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) (e : Target j n) (he : coverMap l e = g a) :
    ∃ g' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Target j n),
      (∀ x, coverMap l (g' x) = g x) ∧ g' a = e := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin q)) 1).locallyPathConnectedSpace
  obtain ⟨g', ⟨h₁, h₂⟩, -⟩ :=
    (isCoveringMap_coverMap (j := j) l hl).existsUnique_continuousMap_lifts g a e he
  exact ⟨g', fun x => congrFun h₂ x, h₁⟩

theorem isFramedTube_liftTube (ht : 1 ≤ t)
    (hchart : ∀ q, ∀ᶠ v in 𝓝 q, chartAt (ManifoldHalfSpace (2 * t + 1)) q v =
      chartAt (ManifoldHalfSpace (2 * t + 1)) (pr q) (pr v))
    {s : ℕ} (F : StableFraming (manifoldModel (2 * t + 1)) (ξ.pullback φ) s)
    (o : Orientation (manifoldModel (2 * t + 1)) w (targetCover j n) φ)
    (o' : Orientation (manifoldModel (2 * t + 1)) w (targetCover j n) φ')
    (ho : ∀ c, o'.sign c = o.sign (coverSpaceEquiv h hl c))
    (f : FramedTube (targetCover j n) φ t)
    (hf : IsFramedTube F o (Odd.oddCoordinates t) f) (u : ∀ i, Fin (l i)) :
    IsFramedTube (coverFraming h F A) o' (Odd.oddCoordinates t) (liftTube hl h f u) := by
  have hpr := h.isLocalDiffeomorph
  have hd : ∀ q, (show (Fin (2 * t + 1) → ℝ) →L[ℝ] (Fin (2 * t + 1) → ℝ) from
      mfderiv (manifoldModel (2 * t + 1)) (manifoldModel (2 * t + 1)) pr q) =
        ContinuousLinearMap.id ℝ _ := fun q =>
    mfderiv_of_lifted (hpr q).contMDiffAt.continuousAt (hchart q)
  have emb := isSmoothOpenEmbedding_liftTube hl h f u hf.isSmoothOpenEmbedding
  have e : (fun p => pr (liftTube hl h f u p).1.1) = fun p => (f p).1.1 :=
    funext fun p => pr_liftTube hl h f u p
  have dt : ∀ p, (show EuclideanSpace ℝ (Fin t) × EuclideanSpace ℝ (Fin (t + 1)) →L[ℝ]
        (Fin (2 * t + 1) → ℝ) from mfderiv (tubeModel (t + 1) t) (manifoldModel (2 * t + 1))
          (fun p => (liftTube hl h f u p).1.1) p) =
      mfderiv (tubeModel (t + 1) t) (manifoldModel (2 * t + 1)) (fun p => (f p).1.1) p := by
    intro p
    have d₁ : MDifferentiableAt (tubeModel (t + 1) t) (manifoldModel (2 * t + 1))
        (fun p => (liftTube hl h f u p).1.1) p :=
      (emb.isLocalDiffeomorph p).mdifferentiableAt (by simp)
    have d₂ : MDifferentiableAt (manifoldModel (2 * t + 1)) (manifoldModel (2 * t + 1)) pr
        (liftTube hl h f u p).1.1 := (hpr _).mdifferentiableAt (by simp)
    have c := mfderiv_comp p d₂ d₁
    refine ContinuousLinearMap.ext fun v => ?_
    have c' := DFunLike.congr_fun ((show (fun p => (f p).1.1) =ᶠ[𝓝 p]
      pr ∘ fun p => (liftTube hl h f u p).1.1 from
        Filter.Eventually.of_forall fun p => (congrFun e p).symm).mfderiv_eq.trans c) v
    have i := DFunLike.congr_fun (hd (liftTube hl h f u p).1.1)
      (mfderiv (tubeModel (t + 1) t) (manifoldModel (2 * t + 1))
        (fun p => (liftTube hl h f u p).1.1) p v)
    exact (c'.trans i).symm
  refine
    { isSmoothOpenEmbedding := emb
      isInteriorPoint := fun p => ?_
      framed := ?_
      tubeSign_eq := fun a => ?_ }
  · refine ((hpr _).isInteriorPoint_iff (by simp)).2 ?_
    exact (congrArg (manifoldModel (2 * t + 1)).IsInteriorPoint (pr_liftTube hl h f u p)).mpr
      (hf.isInteriorPoint p)
  · obtain ⟨β, hβ, m, Φ, hΦc, hΦp, hΦb, hΦ⟩ := hf.framed
    set z₀ := basePoint t with hz₀
    have e₀ : coverMap l (φ' (liftTube hl h f u (z₀, 0)).1.1) = β.disc (sphereToBall z₀) :=
      (h.comm _).symm.trans ((congrArg φ (pr_liftTube hl h f u (z₀, 0))).trans
        ((β.disc_sphere z₀).trans (congrArg φ (hβ z₀))).symm)
    obtain ⟨g', hg', hg₀⟩ := exists_disc_lift hl β.disc (sphereToBall z₀) _ e₀
    have hsphere : Continuous fun z : HandleSphere (t + 1) => (liftTube hl h f u (z, 0)).1.1 :=
      (Cover.base (targetCover j n) φ').continuous.comp ((liftTube hl h f u).continuous.comp
        (continuous_id.prodMk continuous_const))
    have hdisc : ∀ z, g' (sphereToBall z) = φ' (liftTube hl h f u (z, 0)).1.1 := by
      have : PreconnectedSpace (HandleSphere (t + 1)) := by
        refine isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere ?_ _ _)
        rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (t + 1)) ℝ).toBasis,
          Fintype.card_fin]
        exact_mod_cast Nat.lt_add_of_pos_left ht
      have key := (isCoveringMap_coverMap (j := j) l hl).eq_of_comp_eq
        (g₁ := fun z : HandleSphere (t + 1) => g' (sphereToBall z))
        (g₂ := fun z => φ' (liftTube hl h f u (z, 0)).1.1)
        (g'.continuous.comp (continuous_subtype_val.subtype_mk _))
        (φ'.continuous.comp hsphere) (funext fun z =>
          (hg' _).trans ((β.disc_sphere z).trans ((congrArg φ (hβ z)).trans
            ((congrArg φ (pr_liftTube hl h f u (z, 0))).symm.trans (h.comm _))))) z₀ hg₀
      exact congrFun key
    refine ⟨⟨⟨fun z => (liftTube hl h f u (z, 0)).1.1, hsphere⟩, g', hdisc⟩, fun _ => rfl, ?_⟩
    set B : ((Fin (2 * t + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + m) → ℝ)) →L[ℝ]
        (Fin (2 * t + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + m) → ℝ) :=
      A.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ _) with hB
    refine ⟨m, fun x => B.comp (Φ x), continuous_const.clm_comp hΦc, fun x a b c => ?_,
      fun x => ?_, fun z v r e ww c => ?_⟩
    · change B (Φ x (a, ξ.proj (coverMap l (g' x)) b, c)) = B (Φ x (a, b, c))
      rw [hg']
      exact congrArg B (hΦp x a b c)
    · have es : {p : (EuclideanSpace ℝ (Fin (t + 1)) × EuclideanSpace ℝ (Fin (t + 1))) ×
            (Fin ξ.amb → ℝ) × (Fin (s + m) → ℝ) | ξ.proj (coverMap l (g' x)) p.2.1 = p.2.1} =
          {p | ξ.proj (β.disc x) p.2.1 = p.2.1} := by rw [hg']
      have b := (A.symm.toLinearEquiv.toEquiv.prodCongr
        (Equiv.refl ((Fin ξ.rank → ℝ) × (Fin (s + 1 + m) → ℝ)))).bijective.bijOn_univ
      exact (congrArg (fun S => BijOn (B ∘ Φ x) S univ) es).mpr (b.comp (hΦb x))
    · have key : ∀ (p : M.carrier) (_ : p = (f (z, 0)).1.1) (a b : Fin (2 * t + 1) → ℝ)
          (_ : a = b) (u₁ : Fin ξ.amb → ℝ) (u₂ : Fin s → ℝ),
          F.toFun p (a, u₁, u₂) = F.toFun (f (z, 0)).1.1 (b, u₁, u₂) := by
        rintro p rfl a b rfl u₁ u₂
        rfl
      have dv : (show (Fin (2 * t + 1) → ℝ) from
            mfderiv (manifoldModel (2 * t + 1)) (manifoldModel (2 * t + 1)) pr
              (liftTube hl h f u (z, 0)).1.1
              (mfderiv (tubeModel (t + 1) t) (manifoldModel (2 * t + 1))
                (fun p => (liftTube hl h f u p).1.1) (z, 0) (v, e))) =
          mfderiv (tubeModel (t + 1) t) (manifoldModel (2 * t + 1)) (fun p => (f p).1.1)
            (z, 0) (v, e) := by
        have i := DFunLike.congr_fun (hd (liftTube hl h f u (z, 0)).1.1)
          (mfderiv (tubeModel (t + 1) t) (manifoldModel (2 * t + 1))
            (fun p => (liftTube hl h f u p).1.1) (z, 0) (v, e))
        exact i.trans (DFunLike.congr_fun (dt (z, 0)) (v, e))
      have y := key _ (pr_liftTube hl h f u (z, 0)) _ _ dv ww fun i => c (Fin.castAdd m i)
      have m' := hΦ z v r e ww c
      dsimp only at m' ⊢
      refine (congrArg B m').trans ?_
      exact congrArg (fun a : (Fin (2 * t + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) =>
        (A.symm a.1, a.2.1, appendStab (s + 1) m (Fin.snoc (α := fun _ => ℝ) a.2.2 r,
          fun i => c (Fin.natAdd s i)))) y.symm
  · have key := hf.tubeSign_eq a
    unfold tubeSign at key ⊢
    have e₁ : o'.sign (liftTube hl h f u (a, 0)) = o.sign (f (a, 0)) := by
      rw [ho]
      change o.sign (coverSpaceEquiv h hl ((coverSpaceEquiv h hl).symm
        ((cosetElement u)⁻¹ • f (a, 0)))) = _
      rw [Homeomorph.apply_symm_apply,o.equivariant,MonoidHom.one_apply,one_mul]
    dsimp only at key ⊢
    rw [e₁]
    refine Eq.trans ?_ key
    exact congrArg (fun D : EuclideanSpace ℝ (Fin t) × EuclideanSpace ℝ (Fin (t + 1)) →L[ℝ]
        (Fin (2 * t + 1) → ℝ) => (o.sign (f (a, 0)) : ℤ) * sphereSign t a *
      (SignType.sign (LinearMap.det (tubeSplit t ∘ₗ
        (Odd.oddCoordinates t).symm.toContinuousLinearMap.toLinearMap ∘ₗ D.toLinearMap)) : ℤ))
      (dt (a, 0))

theorem targetCover_smul_free (g : FreeAbelian n) (x : (targetCover j n).space)
    (hx : g • x = x) : g = 1 := by
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  have e : x.2 i + (g.toAdd i : ℝ) = x.2 i := congrFun (congrArg Prod.snd hx) i
  have z : (g.toAdd i : ℝ) = 0 := add_eq_left.1 e
  exact_mod_cast z

theorem liftTube_disjoint (hl : ∀ i, l i ≠ 0)
    (h : IsCoverLift (manifoldModel (2 * t + 1)) (manifoldModel (2 * t + 1)) l pr φ' φ)
    (f : FramedTube (targetCover j n) φ t)
    (hf : Injective fun p => (f p).1.1) (u v : ∀ i, Fin (l i))
    (p p' : HandleSphere (t + 1) × EuclideanSpace ℝ (Fin (t + 1)))
    (e : (liftTube hl h f u p).1.1 = (liftTube hl h f v p').1.1) : u = v := by
  have e₁ : (f p).1.1 = (f p').1.1 := by
    rw [← pr_liftTube hl h f u p,← pr_liftTube hl h f v p',e]
  obtain rfl : p = p' := hf e₁
  have e₂ : (targetCover j n).proj ((coverShift j hl).symm ((cosetElement u)⁻¹ • (f p).1.2)) =
      (targetCover j n).proj ((coverShift j hl).symm ((cosetElement v)⁻¹ • (f p).1.2)) := by
    rw [← liftTube_fiber hl h f u p,← liftTube_fiber hl h f v p,
      ← (liftTube hl h f u p).2,← (liftTube hl h f v p).2,e]
  obtain ⟨a, ha⟩ := (targetCover j n).isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 e₂
  have ha' : latticeScale l a • (cosetElement v)⁻¹ • (f p).1.2 =
      (cosetElement u)⁻¹ • (f p).1.2 := by
    have c := congrArg (coverShift j hl) ha
    change coverShift j hl (a • (coverShift j hl).symm ((cosetElement v)⁻¹ • (f p).1.2)) =
      coverShift j hl ((coverShift j hl).symm ((cosetElement u)⁻¹ • (f p).1.2)) at c
    rwa [coverShift_smul,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at c
  have z : cosetElement u * (latticeScale l a * (cosetElement v)⁻¹) = 1 := by
    refine targetCover_smul_free (j := j) _ (f p).1.2 ?_
    rw [mul_smul,mul_smul,ha',smul_inv_smul]
  have z' : latticeScale l a * cosetElement u = latticeScale l 1 * cosetElement v := by
    have c : latticeScale l a * cosetElement u = cosetElement v := by
      have := congrArg (· * cosetElement v) z
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    rw [c,map_one,one_mul]
  exact congrArg Prod.snd (cosetDecomposition_injective (n := n) hl (a₁ := (a, u)) (a₂ := (1, v)) z')

theorem liftTube_covers (hl : ∀ i, l i ≠ 0)
    (h : IsCoverLift (manifoldModel (2 * t + 1)) (manifoldModel (2 * t + 1)) l pr φ' φ)
    (f : FramedTube (targetCover j n) φ t)
    (p : HandleSphere (t + 1) × EuclideanSpace ℝ (Fin (t + 1))) (q : M'.carrier)
    (e : pr q = (f p).1.1) : ∃ u, (liftTube hl h f u p).1.1 = q := by
  obtain ⟨y, hy⟩ := (targetCover j n).isQuotientCoveringMap.toIsQuotientMap.surjective (φ' q)
  have e₁ : (targetCover j n).proj (coverShift j hl y) = (targetCover j n).proj (f p).1.2 := by
    rw [proj_coverShift,hy,← h.comm,e]
    exact (f p).2
  obtain ⟨g, hg⟩ := (targetCover j n).isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 e₁
  obtain ⟨⟨a, u⟩, hu⟩ := cosetDecomposition_surjective (n := n) hl g⁻¹
  refine ⟨u, h.ext ((pr_liftTube hl h f u p).trans e.symm) ?_⟩
  have c : (liftTube hl h f u p).1.2 = a • y := by
    rw [liftTube_fiber]
    refine (coverShift j hl).injective ?_
    rw [Homeomorph.apply_symm_apply,coverShift_smul]
    have hg' : coverShift j hl y = g • (f p).1.2 := hg.symm
    rw [hg',smul_smul]
    refine congrArg (· • (f p).1.2) ?_
    have c' : (cosetElement u)⁻¹ = latticeScale l a * g := by
      have d : latticeScale l a * cosetElement u = g⁻¹ := hu
      rw [eq_comm,← mul_inv_eq_one,inv_inv,mul_comm,← mul_assoc,mul_comm (cosetElement u),d,
        inv_mul_cancel]
    exact c'
  rw [(liftTube hl h f u p).2,c,(targetCover j n).proj_smul,hy]

theorem hasMatrix_cover (ht : 1 ≤ t) (hl : ∀ i, l i ≠ 0)
    (h : IsCoverLift (manifoldModel (2 * t + 1)) (manifoldModel (2 * t + 1)) l pr φ' φ)
    (hchart : ∀ q, ∀ᶠ v in 𝓝 q, chartAt (ManifoldHalfSpace (2 * t + 1)) q v =
      chartAt (ManifoldHalfSpace (2 * t + 1)) (pr q) (pr v))
    {s : ℕ} (F : StableFraming (manifoldModel (2 * t + 1)) (ξ.pullback φ) s)
    (o : Orientation (manifoldModel (2 * t + 1)) w (targetCover j n) φ)
    (o' : Orientation (manifoldModel (2 * t + 1)) w (targetCover j n) φ')
    (ho : ∀ c, o'.sign c = o.sign (coverSpaceEquiv h hl c))
    (a : SU w t r) (ha : Odd.HasMatrix F o (Odd.oddCoordinates t) a) :
    Odd.HasMatrix (coverFraming h F A) o' (Odd.oddCoordinates t)
      ((transferRep l hl).suMap t r a) := by
  obtain ⟨f, hf, hdisj, hker, m, p, hm, hp, hrel⟩ := ha
  set d := ∏ i, l i with hd
  set ν : Fin (r * d) → Fin r × (∀ i, Fin (l i)) := fun x =>
    ((finProdFinEquiv.symm x).1, finPiFinEquiv.symm (finProdFinEquiv.symm x).2) with hν
  set μ : Fin r → (∀ i, Fin (l i)) → Fin (r * d) := fun i u =>
    finProdFinEquiv (i, finPiFinEquiv u) with hμ
  have νμ : ∀ i u, ν (μ i u) = (i, u) := fun i u => by
    simp only [hν,hμ,Equiv.symm_apply_apply]
  have sumμ : ∀ {β : Type} [AddCommMonoid β] (g : Fin (r * d) → β),
      ∑ x, g x = ∑ i, ∑ u, g (μ i u) := fun g => by
    rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp finPiFinEquiv
      (fun y => g (finProdFinEquiv (i, y)))).symm
  set f' : Fin (r * d) → FramedTube (targetCover j n) φ' t := fun x =>
    liftTube hl h (f (ν x).1) (ν x).2 with hf'
  have f'μ : ∀ i u, f' (μ i u) = liftTube hl h (f i) u := fun i u => by
    simp only [hf',νμ]
  set Φ := coverSpaceEquiv h hl with hΦ
  set Ψ : C(Cover (targetCover j n) φ', Cover (targetCover j n) φ) :=
    (Φ : C(Cover (targetCover j n) φ', Cover (targetCover j n) φ)) with hΨ
  have Ψsmul : ∀ (g : FreeAbelian n) c, Ψ (g • c) = latticeScale l g • Ψ c := fun g c =>
    coverSpaceEquiv_smul h hl g c
  have Ψinj : Injective ((inducedMap ℤ Ψ).homologyMap t) := by
    refine LeftInverse.injective (g := (inducedMap ℤ (Φ.symm :
      C(Cover (targetCover j n) φ, Cover (targetCover j n) φ'))).homologyMap t) fun x => ?_
    exact homologyMap_homeomorph_symm Φ t x
  have core : ∀ i u, (inducedMap ℤ Ψ).homologyMap t
        (sphereImage ((liftTube hl h (f i) u).comp (coreSphere t))) =
      (op (monomial (cosetElement u) 1 : LaurentRing n) : (OrientedGroupRing w)ᵐᵒᵖ) •
        sphereImage ((f i).comp (coreSphere t)) := by
    intro i u
    rw [monomial_smul_homology,one_smul]
    change (inducedMap ℤ Ψ).homologyMap t ((inducedMap ℤ
        ((liftTube hl h (f i) u).comp (coreSphere t))).homologyMap t (sphereClass t)) =
      (inducedMap ℤ (LefschetzDuality.translate (FreeAbelian n)
        (cosetElement u)⁻¹)).homologyMap t ((inducedMap ℤ
          ((f i).comp (coreSphere t))).homologyMap t (sphereClass t))
    rw [homologyMap_comp_apply,homologyMap_comp_apply]
    have c : Ψ.comp ((liftTube hl h (f i) u).comp (coreSphere t)) =
        (LefschetzDuality.translate (FreeAbelian n) (cosetElement u)⁻¹).comp
          ((f i).comp (coreSphere t)) :=
      ContinuousMap.ext fun z => Φ.apply_symm_apply _
    rw [c]
  have mapK : ∀ x : Homology ℤ (Cover (targetCover j n) φ') t,
      x ∈ surgeryKernel w (targetCover j n) φ' t ↔
        (inducedMap ℤ Ψ).homologyMap t x ∈ surgeryKernel w (targetCover j n) φ t := by
    intro x
    set L : C((targetCover j n).space, (targetCover j n).space) :=
      (coverShift j hl : C((targetCover j n).space, (targetCover j n).space)) with hL
    have c : (Cover.map (targetCover j n) φ).comp Ψ = L.comp (Cover.map (targetCover j n) φ') :=
      ContinuousMap.ext fun _ => rfl
    change (inducedMap ℤ (Cover.map (targetCover j n) φ')).homologyMap t x = 0 ↔
      (inducedMap ℤ (Cover.map (targetCover j n) φ)).homologyMap t
        ((inducedMap ℤ Ψ).homologyMap t x) = 0
    rw [homologyMap_comp_apply,c,← homologyMap_comp_apply]
    constructor
    · intro hx
      rw [hx,map_zero]
    · intro hx
      have i := homologyMap_homeomorph_symm (coverShift j hl) t
        ((inducedMap ℤ (Cover.map (targetCover j n) φ')).homologyMap t x)
      rw [hx,map_zero] at i
      exact i.symm
  have total : ∀ (y : Fin (r * d) → LaurentRing n)
      (g' : Fin (r * d) → Homology ℤ (Cover (targetCover j n) φ') t)
      (g : Fin r → Homology ℤ (Cover (targetCover j n) φ) t),
      (∀ i u, (inducedMap ℤ Ψ).homologyMap t (g' (μ i u)) =
        (op (monomial (cosetElement u) 1 : LaurentRing n) : (OrientedGroupRing w)ᵐᵒᵖ) • g i) →
      (inducedMap ℤ Ψ).homologyMap t (∑ x, (op (y x) : (OrientedGroupRing w)ᵐᵒᵖ) • g' x) =
        ∑ i, (op (cosetCombine l fun u => y (μ i u)) : (OrientedGroupRing w)ᵐᵒᵖ) • g i := by
    intro y g' g hg
    rw [map_sum,sumμ]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cosetCombine
    rw [Finset.op_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [scaleRing_smul_homology Ψ Ψsmul,hg,← mul_smul,← op_mul]
  refine ⟨f', fun x => isFramedTube_liftTube hl h ht hchart F o o' ho _ (hf _) _, ?_, ?_, ?_⟩
  · intro x y hxy
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p₁, rfl⟩ ⟨p₂, e⟩
    have e' : (liftTube hl h (f (ν y).1) (ν y).2 p₂).1.1 =
        (liftTube hl h (f (ν x).1) (ν x).2 p₁).1.1 := e
    have b : (f (ν y).1 p₂).1.1 = (f (ν x).1 p₁).1.1 := by
      rw [← pr_liftTube hl h _ (ν y).2 p₂,← pr_liftTube hl h _ (ν x).2 p₁,e']
    have i₁ : (ν x).1 = (ν y).1 := by
      by_contra ne
      exact Set.disjoint_left.1 (hdisj (Ne.symm ne)) (mem_range_self p₂) ⟨p₁, b.symm⟩
    rw [← i₁] at e'
    have i₂ := liftTube_disjoint hl h (f (ν x).1)
      (hf (ν x).1).isSmoothOpenEmbedding.isOpenEmbedding.injective _ _ p₂ p₁ e'
    refine hxy (finProdFinEquiv.symm.injective (Prod.ext i₁ ?_))
    exact (finPiFinEquiv.symm.injective i₂).symm
  · refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · have hx' := (mapK x).1 hx
      rw [hker] at hx'
      obtain ⟨z, hz⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1 hx'
      set y : Fin (r * d) → LaurentRing n := fun x =>
        cosetCoordinates l hl (z (ν x).1).unop (ν x).2 with hy
      have e : x = ∑ i, (op (y i) : (OrientedGroupRing w)ᵐᵒᵖ) •
          sphereImage ((f' i).comp (coreSphere t)) := by
        refine Ψinj ?_
        rw [total y _ (fun i => sphereImage ((f i).comp (coreSphere t)))
          (fun i u => by rw [f'μ]; exact core i u),← hz]
        refine Finset.sum_congr rfl fun i _ => ?_
        have c : (fun u => y (μ i u)) = cosetCoordinates l hl (z i).unop :=
          funext fun u => by simp only [hy,νμ]
        rw [c,cosetCombine_coordinates,MulOpposite.op_unop]
      rw [e]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    · rintro _ ⟨x, rfl⟩
      refine (mapK _).2 ?_
      change (inducedMap ℤ Ψ).homologyMap t
        (sphereImage ((liftTube hl h (f (ν x).1) (ν x).2).comp (coreSphere t))) ∈ _
      rw [core]
      refine Submodule.smul_mem _ _ ?_
      rw [hker]
      exact Submodule.subset_span (mem_range_self _)
  · have union : coreUnion f' = pr ⁻¹' coreUnion f := by
      ext q
      constructor
      · intro hq
        obtain ⟨x, z, rfl⟩ := mem_iUnion.1 hq
        refine mem_iUnion.2 ⟨(ν x).1, z, ?_⟩
        exact (pr_liftTube hl h _ _ _).symm
      · intro hq
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 hq
        obtain ⟨u, hu⟩ := liftTube_covers hl h (f i) (z, 0) q hz.symm
        refine mem_iUnion.2 ⟨μ i u, z, ?_⟩
        change (f' (μ i u) (z, 0)).1.1 = q
        rw [f'μ]
        exact hu
    have mem : ∀ q, q ∈ (coreUnion f')ᶜ ↔ pr q ∈ (coreUnion f)ᶜ := fun q => by
      rw [union]
      rfl
    let inc : C(Cover (targetCover j n) (coreComplementMap f'), Cover (targetCover j n) φ') :=
      ⟨fun c => ⟨(c.1.1.1, c.1.2), c.2⟩, Continuous.subtype_mk
        ((continuous_subtype_val.comp (Cover.base (targetCover j n) (coreComplementMap f')).continuous).prodMk
          (Cover.map (targetCover j n) (coreComplementMap f')).continuous) _⟩
    let inc₀ : C(Cover (targetCover j n) (coreComplementMap f), Cover (targetCover j n) φ) :=
      ⟨fun c => ⟨(c.1.1.1, c.1.2), c.2⟩, Continuous.subtype_mk
        ((continuous_subtype_val.comp (Cover.base (targetCover j n) (coreComplementMap f)).continuous).prodMk
          (Cover.map (targetCover j n) (coreComplementMap f)).continuous) _⟩
    have down : ∀ c : Cover (targetCover j n) (coreComplementMap f'), (Φ (inc c)).1.1 ∈ (coreUnion f)ᶜ := fun c =>
      (mem _).1 c.1.1.2
    have up : ∀ c : Cover (targetCover j n) (coreComplementMap f), (Φ.symm (inc₀ c)).1.1 ∈ (coreUnion f')ᶜ :=
      fun c => by
        refine (mem _).2 ?_
        have e : pr (Φ.symm (inc₀ c)).1.1 = c.1.1.1 :=
          congrArg (fun c : Cover (targetCover j n) φ => c.1.1) (Φ.apply_symm_apply (inc₀ c))
        rw [e]
        exact c.1.1.2
    let Φc : Cover (targetCover j n) (coreComplementMap f') ≃ₜ Cover (targetCover j n) (coreComplementMap f) :=
      { toFun := fun c => ⟨(⟨(Φ (inc c)).1.1, down c⟩, (Φ (inc c)).1.2), (Φ (inc c)).2⟩
        invFun := fun c => ⟨(⟨(Φ.symm (inc₀ c)).1.1, up c⟩, (Φ.symm (inc₀ c)).1.2),
          (Φ.symm (inc₀ c)).2⟩
        left_inv := fun c => by
          have e : inc₀ ⟨(⟨(Φ (inc c)).1.1, down c⟩, (Φ (inc c)).1.2), (Φ (inc c)).2⟩ =
              Φ (inc c) := rfl
          have e' := Φ.symm_apply_apply (inc c)
          refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
          · change (Φ.symm (inc₀ _)).1.1 = c.1.1.1
            rw [e,e']
            rfl
          · change (Φ.symm (inc₀ _)).1.2 = c.1.2
            rw [e,e']
            rfl
        right_inv := fun c => by
          have e : inc ⟨(⟨(Φ.symm (inc₀ c)).1.1, up c⟩, (Φ.symm (inc₀ c)).1.2),
              (Φ.symm (inc₀ c)).2⟩ = Φ.symm (inc₀ c) := rfl
          have e' := Φ.apply_symm_apply (inc₀ c)
          refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
          · change (Φ (inc _)).1.1 = c.1.1.1
            rw [e,e']
            rfl
          · change (Φ (inc _)).1.2 = c.1.2
            rw [e,e']
            rfl
        continuous_toFun := Continuous.subtype_mk
          ((Continuous.subtype_mk ((Cover.base (targetCover j n) φ).continuous.comp
              (Φ.continuous.comp inc.continuous)) _).prodMk
            ((Cover.map (targetCover j n) φ).continuous.comp
              (Φ.continuous.comp inc.continuous))) _
        continuous_invFun := Continuous.subtype_mk
          ((Continuous.subtype_mk ((Cover.base (targetCover j n) φ').continuous.comp
              (Φ.symm.continuous.comp inc₀.continuous)) _).prodMk
            ((Cover.map (targetCover j n) φ').continuous.comp
              (Φ.symm.continuous.comp inc₀.continuous))) _ }
    set Ψc : C(Cover (targetCover j n) (coreComplementMap f'), Cover (targetCover j n) (coreComplementMap f)) :=
      (Φc : C(Cover (targetCover j n) (coreComplementMap f'), Cover (targetCover j n) (coreComplementMap f))) with hΨc
    have Ψcsmul : ∀ (g : FreeAbelian n) c, Ψc (g • c) = latticeScale l g • Ψc c := by
      intro g c
      have e : Φ (inc (g • c)) = latticeScale l g • Φ (inc c) :=
        coverSpaceEquiv_smul h hl g (inc c)
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact (congrArg (fun d : Cover (targetCover j n) φ => d.1.1) e :)
      · exact (congrArg (fun d : Cover (targetCover j n) φ => d.1.2) e :)
    have Ψcinj : Injective ((inducedMap ℤ Ψc).homologyMap t) := by
      refine LeftInverse.injective (g := (inducedMap ℤ (Φc.symm :
        C(Cover (targetCover j n) (coreComplementMap f), Cover (targetCover j n) (coreComplementMap f')))).homologyMap t) fun x => ?_
      exact homologyMap_homeomorph_symm Φc t x
    have totalc : ∀ (y : Fin (r * d) → LaurentRing n)
        (g' : Fin (r * d) → Homology ℤ (Cover (targetCover j n) (coreComplementMap f')) t)
        (g : Fin r → Homology ℤ (Cover (targetCover j n) (coreComplementMap f)) t),
        (∀ i u, (inducedMap ℤ Ψc).homologyMap t (g' (μ i u)) =
          (op (monomial (cosetElement u) 1 : LaurentRing n) : (OrientedGroupRing w)ᵐᵒᵖ) • g i) →
        (inducedMap ℤ Ψc).homologyMap t (∑ x, (op (y x) : (OrientedGroupRing w)ᵐᵒᵖ) • g' x) =
          ∑ i, (op (cosetCombine l fun u => y (μ i u)) : (OrientedGroupRing w)ᵐᵒᵖ) • g i := by
      intro y g' g hg
      rw [map_sum,sumμ]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold cosetCombine
      rw [Finset.op_sum,Finset.sum_smul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [scaleRing_smul_homology Ψc Ψcsmul,hg,← mul_smul,← op_mul]
    set lift : (Fin r → C(HandleSphere (t + 1), Cover (targetCover j n) (coreComplementMap f))) →
        Fin (r * d) → C(HandleSphere (t + 1), Cover (targetCover j n) (coreComplementMap f')) := fun g x =>
      (Φc.symm : C(Cover (targetCover j n) (coreComplementMap f), Cover (targetCover j n) (coreComplementMap f'))).comp
        ((LefschetzDuality.translate (FreeAbelian n) (cosetElement (ν x).2)⁻¹).comp (g (ν x).1))
      with hlift
    have lies : ∀ (cc : C(HandleSphere (t + 1),
          HandleSphere (t + 1) × EuclideanSpace ℝ (Fin (t + 1))))
        (g : Fin r → C(HandleSphere (t + 1), Cover (targetCover j n) (coreComplementMap f))),
        (∀ i, LiesOver f i cc (g i)) → ∀ x, LiesOver f' x cc (lift g x) := by
      intro cc g hg x z
      have e : inc₀ ((cosetElement (ν x).2)⁻¹ • g (ν x).1 z) =
          (cosetElement (ν x).2)⁻¹ • f (ν x).1 (cc z) := by
        refine Subtype.ext (Prod.ext (hg (ν x).1 z).1 ?_)
        exact congrArg ((cosetElement (ν x).2)⁻¹ • ·) (hg (ν x).1 z).2
      constructor
      · change (Φ.symm (inc₀ _)).1.1 = (Φ.symm _).1.1
        exact congrArg (fun d : Cover (targetCover j n) φ => (Φ.symm d).1.1) e
      · change (Φ.symm (inc₀ _)).1.2 = (Φ.symm _).1.2
        exact congrArg (fun d : Cover (targetCover j n) φ => (Φ.symm d).1.2) e
    have image : ∀ (g : Fin r → C(HandleSphere (t + 1), Cover (targetCover j n) (coreComplementMap f))) i u,
        (inducedMap ℤ Ψc).homologyMap t (sphereImage (lift g (μ i u))) =
          (op (monomial (cosetElement u) 1 : LaurentRing n) : (OrientedGroupRing w)ᵐᵒᵖ) •
            (sphereImage (g i) : Homology ℤ (Cover (targetCover j n) (coreComplementMap f)) t) := by
      intro g i u
      rw [monomial_smul_homology,one_smul]
      change (inducedMap ℤ Ψc).homologyMap t
          ((inducedMap ℤ (lift g (μ i u))).homologyMap t (sphereClass t)) =
        (inducedMap ℤ (LefschetzDuality.translate (FreeAbelian n)
          (cosetElement u)⁻¹)).homologyMap t ((inducedMap ℤ (g i)).homologyMap t (sphereClass t))
      rw [homologyMap_comp_apply,homologyMap_comp_apply]
      have c : Ψc.comp (lift g (μ i u)) =
          (LefschetzDuality.translate (FreeAbelian n) (cosetElement u)⁻¹).comp (g i) := by
        refine ContinuousMap.ext fun z => ?_
        refine (Φc.apply_symm_apply _).trans ?_
        change (cosetElement (ν (μ i u)).2)⁻¹ • g (ν (μ i u)).1 z = (cosetElement u)⁻¹ • g i z
        rw [νμ]
      rw [c]
    refine ⟨lift m, lift p, lies _ m hm, lies _ p hp, fun x => ?_⟩
    set z : Fin r ⊕ Fin r → LaurentRing n :=
      Sum.elim (fun i => cosetCombine l fun u => x (.inl (μ i u)))
        (fun i => cosetCombine l fun u => x (.inr (μ i u))) with hz
    have image_sum : (inducedMap ℤ Ψc).homologyMap t
          ((∑ i, (op (x (.inl i)) : (OrientedGroupRing w)ᵐᵒᵖ) •
              (sphereImage (lift m i) : Homology ℤ (Cover (targetCover j n) (coreComplementMap f')) t)) +
            ∑ i, (op (x (.inr i)) : (OrientedGroupRing w)ᵐᵒᵖ) •
              (sphereImage (lift p i) : Homology ℤ (Cover (targetCover j n) (coreComplementMap f')) t)) =
        (∑ i, (op (z (.inl i)) : (OrientedGroupRing w)ᵐᵒᵖ) •
            (sphereImage (m i) : Homology ℤ (Cover (targetCover j n) (coreComplementMap f)) t)) +
          ∑ i, (op (z (.inr i)) : (OrientedGroupRing w)ᵐᵒᵖ) •
            (sphereImage (p i) : Homology ℤ (Cover (targetCover j n) (coreComplementMap f)) t) := by
      rw [map_add,totalc (fun i => x (.inl i)) _ (fun i => sphereImage (m i)) (image m),
        totalc (fun i => x (.inr i)) _ (fun i => sphereImage (p i)) (image p)]
      rfl
    have zero : (∀ v : Homology ℤ (Cover (targetCover j n) (coreComplementMap f')) t,
        v = 0 ↔ (inducedMap ℤ Ψc).homologyMap t v = 0) := fun v =>
      ⟨fun hv => by rw [hv,map_zero], fun hv => Ψcinj (hv.trans (map_zero _).symm)⟩
    rw [zero,image_sum,hrel z]
    exact exists_coset_preimage hl a x z (fun i u => by
      rw [hz,Sum.elim_inl,cosetCoordinates_combine]) (fun i u => by
      rw [hz,Sum.elim_inr,cosetCoordinates_combine])

end Tubes

end Novikov.WallSurgery.Tori
