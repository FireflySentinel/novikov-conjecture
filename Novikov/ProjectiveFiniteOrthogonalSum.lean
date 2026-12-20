module

public import Novikov.ProjectiveCobordismGroups

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private theorem combineChainSplittings {X Y Z : ProjectiveChain (C:=C)}
    {e : X ⟶ Z} {f : Y ⟶ Z} {r : Z ⟶ X} {s : Z ⟶ Y}
    (hx : e ≫ r = 𝟙 X) (hy : f ≫ s = 𝟙 Y) (hxy : e ≫ s = 0) (hyx : f ≫ r = 0) :
    binaryChainDesc e f ≫ (r ≫ binaryChainInl X Y + s ≫ binaryChainInr X Y) = 𝟙 _ := by
  let p := binaryChainDesc e f ≫ (r ≫ binaryChainInl X Y + s ≫ binaryChainInr X Y)
  have hl : binaryChainInl X Y ≫ p = binaryChainInl X Y := by
    unfold p
    rw [← Category.assoc,binaryChainInl_desc,comp_add,← Category.assoc,hx,Category.id_comp,
      ← Category.assoc,hxy,zero_comp,add_zero]
  have hr : binaryChainInr X Y ≫ p = binaryChainInr X Y := by
    unfold p
    rw [← Category.assoc,binaryChainInr_desc,comp_add,← Category.assoc,hyx,zero_comp,
      ← Category.assoc,hy,Category.id_comp,zero_add]
  calc
    p = (𝟙 _) ≫ p := (Category.id_comp _).symm
    _ = 𝟙 _ := by
      rw [← binaryChain_total X Y,add_comp,Category.assoc,Category.assoc,hl,hr]

variable {ι : Type w} {n : ℤ} (P : ι → SymmetricPoincareComplex d n)
    (X : ProjectiveChain (C:=C)) (e : ∀ i, (P i).chain ⟶ X) (r : ∀ i, X ⟶ (P i).chain)

theorem finiteOrthogonalSum_exists
    (hs : ∀ i, e i ≫ r i = 𝟙 _) (hc : ∀ i k, i ≠ k → e i ≫ r k = 0) (S : Finset ι) :
    ∃ (Q : SymmetricPoincareComplex d n) (f : Q.chain ⟶ X) (g : X ⟶ Q.chain),
      f ≫ g = 𝟙 _ ∧ g ≫ f = ∑ i ∈ S, r i ≫ e i ∧
      quasiSymmetricPush d f n (quasiOfSymmetric d Q.structureData) =
        ∑ i ∈ S, quasiSymmetricPush d (e i) n (quasiOfSymmetric d (P i).structureData) ∧
      symmetricLClass d Q = ∑ i ∈ S, symmetricLClass d (P i) := by
  induction S using Finset.induction_on with
  | empty =>
    let Q := zeroSymmetricPoincareComplex d n
    have hQ : IsZero Q.chain := isZero_zero _
    refine ⟨Q,0,0,hQ.eq_of_src _ _,?_,?_,?_⟩
    · rw [zero_comp,Finset.sum_empty]
    · rw [quasiSymmetric_of_zero_chain d hQ n (quasiOfSymmetric d Q.structureData),map_zero,
        Finset.sum_empty]
    · rw [symmetricLClass_of_isZeroChain d Q hQ,Finset.sum_empty]
  | @insert i S hi ih =>
    obtain ⟨Q,f,g,hfg,hgf,hq,hQ⟩ := ih
    let u := binaryChainDesc (e i) f
    let v := r i ≫ binaryChainInl (P i).chain Q.chain + g ≫ binaryChainInr (P i).chain Q.chain
    have heg : e i ≫ g = 0 := by
      calc
        _ = e i ≫ (g ≫ f) ≫ g := by rw [Category.assoc g f g,hfg,Category.comp_id]
        _ = 0 := by
          rw [hgf,← Category.assoc,comp_sum,Finset.sum_eq_zero,zero_comp]
          intro k hk
          rw [← Category.assoc,hc i k (by rintro rfl; contradiction),zero_comp]
    have hfr : f ≫ r i = 0 := by
      calc
        _ = f ≫ (g ≫ f) ≫ r i := by rw [← Category.assoc f,← Category.assoc f,hfg,Category.id_comp]
        _ = 0 := by
          rw [hgf,sum_comp,Finset.sum_eq_zero,comp_zero]
          intro k hk
          rw [Category.assoc,hc k i (by rintro rfl; contradiction),comp_zero]
    refine ⟨orthogonalPoincareComplex d (P i) Q,u,v,combineChainSplittings (hs i) hfg heg hfr,?_,?_,?_⟩
    · change v ≫ u = _
      unfold v u
      rw [add_comp,Category.assoc,Category.assoc,binaryChainInl_desc,binaryChainInr_desc,hgf,
        Finset.sum_insert hi]
    · change quasiSymmetricPush d u n
        (quasiSymmetricPush d (binaryChainInl (P i).chain Q.chain) n (quasiOfSymmetric d (P i).structureData) +
         quasiSymmetricPush d (binaryChainInr (P i).chain Q.chain) n (quasiOfSymmetric d Q.structureData)) = _
      unfold u
      rw [map_add,← quasiSymmetricPush_comp,← quasiSymmetricPush_comp,binaryChainInl_desc,
        binaryChainInr_desc,hq,Finset.sum_insert hi]
    · rw [orthogonalPoincareComplex_class,hQ,Finset.sum_insert hi]
