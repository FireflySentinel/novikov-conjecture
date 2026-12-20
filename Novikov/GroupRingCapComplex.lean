module

public import Novikov.GroupRingDualComplex
public import Novikov.GroupRingCapFinite
public import Mathlib.Algebra.Homology.Embedding.Extend

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite Representation
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G] {S T : SSet.{u}} {A : SimplicialGroupAction G S} {f : S ⟶ T}
    (P : FreeSimplicialOrbit A f)

def signedGroupRingDualComplex (A : SimplicialGroupAction G S) : CochainComplex (Rep.{u} ℚ G) ℕ :=
  CochainComplex.of (fun p => Rep.of (groupRingDualAction A p))
    (fun p => (-1 : ℚ)^(p+1) • groupRingDualCoboundary A p) (by
    intro p
    rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul]
    have h : groupRingDualCoboundary A p ≫ groupRingDualCoboundary A (p+1) = 0 := by
      apply Rep.hom_ext
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro φ
      change groupRingCoboundary A (p+1) (groupRingCoboundary A p φ)=0
      exact groupRingCoboundary_sq A p φ
    rw [h,smul_zero,smul_zero])

theorem signedGroupRingDualComplex_d (A : SimplicialGroupAction G S) (p : ℕ) :
    (signedGroupRingDualComplex A).d p (p+1) =
      (-1:ℚ)^(p+1) • groupRingDualCoboundary A p := by
  simp [signedGroupRingDualComplex]

theorem groupRingCapMap_comm (p q : ℕ) (z : freeSimplicialChain T (p+q+1))
    (hz : freeSimplicialBoundary T (p+q) z=0) :
    groupRingCapMap P p (q+1) (p+q+1) (by omega) z ≫ equivariantChainBoundary A q =
      ((-1:ℚ)^(p+1) • groupRingDualCoboundary A p) ≫
        groupRingCapMap P (p+1) q (p+q+1) (by omega) z := by
  have h := groupRingCapMap_cycle P p q z hz
  have hh := eq_neg_of_add_eq_zero_left h
  have hs : ((-1:ℚ)^p)*(-1)^p=1 := by
    rw [← mul_pow]
    norm_num
  rw [CategoryTheory.Linear.smul_comp,pow_succ,mul_smul,neg_one_smul,hh,neg_neg,smul_smul,hs,one_smul]

abbrev groupRingCapSource (A : SimplicialGroupAction G S) : CochainComplex (Rep.{u} ℚ G) ℤ :=
  (signedGroupRingDualComplex A).extend (ComplexShape.embeddingUpIntGE 0)

abbrev groupRingCapTarget (A : SimplicialGroupAction G S) (n : ℕ) : CochainComplex (Rep.{u} ℚ G) ℤ :=
  (equivariantSimplicialComplex A).extend (ComplexShape.embeddingUpIntLE n)

def groupRingCapComponent (n : ℕ) (z : freeSimplicialChain T n) (i : ℤ) :
    (groupRingCapSource A).X i ⟶ (groupRingCapTarget A n).X i :=
  if h : (0 ≤ i ∧ i ≤ n) then
    let p := i.toNat
    let q := (n-i).toNat
    have hp : (ComplexShape.embeddingUpIntGE 0).f p=i := by
      change (0:ℤ)+p=i
      rw [zero_add,Int.toNat_of_nonneg h.1]
    have hq : (ComplexShape.embeddingUpIntLE n).f q=i := by
      change (n:ℤ)-q=i
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr h.2)]
      ring
    have hn : p+q=n := by
      have hp' : (p:ℤ)=i := Int.toNat_of_nonneg h.1
      have hq' : (q:ℤ)=n-i := Int.toNat_of_nonneg (sub_nonneg.mpr h.2)
      omega
    ((signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0) hp).hom ≫
      groupRingCapMap P p q n hn z ≫
      ((equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE n) hq).inv
  else 0

theorem groupRingCapComponent_nat (p q n : ℕ) (h : p+q=n) (z : freeSimplicialChain T n) :
    groupRingCapComponent P n z p =
      ((signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).hom ≫
      groupRingCapMap P p q n h z ≫
      ((equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) by
          change (n:ℤ)-q=p
          omega)).inv := by
  unfold groupRingCapComponent
  rw [dite_eq_left (show (0:ℤ) ≤ p ∧ (p:ℤ) ≤ n by omega)]
  have hq : ((n:ℤ)-(p:ℤ)).toNat=q := by omega
  subst q
  rfl

theorem conjugatedChainSquare {J : Type*} [Category J]
    {a b c d a' b' c' d' : J} (ia : a' ≅ a) (ib : b' ≅ b) (ic : c' ≅ c) (id : d' ≅ d)
    (f : a ⟶ b) (g : a ⟶ c) (h : b ⟶ d) (k : c ⟶ d) (he : f ≫ h = g ≫ k) :
    (ia.hom ≫ f ≫ ib.inv) ≫ (ib.hom ≫ h ≫ id.inv) =
      (ia.hom ≫ g ≫ ic.inv) ≫ (ic.hom ≫ k ≫ id.inv) := by
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc f h,he,Category.assoc]

theorem groupRingCapComponent_comm_nat (p q : ℕ) (z : freeSimplicialChain T (p+q+1))
    (hz : freeSimplicialBoundary T (p+q) z=0) :
    groupRingCapComponent P (p+q+1) z (p:ℤ) ≫ (groupRingCapTarget A (p+q+1)).d (p:ℤ) ((p+1:ℕ):ℤ) =
      (groupRingCapSource A).d (p:ℤ) ((p+1:ℕ):ℤ) ≫ groupRingCapComponent P (p+q+1) z ((p+1:ℕ):ℤ) := by
  rw [groupRingCapComponent_nat P p (q+1) _ (by omega),
    groupRingCapComponent_nat P (p+1) q _ (by omega)]
  have hp0 : (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) := by simp [ComplexShape.embeddingUpIntGE]
  have hp1 : (ComplexShape.embeddingUpIntGE 0).f (p+1)=((p+1:ℕ):ℤ) := by simp [ComplexShape.embeddingUpIntGE]
  have hq0 : (ComplexShape.embeddingUpIntLE (p+q+1 : ℕ)).f (q+1)=p := by
    change ((p+q+1:ℕ):ℤ)-((q+1:ℕ):ℤ)=(p:ℤ)
    push_cast
    omega
  have hq1 : (ComplexShape.embeddingUpIntLE (p+q+1 : ℕ)).f q=(p+1:ℕ) := by
    change ((p+q+1:ℕ):ℤ)-(q:ℤ)=((p+1:ℕ):ℤ)
    push_cast
    omega
  rw [HomologicalComplex.extend_d_eq _ _ hq0 hq1,HomologicalComplex.extend_d_eq _ _ hp0 hp1]
  rw [equivariantSimplicialComplex_d,signedGroupRingDualComplex_d]
  exact conjugatedChainSquare
    ((signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0) hp0)
    ((equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE (p+q+1 : ℕ)) hq0)
    ((signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0) hp1)
    ((equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE (p+q+1:ℕ)) hq1)
    _ _ _ _ (groupRingCapMap_comm P p q z hz)


theorem groupRingCapComponent_comm (n : ℕ) (z : freeSimplicialChain T n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z)=0)
    (i j : ℤ) (hij : j=i+1) :
    groupRingCapComponent P n z i ≫ (groupRingCapTarget A n).d i j =
      (groupRingCapSource A).d i j ≫ groupRingCapComponent P n z j := by
  by_cases hi : i<0
  · have h0 : IsZero ((groupRingCapSource A).X i) :=
      (signedGroupRingDualComplex A).isZero_extend_X (ComplexShape.embeddingUpIntGE 0) i
        (fun p hp => by change (0:ℤ)+p=i at hp; omega)
    exact h0.eq_of_src _ _
  by_cases hj : (n:ℤ)<j
  · have h0 : IsZero ((groupRingCapTarget A n).X j) :=
      (equivariantSimplicialComplex A).isZero_extend_X (ComplexShape.embeddingUpIntLE n) j
        (fun q hq => by change (n:ℤ)-q=j at hq; omega)
    exact h0.eq_of_tgt _ _
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  have hj' : j=(p+1:ℕ) := by omega
  subst j
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (show 0≤(n:ℤ)-(p+1:ℕ) by omega)
  have he : n=p+q+1 := by omega
  subst n
  exact groupRingCapComponent_comm_nat P p q z (hz (p+q) rfl)

def groupRingCapComplexMap (n : ℕ) (z : freeSimplicialChain T n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z)=0) :
    groupRingCapSource A ⟶ groupRingCapTarget A n where
  f := groupRingCapComponent P n z
  comm' i j hij := groupRingCapComponent_comm P n z hz i j (by simpa [eq_comm] using hij)

end Novikov
