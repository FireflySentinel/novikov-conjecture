module

public import Novikov.GroupRingCapNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite Representation HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {S T : SSet.{u}} {A : SimplicialGroupAction G S} {f : S ⟶ T}
    (P : FreeSimplicialOrbit A f)

theorem groupRingCapMap_sub (p q n : ℕ) (hn : p+q=n) (z z' : freeSimplicialChain T n) :
    groupRingCapMap P p q n hn (z-z') = groupRingCapMap P p q n hn z - groupRingCapMap P p q n hn z' := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  change groupRingCap P p q n hn φ (z-z') = groupRingCap P p q n hn φ z - groupRingCap P p q n hn φ z'
  exact map_sub _ _ _

theorem groupRingCapMap_boundary_eq (p q : ℕ) (w : freeSimplicialChain T (p+q+1)) :
    groupRingCapMap P p q (p+q) rfl (freeSimplicialBoundary T (p+q) w) =
      groupRingDualCoboundary A p ≫ groupRingCapMap P (p+1) q (p+q+1) (by omega) w +
        (-1:ℚ)^p • (groupRingCapMap P p (q+1) (p+q+1) (by omega) w ≫ equivariantChainBoundary A q) := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  exact groupRingCap_boundary P p q φ w

def groupRingCapBoundaryHom (n : ℕ) (w : freeSimplicialChain T (n+1)) (i j : ℤ) :
    (groupRingCapSource A).X i ⟶ (groupRingCapTarget A n).X j :=
  if h : (0 ≤ i ∧ j ≤ (n:ℤ) ∧ j+1=i) then
    let p := i.toNat
    let q := ((n:ℤ)-j).toNat
    have hp : (ComplexShape.embeddingUpIntGE 0).f p=i := by
      change (0:ℤ)+p=i
      rw [zero_add,Int.toNat_of_nonneg h.1]
    have hq : (ComplexShape.embeddingUpIntLE n).f q=j := by
      change (n:ℤ)-q=j
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr h.2.1)]
      ring
    have hn : p+q=n+1 := by
      have hp' : (p:ℤ)=i := Int.toNat_of_nonneg h.1
      have hq' : (q:ℤ)=(n:ℤ)-j := Int.toNat_of_nonneg (sub_nonneg.mpr h.2.1)
      have := h.2.2
      omega
    ((signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0) hp).hom ≫
      ((-1:ℚ)^p • groupRingCapMap P p q (n+1) hn w) ≫
      ((equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE n) hq).inv
  else 0

theorem groupRingCapBoundaryHom_nat (p q n : ℕ) (j : ℤ) (hj : j+1=(p:ℤ)) (h : p+q=n+1)
    (w : freeSimplicialChain T (n+1)) :
    groupRingCapBoundaryHom P n w p j =
      ((signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).hom ≫
      ((-1:ℚ)^p • groupRingCapMap P p q (n+1) h w) ≫
      ((equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=j by
          change (n:ℤ)-q=j
          omega)).inv := by
  unfold groupRingCapBoundaryHom
  rw [dite_eq_left (show (0:ℤ) ≤ p ∧ j ≤ (n:ℤ) ∧ j+1=(p:ℤ) by omega)]
  have hq : ((n:ℤ)-j).toNat=q := by omega
  subst q
  rfl

theorem conjugatedHomotopyEquation {C : Type*} [Category C] [Preadditive C]
    {X X' Y Y' Z Z' W W' : C} (ix : X' ≅ X) (iy : Y' ≅ Y) (iz : Z' ≅ Z) (iw : W' ≅ W)
    (f g : X ⟶ W) (δ : X ⟶ Y) (t : Y ⟶ W) (s : X ⟶ Z) (d : Z ⟶ W)
    (h : f=δ≫t+s≫d+g) :
    ix.hom ≫ f ≫ iw.inv =
      (ix.hom ≫ δ ≫ iy.inv) ≫ (iy.hom ≫ t ≫ iw.inv) +
      (ix.hom ≫ s ≫ iz.inv) ≫ (iz.hom ≫ d ≫ iw.inv) + ix.hom ≫ g ≫ iw.inv := by
  rw [h]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Preadditive.add_comp,Preadditive.comp_add]

theorem groupRingCapBoundaryHom_comm_nat (p q : ℕ) (w : freeSimplicialChain T (p+q+1))
    (z z' : freeSimplicialChain T (p+q))
    (hw : freeSimplicialBoundary T (p+q) w=z-z') :
    groupRingCapComponent P (p+q) z p =
      (groupRingCapSource A).d p ((p+1:ℕ):ℤ) ≫ groupRingCapBoundaryHom P (p+q) w ((p+1:ℕ):ℤ) p +
      groupRingCapBoundaryHom P (p+q) w p ((p:ℤ)-1) ≫ (groupRingCapTarget A (p+q)).d ((p:ℤ)-1) p +
      groupRingCapComponent P (p+q) z' p := by
  have ha : (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) := by simp [ComplexShape.embeddingUpIntGE]
  have hb : (ComplexShape.embeddingUpIntGE 0).f (p+1)=((p+1:ℕ):ℤ) := by simp [ComplexShape.embeddingUpIntGE]
  have hc : (ComplexShape.embeddingUpIntLE (p+q : ℕ)).f (q+1)=(p:ℤ)-1 := by
    change ((p+q:ℕ):ℤ)-((q+1:ℕ):ℤ)=(p:ℤ)-1
    push_cast
    omega
  have hd : (ComplexShape.embeddingUpIntLE (p+q : ℕ)).f q=(p:ℤ) := by
    change ((p+q:ℕ):ℤ)-(q:ℤ)=p
    push_cast
    omega
  let ia := (signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0) ha
  let ib := (signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0) hb
  let ic := (equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE (p+q : ℕ)) hc
  let id := (equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE (p+q : ℕ)) hd
  rw [groupRingCapComponent_nat P p q (p+q) rfl,groupRingCapComponent_nat P p q (p+q) rfl,
    groupRingCapBoundaryHom_nat P (p+1) q (p+q) p (by omega) (by omega),
    groupRingCapBoundaryHom_nat P p (q+1) (p+q) ((p:ℤ)-1) (by omega) (by omega)]
  rw [HomologicalComplex.extend_d_eq _ _ ha hb,HomologicalComplex.extend_d_eq _ _ hc hd,
    signedGroupRingDualComplex_d,equivariantSimplicialComplex_d]
  let δ := groupRingDualCoboundary A p
  let B := groupRingCapMap P (p+1) q (p+q+1) (by omega) w
  let C := groupRingCapMap P p (q+1) (p+q+1) (by omega) w
  let d := equivariantChainBoundary A q
  have hs : ((-1:ℚ)^(p+1)) * (-1)^(p+1)=1 := by rw [←mul_pow]; norm_num
  have hfirst : ((-1:ℚ)^(p+1) • δ) ≫ ((-1:ℚ)^(p+1) • B) = δ ≫ B := by
    rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,smul_smul,hs,one_smul]
  have hsecond : ((-1:ℚ)^p • C) ≫ d = (-1:ℚ)^p • (C ≫ d) :=
    CategoryTheory.Linear.smul_comp _ _ _ _ _ _
  have he := groupRingCapMap_boundary_eq P p q w
  rw [hw,groupRingCapMap_sub] at he
  have he' : groupRingCapMap P p q (p+q) rfl z =
      ((-1:ℚ)^(p+1) • δ) ≫ ((-1:ℚ)^(p+1) • B) +
      ((-1:ℚ)^p • C) ≫ d + groupRingCapMap P p q (p+q) rfl z' := by
    rw [hfirst,hsecond]
    exact sub_eq_iff_eq_add.mp he
  exact conjugatedHomotopyEquation ia ib ic id _ _ _ _ _ _ he'

set_option backward.isDefEq.respectTransparency false in
def groupRingCapComplexMap_homotopy (n : ℕ) (z z' : freeSimplicialChain T n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z)=0)
    (hz' : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z')=0)
    (w : freeSimplicialChain T (n+1)) (hw : freeSimplicialBoundary T n w=z-z') :
    Homotopy (groupRingCapComplexMap P n z hz) (groupRingCapComplexMap P n z' hz') where
  hom := groupRingCapBoundaryHom P n w
  zero i j hij := by
    unfold groupRingCapBoundaryHom
    apply dite_eq_right
    intro h
    apply hij
    exact h.2.2
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) by simp),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i-1) i by change (i-1)+1=i; omega)]
    by_cases hi : (0:ℤ) ≤ i
    · by_cases hn : i ≤ (n:ℤ)
      · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hi
        obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (show 0≤(n:ℤ)-(p:ℤ) by omega)
        have he : n=p+q := by omega
        subst n
        exact groupRingCapBoundaryHom_comm_nat P p q w z z' hw
      · have h0 : IsZero ((groupRingCapTarget A n).X i) :=
          (equivariantSimplicialComplex A).isZero_extend_X (ComplexShape.embeddingUpIntLE n) i
            (fun q hq => by change (n:ℤ)-q=i at hq; omega)
        exact h0.eq_of_tgt _ _
    · have h0 : IsZero ((groupRingCapSource A).X i) :=
        (signedGroupRingDualComplex A).isZero_extend_X (ComplexShape.embeddingUpIntGE 0) i
          (fun p hp => by change (0:ℤ)+p=i at hp; omega)
      exact h0.eq_of_src _ _

end Novikov
