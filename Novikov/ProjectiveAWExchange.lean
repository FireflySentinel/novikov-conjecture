module

public import Novikov.SymmetricSignature
public import Novikov.OrbitAlexanderWhitneyHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents CategoryTheory.Preadditive Opposite Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

universe u v w

variable {G : Type u} [Group G] {S T : SSet.{u}} (A : SimplicialGroupAction G S)
    {C : Type w} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    (d : AdditiveAdjoint C) {X : ProjectiveChain (C:=C)} (L : EquivariantProjectiveChainMap A d X)

def orbitFamilyPairingComponent (r : ℕ) (z : pairOrbitTotal A r) (t : GradingIndex (r:ℤ)) :
    projectiveDualObj d (X.X t.val.1) ⟶ X.X t.val.2 :=
  if hp : 0≤t.val.1 then
    if hq : 0≤t.val.2 then by
      let p := t.val.1.toNat
      let q := t.val.2.toNat
      have ep : (p:ℤ)=t.val.1 := Int.toNat_of_nonneg hp
      have eq : (q:ℤ)=t.val.2 := Int.toNat_of_nonneg hq
      have h : p+q=r := by have _ht:=t.property; omega
      exact cast (by rw [ep,eq]) (diagonalOrbitToPairing A d L p q (z p q ⟨h⟩))
    else 0
  else 0

@[simp] theorem orbitFamilyPairingComponent_nat (p q r : ℕ) (h : p+q=r) (z : pairOrbitTotal A r) :
    orbitFamilyPairingComponent A d L r z ⟨(p,q),by change (p:ℤ)+q=r; exact_mod_cast h⟩ =
      diagonalOrbitToPairing A d L p q (z p q ⟨h⟩) := by
  unfold orbitFamilyPairingComponent
  rw [dite_eq_left (Int.natCast_nonneg _),dite_eq_left (Int.natCast_nonneg _)]
  rfl

theorem orbitFamilyPairingComponent_neg_left (r : ℕ) (z : pairOrbitTotal A r)
    (t : GradingIndex (r:ℤ)) (h : t.val.1<0) : orbitFamilyPairingComponent A d L r z t=0 := by
  rw [orbitFamilyPairingComponent,dite_eq_right (not_le.mpr h)]

theorem orbitFamilyPairingComponent_neg_right (r : ℕ) (z : pairOrbitTotal A r)
    (t : GradingIndex (r:ℤ)) (h : t.val.2<0) : orbitFamilyPairingComponent A d L r z t=0 := by
  unfold orbitFamilyPairingComponent
  split <;> simp [not_le.mpr h]

def orbitFamilyPairing (r : ℕ) : pairOrbitTotal A r →+ GradedPairing d X r where
  toFun:=orbitFamilyPairingComponent A d L r
  map_zero' := by
    funext t
    obtain ⟨⟨i,j⟩,h⟩ := t
    by_cases hi : i<0
    · exact orbitFamilyPairingComponent_neg_left _ _ _ _ _ _ hi
    by_cases hj : j<0
    · exact orbitFamilyPairingComponent_neg_right _ _ _ _ _ _ hj
    obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
    rw [orbitFamilyPairingComponent_nat A d L p q r (by omega)]
    exact map_zero _
  map_add' a b := by
    funext t
    change orbitFamilyPairingComponent A d L r (a+b) t=
      orbitFamilyPairingComponent A d L r a t+orbitFamilyPairingComponent A d L r b t
    obtain ⟨⟨i,j⟩,h⟩ := t
    by_cases hi : i<0
    · rw [orbitFamilyPairingComponent_neg_left _ _ _ _ _ _ hi,
        orbitFamilyPairingComponent_neg_left _ _ _ _ _ _ hi,orbitFamilyPairingComponent_neg_left _ _ _ _ _ _ hi,add_zero]
    by_cases hj : j<0
    · rw [orbitFamilyPairingComponent_neg_right _ _ _ _ _ _ hj,
        orbitFamilyPairingComponent_neg_right _ _ _ _ _ _ hj,orbitFamilyPairingComponent_neg_right _ _ _ _ _ _ hj,add_zero]
    obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
    rw [orbitFamilyPairingComponent_nat A d L p q r (by omega),
      orbitFamilyPairingComponent_nat A d L p q r (by omega),orbitFamilyPairingComponent_nat A d L p q r (by omega)]
    exact map_add _ _ _

theorem orbitFamilyPairing_boundary_nat (p q r : ℕ) (h : p+q=r) (z : pairOrbitTotal A (r+1)) :
    d.projectiveAdjoint (X.d (p+1:ℕ) p) ≫ orbitFamilyPairingComponent A d L (r+1) z
      ⟨(↑(p+1),↑q),by push_cast; omega⟩ + orientationSign (p:ℤ) •
    (orbitFamilyPairingComponent A d L (r+1) z ⟨(↑p,↑(q+1)),by push_cast; omega⟩ ≫ X.d (q+1:ℕ) q) =
    orbitFamilyPairingComponent A d L r (pairOrbitTotalBoundary A r z) ⟨(↑p,↑q),by omega⟩ := by
  rw [orbitFamilyPairingComponent_nat A d L (p+1) q _ (by omega),
      orbitFamilyPairingComponent_nat A d L p (q+1) _ (by omega),
      orbitFamilyPairingComponent_nat A d L p q r h,←diagonalOrbitToPairing_leftBoundary,←diagonalOrbitToPairing_rightBoundary]
  change _ = diagonalOrbitToPairing A d L p q
    (diagonalOrbitLeftBoundary A p q (z (p+1) q ⟨by omega⟩) +
      (-1:ℚ)^p • diagonalOrbitRightBoundary A p q (z p (q+1) ⟨by omega⟩))
  rw [map_add,map_smul]
  have hs : (orientationSign (p:ℤ):ℚ)=(-1:ℚ)^p := by
    rcases Nat.even_or_odd p with h|h
    · simp [orientationSign,h,h.neg_one_pow]
    · simp [orientationSign,Nat.not_even_iff_odd.mpr h,h.neg_one_pow]
  rw [←hs,Int.cast_smul_eq_zsmul]

theorem orbitFamilyPairing_leftD_negative (r : ℕ) (z : pairOrbitTotal A r) (i j : ℤ)
    (hi : i<0) (h : i+1+j=r) :
    projectiveAdjoint d (X.d (i+1) i) ≫ orbitFamilyPairingComponent A d L r z ⟨(i+1,j),h⟩=0 := by
  by_cases hz : i+1<0
  · rw [orbitFamilyPairingComponent_neg_left A d L r z _ hz,comp_zero]
  · have hi' : i= -1 := by omega
    subst i
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0≤j by omega)
    change projectiveAdjoint d (X.d 0 (-1)) ≫ orbitFamilyPairingComponent A d L r z
      ⟨(↑(0:ℕ),↑q),by omega⟩=0
    rw [orbitFamilyPairingComponent_nat A d L 0 q r (by omega)]
    exact diagonalOrbitToPairing_leftZero A d L q _

theorem orbitFamilyPairing_rightD_negative (r : ℕ) (z : pairOrbitTotal A r) (i j : ℤ)
    (hj : j<0) (h : i+(j+1)=r) :
    orbitFamilyPairingComponent A d L r z ⟨(i,j+1),h⟩ ≫ X.d (j+1) j=0 := by
  by_cases hz : j+1<0
  · rw [orbitFamilyPairingComponent_neg_right A d L r z _ hz,zero_comp]
  · have hj' : j= -1 := by omega
    subst j
    obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    change orbitFamilyPairingComponent A d L r z ⟨(↑p,↑(0:ℕ)),by omega⟩ ≫ X.d 0 (-1)=0
    rw [orbitFamilyPairingComponent_nat A d L p 0 r (by omega)]
    exact diagonalOrbitToPairing_rightZero A d L p _

theorem orbitFamilyPairing_boundary (r : ℕ) (z : pairOrbitTotal A (r+1)) (t : GradingIndex (r:ℤ)) :
    pairingBoundary d X (↑(r+1)) (orbitFamilyPairing A d L (r+1) z) ⟨t.val,by have _ht:=t.property; omega⟩ =
      orbitFamilyPairing A d L r (pairOrbitTotalBoundary A r z) t := by
  obtain ⟨⟨i,j⟩,ht⟩ := t
  change i+j=(r:ℤ) at ht
  change projectiveAdjoint d (X.d (i+1) i) ≫ orbitFamilyPairingComponent A d L (r+1) z
    ⟨(i+1,j),by omega⟩ + orientationSign i •
      (orbitFamilyPairingComponent A d L (r+1) z ⟨(i,j+1),by omega⟩ ≫ X.d (j+1) j) =
    orbitFamilyPairingComponent A d L r (pairOrbitTotalBoundary A r z) ⟨(i,j),ht⟩
  by_cases hi : i<0
  · rw [orbitFamilyPairing_leftD_negative A d L _ _ _ _ hi,
      orbitFamilyPairingComponent_neg_left A d L _ _ _ hi,zero_comp,smul_zero,add_zero,
      orbitFamilyPairingComponent_neg_left A d L _ _ _ hi]
  by_cases hj : j<0
  · rw [orbitFamilyPairing_rightD_negative A d L _ _ _ _ hj,
      orbitFamilyPairingComponent_neg_right A d L _ _ _ hj,comp_zero,smul_zero,add_zero,
      orbitFamilyPairingComponent_neg_right A d L _ _ _ hj]
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  push_cast
  exact orbitFamilyPairing_boundary_nat A d L p q r (by omega) z

variable {f : S ⟶ T} (P : FreeSimplicialOrbit A f)

theorem orbitFamilyPairing_aw (r : ℕ) (z : freeSimplicialChain T r) :
    orbitFamilyPairing A d L r (orbitAlexanderWhitneyTotal P r z)=projectiveDiagonal A d L P r z := rfl

theorem pairingTranspose_rat {P₀ Q₀ : Karoubi C} (r : ℚ) (f : projectiveDualObj d P₀ ⟶ Q₀) :
    pairingTranspose d (r • f)=r • pairingTranspose d f := by
  let E : (projectiveDualObj d P₀ ⟶ Q₀) →+ (projectiveDualObj d Q₀ ⟶ P₀) :=
    { toFun:=pairingTranspose d
      map_zero' := pairingTranspose_zero d P₀ Q₀
      map_add' := pairingTranspose_add d }
  exact map_rat_smul E r f

variable (hunit : pairingTranspose d L.unitPairing=L.unitPairing)

include hunit in
theorem vertexPairing_swap (p q : ℕ) (z : S _⦋p⦌ × S _⦋q⦌) :
    pairingTranspose d (vertexPairing A d L p q z)=vertexPairing A d L q p z.swap := by
  unfold vertexPairing
  rw [pairingTranspose_adjoint_comp,pairingTranspose_comp,hunit,Category.assoc]
  rfl

include hunit in
theorem diagonalOrbitToPairing_swap (p q : ℕ) (z : diagonalOrbitChains A p q) :
    diagonalOrbitToPairing A d L q p (orbitChainSwap A p q z)=
      pairingTranspose d (diagonalOrbitToPairing A d L p q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero,pairingTranspose_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,pairingTranspose_add,hx,hy]
  | single z r =>
    induction z using Quot.inductionOn with
    | _ a =>
      rw [diagonalOrbitToPairing_single,pairingTranspose_rat,vertexPairing_swap A d L hunit]
      rw [orbitChainSwap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
      change diagonalOrbitToPairing A d L q p (Finsupp.single (Quot.mk _ a.swap) r)=_
      exact diagonalOrbitToPairing_single A d L q p a.swap r

include hunit in
theorem orbitFamilyPairing_swap (r : ℕ) (z : pairOrbitTotal A r) :
    orbitFamilyPairing A d L r (pairOrbitTotalSwap A r z)=
      gradedTranspose d X r (orbitFamilyPairing A d L r z) := by
  funext t
  obtain ⟨⟨i,j⟩,ht⟩ := t
  change i+j=(r:ℤ) at ht
  change orbitFamilyPairingComponent A d L r (pairOrbitTotalSwap A r z) ⟨(i,j),ht⟩ =
    orientationSign (i*j) • pairingTranspose d (orbitFamilyPairingComponent A d L r z ⟨(j,i),by omega⟩)
  by_cases hi : i<0
  · rw [orbitFamilyPairingComponent_neg_left A d L _ _ _ hi,
      orbitFamilyPairingComponent_neg_right A d L _ _ _ hi,pairingTranspose_zero,smul_zero]
  by_cases hj : j<0
  · rw [orbitFamilyPairingComponent_neg_right A d L _ _ _ hj,
      orbitFamilyPairingComponent_neg_left A d L _ _ _ hj,pairingTranspose_zero,smul_zero]
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  rw [orbitFamilyPairingComponent_nat A d L p q r (by omega),
      orbitFamilyPairingComponent_nat A d L q p r (by omega)]
  change diagonalOrbitToPairing A d L p q ((-1:ℚ)^(p*q) • orbitChainSwap A q p
    (z q p ⟨by omega⟩)) = _
  rw [map_smul,diagonalOrbitToPairing_swap A d L hunit]
  have hs : (orientationSign ((p:ℤ)*(q:ℤ)):ℚ)=(-1:ℚ)^(p*q) := by
    rcases Nat.even_or_odd (p*q) with h|h
    · have he : Even ((p:ℤ)*(q:ℤ)) := by exact_mod_cast h
      rw [orientationSign,ite_eq_left he,h.neg_one_pow]
      norm_num
    · have he : ¬Even ((p:ℤ)*(q:ℤ)) := by exact_mod_cast Nat.not_even_iff_odd.mpr h
      rw [orientationSign,ite_eq_right he,h.neg_one_pow]
      norm_num
  rw [←hs,Int.cast_smul_eq_zsmul]

include hunit in
theorem projectiveAWExchange_boundary (hA : FullSimplicialAction A) (n : ℕ)
    (z : freeSimplicialChain T (n+1)) (hz : freeSimplicialBoundary T n z=0) (t : GradingIndex ((n+1:ℕ):ℤ)) :
    pairingBoundary d X (↑(n+1)+1) (orbitFamilyPairing A d L (n+2) (orbitAWExchangeHomotopy P (n+1) z))
      ⟨t.val,by have _ht:=t.property; omega⟩ =
    projectiveDiagonal A d L P (n+1) z t - gradedTranspose d X (n+1:ℕ) (projectiveDiagonal A d L P (n+1) z) t := by
  have h := orbitFamilyPairing_boundary A d L (n+1) (orbitAWExchangeHomotopy P (n+1) z) t
  have he := orbitAWExchangeHomotopy_boundary P hA n z
  rw [hz,map_zero,add_zero] at he
  rw [he,map_sub,orbitFamilyPairing_aw,orbitFamilyPairing_swap A d L hunit,orbitFamilyPairing_aw] at h
  exact h

def symmetricPairing_homotopy_of_exchange (H : ProjectiveHomUniqueHalf (C:=C)) (n : ℤ)
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0)
    (B : GradedPairing d X (n+1))
    (hB : ∀ t : GradingIndex n, pairingBoundary d X (n+1) B ⟨t.val,by have _ht:=t.property; omega⟩=
      p t-gradedTranspose d X n p t) :
    Homotopy (pairingChainMap d X n p hp) ((symmetricStructureOfDiagonal d H p hp).chainMap d) := by
  let q := averageGradedPairing d H X n p
  have hq : pairingBoundary d X n q=0 := by
    unfold q
    rw [averageGradedPairing_boundary,hp,map_zero]
  apply pairingChainMapHomotopy d X n q p hq hp (halfPairing d H X (n+1) B)
  intro t
  rw [pairingBoundary_half,halfPairing_apply]
  apply (H _ _).injective
  change halfAddEquiv (H _ _) (pairingBoundary d X (n+1) B ⟨t.val,by have _ht:=t.property; omega⟩) +
      halfAddEquiv (H _ _) (pairingBoundary d X (n+1) B ⟨t.val,by have _ht:=t.property; omega⟩) =
      (p t-q t)+(p t-q t)
  rw [halfAddEquiv_double,hB]
  have hq' : q t+q t=p t+gradedTranspose d X n p t :=
    congrFun (halfPairing_double d H X n (p+gradedTranspose d X n p)) t
  calc
    _ = p t+p t-(p t+gradedTranspose d X n p t) := by abel
    _ = p t+p t-(q t+q t) := by rw [hq']
    _ = _ := by abel

end Novikov
