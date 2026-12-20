module

public import Novikov.ProjectiveLSpectrum
public import Novikov.OrbitAlexanderWhitney
public import Mathlib.Algebra.Module.Rat

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite Novikov.AdditiveAdjoint
open scoped Simplicial Classical

namespace Novikov

universe u v w

section KaroubiLinear

variable {C : Type u} [Category.{v} C] [Preadditive C]

instance karoubiRationalSMul [CategoryTheory.Linear ℚ C] (P Q : Karoubi C) : SMul ℚ (P ⟶ Q) where
  smul r f := ⟨r • f.f,by
    rw [CategoryTheory.Linear.smul_comp P.X Q.X Q.X r f.f Q.p,
      CategoryTheory.Linear.comp_smul P.X P.X Q.X P.p r (f.f ≫ Q.p), f.comm]⟩

instance karoubiRationalModule [CategoryTheory.Linear ℚ C] (P Q : Karoubi C) : Module ℚ (P ⟶ Q) :=
  Function.Injective.module ℚ ({toFun := fun f=>f.f, map_zero' := rfl, map_add' := fun _ _=>rfl} :
    (P ⟶ Q) →+ (P.X ⟶ Q.X))
    (fun _ _ he=>Karoubi.hom_ext _ _ he) (fun _ _=>rfl)

instance karoubiRationalLinear [CategoryTheory.Linear ℚ C] : CategoryTheory.Linear ℚ (Karoubi C) where
  smul_comp P Q R r f g := by
    apply Karoubi.hom_ext
    exact CategoryTheory.Linear.smul_comp P.X Q.X R.X r f.f g.f
  comp_smul P Q R f r g := by
    apply Karoubi.hom_ext
    exact CategoryTheory.Linear.comp_smul P.X Q.X R.X f.f r g.f

end KaroubiLinear

variable {C : Type w} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    {G : Type u} [Group G] {S : SSet.{u}} (A : SimplicialGroupAction G S)
    (d : AdditiveAdjoint C)

structure EquivariantProjectiveChainMap (X : ProjectiveChain (C:=C)) where
  unit : Karoubi C
  unitPairing : projectiveDualObj d unit ⟶ unit
  action : G → (unit ⟶ unit)
  action_preserves : ∀ g, projectiveAdjoint d (action g) ≫ unitPairing ≫ action g=unitPairing
  vertex : (n : ℕ) → S _⦋n⦌ → (unit ⟶ X.X n)
  vertex_equivariant : ∀ n g x,
    vertex n (@SMul.smul G _ (A.action n).toSMul g x)=action g ≫ vertex n x
  boundary : ∀ n x, vertex (n+1) x ≫ X.d (n+1 : ℕ) n =
    ∑ i : Fin (n+2), (-1 : ℚ)^i.val • vertex n (S.δ i x)
  degreeZero : ∀ x, vertex 0 x ≫ X.d 0 (-1)=0

variable {X : ProjectiveChain (C:=C)} (L : EquivariantProjectiveChainMap A d X)

def vertexPairing (p q : ℕ) (x : S _⦋p⦌ × S _⦋q⦌) : projectiveDualObj d (X.X p) ⟶ X.X q :=
  projectiveAdjoint d (L.vertex p x.1) ≫ L.unitPairing ≫ L.vertex q x.2

theorem vertexPairing_translate (p q : ℕ) (g : G) (x : S _⦋p⦌ × S _⦋q⦌) :
    vertexPairing A d L p q (simplicialPairTranslate A p q g x)=vertexPairing A d L p q x := by
  change projectiveAdjoint d (L.vertex p (@SMul.smul G _ (A.action p).toSMul g x.1)) ≫
    L.unitPairing ≫ L.vertex q (@SMul.smul G _ (A.action q).toSMul g x.2) = _
  rw [L.vertex_equivariant,L.vertex_equivariant,projectiveAdjoint_comp,Category.assoc]
  simp only [vertexPairing]
  rw [← Category.assoc (projectiveAdjoint d (L.action g)) L.unitPairing,
    ← Category.assoc (_ ≫ L.unitPairing) (L.action g),
    Category.assoc (projectiveAdjoint d (L.action g)) L.unitPairing,L.action_preserves]

def diagonalOrbitToPairing (p q : ℕ) : diagonalOrbitChains A p q →ₗ[ℚ]
    (projectiveDualObj d (X.X p) ⟶ X.X q) :=
  Finsupp.lsum (R:=ℚ) ℚ (fun x => LinearMap.toSpanSingleton ℚ _
    (Quot.lift (vertexPairing A d L p q) (by
      rintro a _ ⟨g,rfl⟩
      exact (vertexPairing_translate A d L p q g a).symm) x))

@[simp] theorem diagonalOrbitToPairing_single (p q : ℕ) (x : S _⦋p⦌ × S _⦋q⦌) (r : ℚ) :
    diagonalOrbitToPairing A d L p q (Finsupp.single (Quot.mk _ x) r)=r • vertexPairing A d L p q x := by
  simp [diagonalOrbitToPairing]

theorem projectiveAdjoint_ratSmul {P Q : Karoubi C} (r : ℚ) (f : P ⟶ Q) :
    projectiveAdjoint d (r • f)=r • projectiveAdjoint d f :=
  map_rat_smul (projectiveAdjointHom d P Q) r f

theorem diagonalOrbitToPairing_leftBoundary (p q : ℕ) (c : diagonalOrbitChains A (p+1) q) :
    diagonalOrbitToPairing A d L p q (diagonalOrbitLeftBoundary A p q c) =
      projectiveAdjoint d (X.d (p+1 : ℕ) p) ≫ diagonalOrbitToPairing A d L (p+1) q c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,comp_add,← hx,← hy]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ z =>
      simp only [diagonalOrbitLeftBoundary,LinearMap.sum_apply,map_sum,LinearMap.smul_apply,
        Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,diagonalOrbitToPairing_single,map_smul,
        CategoryTheory.Linear.comp_smul,vertexPairing]
      have hh := congrArg (projectiveAdjoint d) (L.boundary p z.1)
      change projectiveAdjoint d (L.vertex (p+1) z.1 ≫ X.d (p+1 : ℕ) p) =
        (projectiveAdjointHom d _ _) (∑ i : Fin (p+2), (-1:ℚ)^i.val • L.vertex p (S.δ i z.1)) at hh
      rw [projectiveAdjoint_comp,map_sum] at hh
      simp only [projectiveAdjointHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,projectiveAdjoint_ratSmul] at hh
      rw [← Category.assoc (projectiveAdjoint d (X.d _ _)) (projectiveAdjoint d (L.vertex _ _)),hh]
      simp only [Preadditive.sum_comp,CategoryTheory.Linear.smul_comp,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (-1 : ℚ)^i.val • diagonalOrbitToPairing A d L p q
        (Finsupp.single (Quot.mk _ (diagonalLeftFace S p q i z)) r) = _
      rw [diagonalOrbitToPairing_single]
      exact smul_comm ((-1:ℚ)^i.val) r _

theorem diagonalOrbitToPairing_rightBoundary (p q : ℕ) (c : diagonalOrbitChains A p (q+1)) :
    diagonalOrbitToPairing A d L p q (diagonalOrbitRightBoundary A p q c) =
      diagonalOrbitToPairing A d L p (q+1) c ≫ X.d (q+1 : ℕ) q := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,add_comp,← hx,← hy]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ z =>
      simp only [diagonalOrbitRightBoundary,LinearMap.sum_apply,map_sum,LinearMap.smul_apply,
        Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,diagonalOrbitToPairing_single,map_smul,
        CategoryTheory.Linear.smul_comp,vertexPairing,Category.assoc]
      rw [L.boundary]
      simp only [Preadditive.comp_sum,CategoryTheory.Linear.comp_smul,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (-1 : ℚ)^i.val • diagonalOrbitToPairing A d L p q
        (Finsupp.single (Quot.mk _ (diagonalRightFace S p q i z)) r) = _
      rw [diagonalOrbitToPairing_single]
      exact smul_comm ((-1:ℚ)^i.val) r _

theorem diagonalOrbitToPairing_leftZero (q : ℕ) (c : diagonalOrbitChains A 0 q) :
    projectiveAdjoint d (X.d 0 (-1)) ≫ diagonalOrbitToPairing A d L 0 q c=0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,comp_add,hx,hy,add_zero]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ z =>
      rw [diagonalOrbitToPairing_single,CategoryTheory.Linear.comp_smul,vertexPairing,
        ← Category.assoc,← projectiveAdjoint_comp,L.degreeZero,projectiveAdjoint_zero,zero_comp,smul_zero]

theorem diagonalOrbitToPairing_rightZero (p : ℕ) (c : diagonalOrbitChains A p 0) :
    diagonalOrbitToPairing A d L p 0 c ≫ X.d 0 (-1)=0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,add_comp,hx,hy,add_zero]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ z =>
      rw [diagonalOrbitToPairing_single,CategoryTheory.Linear.smul_comp,vertexPairing]
      simp only [Category.assoc,L.degreeZero,comp_zero,smul_zero]

variable {T : SSet.{u}} {f : S ⟶ T} (P : FreeSimplicialOrbit A f)

def projectiveDiagonalComponent (n : ℕ) (c : freeSimplicialChain T n) (t : GradingIndex (n : ℤ)) :
    projectiveDualObj d (X.X t.val.1) ⟶ X.X t.val.2 :=
  if hp : 0≤t.val.1 then
    if hq : 0≤t.val.2 then by
      let p := t.val.1.toNat
      let q := t.val.2.toNat
      have ep : (p : ℤ)=t.val.1 := Int.toNat_of_nonneg hp
      have eq : (q : ℤ)=t.val.2 := Int.toNat_of_nonneg hq
      have hn : p+q=n := by have _ht := t.property; omega
      exact cast (by rw [ep,eq]) (diagonalOrbitToPairing A d L p q (orbitAlexanderWhitneyComponent P p q n hn c))
    else 0
  else 0

@[simp] theorem projectiveDiagonalComponent_nat (p q n : ℕ) (h : p+q=n) (c : freeSimplicialChain T n) :
    projectiveDiagonalComponent A d L P n c ⟨(p,q),by change (p:ℤ)+q=n; exact_mod_cast h⟩ =
      diagonalOrbitToPairing A d L p q (orbitAlexanderWhitneyComponent P p q n h c) := by
  unfold projectiveDiagonalComponent
  rw [dite_eq_left (Int.natCast_nonneg _),dite_eq_left (Int.natCast_nonneg _)]
  rfl

theorem projectiveDiagonalComponent_neg_left (n : ℕ) (c : freeSimplicialChain T n)
    (t : GradingIndex (n : ℤ)) (h : t.val.1<0) : projectiveDiagonalComponent A d L P n c t=0 := by
  rw [projectiveDiagonalComponent,dite_eq_right (not_le.mpr h)]

theorem projectiveDiagonalComponent_neg_right (n : ℕ) (c : freeSimplicialChain T n)
    (t : GradingIndex (n : ℤ)) (h : t.val.2<0) : projectiveDiagonalComponent A d L P n c t=0 := by
  unfold projectiveDiagonalComponent
  split <;> simp [not_le.mpr h]

def projectiveDiagonal (n : ℕ) (c : freeSimplicialChain T n) : GradedPairing d X (n : ℤ) :=
  projectiveDiagonalComponent A d L P n c

theorem projectiveDiagonal_boundary_nat (p q : ℕ) (c : freeSimplicialChain T (p+q+1)) :
    d.projectiveAdjoint (X.d (p+1 : ℕ) p) ≫
        projectiveDiagonalComponent A d L P (p+q+1) c ⟨(↑(p+1),↑q),by push_cast; omega⟩ +
      orientationSign (p : ℤ) • (projectiveDiagonalComponent A d L P (p+q+1) c
        ⟨(↑p,↑(q+1)),by push_cast; omega⟩ ≫ X.d (q+1 : ℕ) q) =
    projectiveDiagonalComponent A d L P (p+q) (freeSimplicialBoundary T (p+q) c)
      ⟨(↑p,↑q),by push_cast; omega⟩ := by
  rw [projectiveDiagonalComponent_nat _ _ _ _ _ _ _ (by omega),
    projectiveDiagonalComponent_nat _ _ _ _ _ _ _ (by omega),projectiveDiagonalComponent_nat _ _ _ _ _ _ _ rfl,
    ← diagonalOrbitToPairing_leftBoundary,← diagonalOrbitToPairing_rightBoundary]
  have he := LinearMap.congr_fun (orbitAlexanderWhitney_boundary P p q) c
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply] at he
  rw [he,map_add,map_smul]
  have hs : (orientationSign (p : ℤ) : ℚ) = (-1 : ℚ)^p := by
    rcases Nat.even_or_odd p with h|h
    · simp [orientationSign,h,h.neg_one_pow]
    · simp [orientationSign,Nat.not_even_iff_odd.mpr h,h.neg_one_pow]
  rw [← hs,Int.cast_smul_eq_zsmul]

theorem projectiveDiagonal_leftD_negative (n : ℕ) (c : freeSimplicialChain T n) (i j : ℤ)
    (hi : i<0) (h : i+1+j=n) :
    projectiveAdjoint d (X.d (i+1) i) ≫ projectiveDiagonalComponent A d L P n c ⟨(i+1,j),h⟩=0 := by
  by_cases hz : i+1<0
  · rw [projectiveDiagonalComponent_neg_left A d L P n c _ hz,comp_zero]
  · have hi' : i= -1 := by omega
    subst i
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0≤j by omega)
    change projectiveAdjoint d (X.d 0 (-1)) ≫ projectiveDiagonalComponent A d L P n c
      ⟨(↑(0:ℕ),↑q),by omega⟩ = 0
    rw [projectiveDiagonalComponent_nat A d L P 0 q n (by omega)]
    exact diagonalOrbitToPairing_leftZero A d L q _

theorem projectiveDiagonal_rightD_negative (n : ℕ) (c : freeSimplicialChain T n) (i j : ℤ)
    (hj : j<0) (h : i+(j+1)=n) :
    projectiveDiagonalComponent A d L P n c ⟨(i,j+1),h⟩ ≫ X.d (j+1) j=0 := by
  by_cases hz : j+1<0
  · rw [projectiveDiagonalComponent_neg_right A d L P n c _ hz,zero_comp]
  · have hj' : j= -1 := by omega
    subst j
    obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    change projectiveDiagonalComponent A d L P n c ⟨(↑p,↑(0:ℕ)),by omega⟩ ≫ X.d 0 (-1)=0
    rw [projectiveDiagonalComponent_nat A d L P p 0 n (by omega)]
    exact diagonalOrbitToPairing_rightZero A d L p _

theorem projectiveDiagonal_boundary (n : ℕ) (c : freeSimplicialChain T (n+1)) (t : GradingIndex (n : ℤ)) :
    pairingBoundary d X (↑(n+1)) (projectiveDiagonal A d L P (n+1) c)
      ⟨t.val,by have _ht:=t.property; omega⟩ =
      projectiveDiagonal A d L P n (freeSimplicialBoundary T n c) t := by
  obtain ⟨⟨i,j⟩,ht⟩ := t
  change i+j=(n:ℤ) at ht
  change projectiveAdjoint d (X.d (i+1) i) ≫ projectiveDiagonalComponent A d L P (n+1) c
    ⟨(i+1,j),by omega⟩ + orientationSign i •
      (projectiveDiagonalComponent A d L P (n+1) c ⟨(i,j+1),by omega⟩ ≫ X.d (j+1) j) =
    projectiveDiagonalComponent A d L P n (freeSimplicialBoundary T n c) ⟨(i,j),ht⟩
  by_cases hi : i<0
  · rw [projectiveDiagonal_leftD_negative A d L P _ _ _ _ hi,
      projectiveDiagonalComponent_neg_left A d L P _ _ _ hi,zero_comp, smul_zero, add_zero,
      projectiveDiagonalComponent_neg_left A d L P _ _ _ hi]
  by_cases hj : j<0
  · rw [projectiveDiagonal_rightD_negative A d L P _ _ _ _ hj,
      projectiveDiagonalComponent_neg_right A d L P _ _ _ hj,comp_zero,smul_zero,add_zero,
      projectiveDiagonalComponent_neg_right A d L P _ _ _ hj]
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  have hn : p+q=n := by omega
  subst n
  push_cast
  exact projectiveDiagonal_boundary_nat A d L P p q c

theorem projectiveDiagonal_boundary_zero (c : freeSimplicialChain T 0) :
    pairingBoundary d X 0 (projectiveDiagonal A d L P 0 c) = 0 := by
  funext t
  obtain ⟨⟨i,j⟩,ht⟩ := t
  change i+j= -1 at ht
  change projectiveAdjoint d (X.d (i+1) i) ≫ projectiveDiagonalComponent A d L P 0 c
    ⟨(i+1,j),by omega⟩ + orientationSign i •
      (projectiveDiagonalComponent A d L P 0 c ⟨(i,j+1),by omega⟩ ≫ X.d (j+1) j) = 0
  by_cases hi : i<0
  · rw [projectiveDiagonal_leftD_negative A d L P _ _ _ _ hi,
      projectiveDiagonalComponent_neg_left A d L P _ _ _ hi,zero_comp,smul_zero,add_zero]
  · have hj : j<0 := by omega
    rw [projectiveDiagonal_rightD_negative A d L P _ _ _ _ hj,
      projectiveDiagonalComponent_neg_right A d L P _ _ _ hj, comp_zero,smul_zero,add_zero]

def projectiveDiagonalAddHom (n : ℕ) : freeSimplicialChain T n →+ GradedPairing d X (n : ℤ) where
  toFun := projectiveDiagonal A d L P n
  map_zero' := by
    funext t
    change projectiveDiagonalComponent A d L P n 0 t=0
    obtain ⟨⟨i,j⟩,ht⟩ := t
    by_cases hi : i<0
    · exact projectiveDiagonalComponent_neg_left A d L P _ _ _ hi
    by_cases hj : j<0
    · exact projectiveDiagonalComponent_neg_right A d L P _ _ _ hj
    obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
    have h : p+q=n := by change (p:ℤ)+q=n at ht; omega
    rw [projectiveDiagonalComponent_nat A d L P p q n h,map_zero,map_zero]
  map_add' x y := by
    funext t
    change projectiveDiagonalComponent A d L P n (x+y) t =
      projectiveDiagonalComponent A d L P n x t + projectiveDiagonalComponent A d L P n y t
    obtain ⟨⟨i,j⟩,ht⟩ := t
    by_cases hi : i<0
    · rw [projectiveDiagonalComponent_neg_left A d L P _ _ _ hi,
        projectiveDiagonalComponent_neg_left A d L P _ _ _ hi,
        projectiveDiagonalComponent_neg_left A d L P _ _ _ hi,add_zero]
    by_cases hj : j<0
    · rw [projectiveDiagonalComponent_neg_right A d L P _ _ _ hj,
        projectiveDiagonalComponent_neg_right A d L P _ _ _ hj,
        projectiveDiagonalComponent_neg_right A d L P _ _ _ hj,add_zero]
    obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
    have h : p+q=n := by change (p:ℤ)+q=n at ht; omega
    rw [projectiveDiagonalComponent_nat A d L P p q n h,
      projectiveDiagonalComponent_nat A d L P p q n h,
      projectiveDiagonalComponent_nat A d L P p q n h,map_add,map_add]

theorem projectiveDiagonal_cycle (n : ℕ) (c : freeSimplicialChain T n)
    (hc : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ c)=0) :
    pairingBoundary d X (n : ℤ) (projectiveDiagonal A d L P n c)=0 := by
  cases n with
  | zero => exact projectiveDiagonal_boundary_zero A d L P c
  | succ n =>
    funext t
    have h := projectiveDiagonal_boundary A d L P n c ⟨t.val,by have _ht:=t.property; omega⟩
    rw [hc n rfl] at h
    exact h.trans (congrFun (map_zero (projectiveDiagonalAddHom A d L P n)) _)

section Comparison

variable {Y : ProjectiveChain (C:=C)}

def EquivariantProjectiveChainMap.push (a : X ⟶ Y) : EquivariantProjectiveChainMap A d Y where
  unit := L.unit
  unitPairing := L.unitPairing
  action := L.action
  action_preserves := L.action_preserves
  vertex n x := L.vertex n x ≫ a.f n
  vertex_equivariant n g x := by rw [L.vertex_equivariant,Category.assoc]
  boundary n x := by
    rw [Category.assoc,a.comm,← Category.assoc,L.boundary,sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [CategoryTheory.Linear.smul_comp]
  degreeZero x := by
    change (L.vertex 0 x ≫ a.f (0:ℤ)) ≫ Y.d 0 (-1)=0
    rw [Category.assoc,a.comm,← Category.assoc,L.degreeZero,zero_comp]

theorem diagonalOrbitToPairing_push (a : X ⟶ Y) (p q : ℕ) (z : diagonalOrbitChains A p q) :
    diagonalOrbitToPairing A d (L.push A d a) p q z =
      projectiveAdjoint d (a.f p) ≫ diagonalOrbitToPairing A d L p q z ≫ a.f q := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy,add_comp,comp_add]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ z =>
      rw [diagonalOrbitToPairing_single,diagonalOrbitToPairing_single]
      simp only [vertexPairing,EquivariantProjectiveChainMap.push,projectiveAdjoint_comp,
        CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,Category.assoc]

theorem projectiveDiagonal_push (a : X ⟶ Y) (n : ℕ) (z : freeSimplicialChain T n) :
    projectiveDiagonal A d (L.push A d a) P n z =
      pushPairing d a n (projectiveDiagonal A d L P n z) := by
  funext t
  change projectiveDiagonalComponent A d (L.push A d a) P n z t =
    projectiveAdjoint d (a.f t.val.1) ≫ projectiveDiagonalComponent A d L P n z t ≫ a.f t.val.2
  obtain ⟨⟨i,j⟩,ht⟩ := t
  by_cases hi : i<0
  · rw [projectiveDiagonalComponent_neg_left A d (L.push A d a) P _ _ _ hi,
      projectiveDiagonalComponent_neg_left A d L P _ _ _ hi,zero_comp,comp_zero]
  by_cases hj : j<0
  · rw [projectiveDiagonalComponent_neg_right A d (L.push A d a) P _ _ _ hj,
      projectiveDiagonalComponent_neg_right A d L P _ _ _ hj,zero_comp,comp_zero]
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  have h : p+q=n := by change (p:ℤ)+q=n at ht; omega
  rw [projectiveDiagonalComponent_nat A d (L.push A d a) P p q n h,
    projectiveDiagonalComponent_nat A d L P p q n h,diagonalOrbitToPairing_push]

variable {S' T' : SSet.{u}} {A' : SimplicialGroupAction G S'}
    (a : S' ⟶ S)
    (ha : ∀ (n : ℕ) (g : G) (x : S' _⦋n⦌),
      a.app _ (@SMul.smul G _ (A'.action n).toSMul g x) =
        @SMul.smul G _ (A.action n).toSMul g (a.app _ x))

def EquivariantProjectiveChainMap.pull : EquivariantProjectiveChainMap A' d X where
  unit := L.unit
  unitPairing := L.unitPairing
  action := L.action
  action_preserves := L.action_preserves
  vertex n x := L.vertex n (a.app _ x)
  vertex_equivariant n g x := by rw [ha,L.vertex_equivariant]
  boundary n x := by
    rw [L.boundary]
    apply Finset.sum_congr rfl
    intro j _
    rw [SSet.δ_naturality_apply]
  degreeZero x := L.degreeZero _

theorem diagonalOrbitToPairing_pull (p q : ℕ) (z : diagonalOrbitChains A' p q) :
    diagonalOrbitToPairing A' d (L.pull A d a ha) p q z =
      diagonalOrbitToPairing A d L p q (diagonalOrbitMap a ha p q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ z =>
      rw [diagonalOrbitToPairing_single,diagonalOrbitMap_single,diagonalOrbitToPairing_single]
      rfl

variable {f' : S' ⟶ T'} (P' : FreeSimplicialOrbit A' f')
    (b : T' ⟶ T) (hb : a ≫ f = f' ≫ b)

include hb in
theorem projectiveDiagonal_pull (n : ℕ) (z : freeSimplicialChain T' n) :
    projectiveDiagonal A' d (L.pull A d a ha) P' n z =
      projectiveDiagonal A d L P n (freeSimplicialMap b n z) := by
  funext t
  obtain ⟨⟨i,j⟩,ht⟩ := t
  change projectiveDiagonalComponent A' d (L.pull A d a ha) P' n z ⟨(i,j),ht⟩ =
    projectiveDiagonalComponent A d L P n (freeSimplicialMap b n z) ⟨(i,j),ht⟩
  by_cases hi : i<0
  · rw [projectiveDiagonalComponent_neg_left A' d (L.pull A d a ha) P' _ _ _ hi,
      projectiveDiagonalComponent_neg_left A d L P _ _ _ hi]
  by_cases hj : j<0
  · rw [projectiveDiagonalComponent_neg_right A' d (L.pull A d a ha) P' _ _ _ hj,
      projectiveDiagonalComponent_neg_right A d L P _ _ _ hj]
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  have h : p+q=n := by change (p:ℤ)+q=n at ht; omega
  rw [projectiveDiagonalComponent_nat A' d (L.pull A d a ha) P' p q n h,
    projectiveDiagonalComponent_nat A d L P p q n h,diagonalOrbitToPairing_pull]
  exact congrArg (diagonalOrbitToPairing A d L p q)
    (LinearMap.congr_fun (orbitAlexanderWhitney_natural a ha P' P b hb p q n h) z)

end Comparison

end Novikov
