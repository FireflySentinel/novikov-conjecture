module

public import Novikov.EquivariantChainOrbit

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial Classical

namespace Novikov

universe u

abbrev simplicialPairChains (S : SSet.{u}) (p q : ℕ) := (S _⦋p⦌ × S _⦋q⦌) →₀ ℚ

def alexanderWhitneyPair (S : SSet.{u}) (p q n : ℕ) (h : p+q=n) (x : S _⦋n⦌) : S _⦋p⦌ × S _⦋q⦌ :=
  (simplexRestriction S 0 p n (by omega) x, simplexRestriction S p q n h.le x)

def alexanderWhitneyComponent (S : SSet.{u}) (p q n : ℕ) (h : p+q=n) :
    freeSimplicialChain S n →ₗ[ℚ] simplicialPairChains S p q :=
  Finsupp.lmapDomain ℚ ℚ (alexanderWhitneyPair S p q n h)

def diagonalLeftFace (S : SSet.{u}) (p q : ℕ) (i : Fin (p+2)) :
    S _⦋p+1⦌ × S _⦋q⦌ → S _⦋p⦌ × S _⦋q⦌ := fun (x,y) => (S.δ i x,y)

def diagonalRightFace (S : SSet.{u}) (p q : ℕ) (i : Fin (q+2)) :
    S _⦋p⦌ × S _⦋q+1⦌ → S _⦋p⦌ × S _⦋q⦌ := fun (x,y) => (x,S.δ i y)

def diagonalLeftBoundary (S : SSet.{u}) (p q : ℕ) :
    simplicialPairChains S (p+1) q →ₗ[ℚ] simplicialPairChains S p q :=
  ∑ i, (-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ (diagonalLeftFace S p q i)

def diagonalRightBoundary (S : SSet.{u}) (p q : ℕ) :
    simplicialPairChains S p (q+1) →ₗ[ℚ] simplicialPairChains S p q :=
  ∑ i, (-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ (diagonalRightFace S p q i)

private theorem single_pair_coeff {A B : Type*} (a x : A) (b y : B) (r : ℚ) :
    Finsupp.single (x,y) r (a,b) = r*((if x=a then (1:ℚ) else 0)*(if y=b then (1:ℚ) else 0)) := by
  by_cases ha : x=a <;> by_cases hb : y=b <;> simp [Prod.mk.injEq,ha,hb]

theorem alexanderWhitney_boundary (S : SSet.{u}) (p q : ℕ) :
    (alexanderWhitneyComponent S p q (p+q) rfl).comp (freeSimplicialBoundary S (p+q)) =
      (diagonalLeftBoundary S p q).comp (alexanderWhitneyComponent S (p+1) q (p+q+1) (by omega)) +
        (-1 : ℚ)^p • (diagonalRightBoundary S p q).comp (alexanderWhitneyComponent S p (q+1) (p+q+1) (by omega)) := by
  apply Finsupp.lhom_ext
  intro z r
  ext ⟨x,y⟩
  let c : simplicialCochains S p := fun a => if a=x then 1 else 0
  let d : simplicialCochains S q := fun b => if b=y then 1 else 0
  have hx := simplicialCup_leibniz c d z
  simp only [simplicialCoboundary,simplicialCup] at hx
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
    freeSimplicialBoundary_single,map_sum,map_smul,alexanderWhitneyComponent, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single,diagonalLeftBoundary,diagonalRightBoundary,LinearMap.sum_apply,Finset.sum_apply',
    Finsupp.coe_add,Pi.add_apply,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,
    alexanderWhitneyPair,diagonalLeftFace,diagonalRightFace,single_pair_coeff]
  change (∑ i : Fin (p+q+2), (-1 : ℚ)^i.val * (r*(c _*d _))) = _
  simp only [← mul_assoc,← Finset.sum_mul]
  calc
    _ = r * (∑ i : Fin (p+q+2), (-1 : ℚ)^i.val *
      (c (simplexRestriction S 0 p (p+q) (by omega) (S.δ i z)) *
        d (simplexRestriction S p q (p+q) (by omega) (S.δ i z)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl fun i _=>?_
      ring
    _ = _ := by
      rw [hx]
      simp only [Finset.mul_sum,Finset.sum_mul,mul_add]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem simplexRestriction_natural {S T : SSet.{u}} (f : S ⟶ T) (a l n : ℕ) (h : a+l≤n) (x : S _⦋n⦌) :
    f.app _ (simplexRestriction S a l n h x) = simplexRestriction T a l n h (f.app _ x) :=
  ConcreteCategory.congr_hom (f.naturality (simplexInterval a l n h).op) x

theorem alexanderWhitneyPair_natural {S T : SSet.{u}} (f : S ⟶ T) (p q n : ℕ) (h : p+q=n) (x : S _⦋n⦌) :
    Prod.map (f.app _) (f.app _) (alexanderWhitneyPair S p q n h x) = alexanderWhitneyPair T p q n h (f.app _ x) :=
  Prod.ext (simplexRestriction_natural f 0 p n _ x) (simplexRestriction_natural f p q n _ x)

variable {G : Type u} [Group G] {S T : SSet.{u}}

private theorem simplexInterval_full (n : ℕ) : simplexInterval 0 n n (by omega)=𝟙 _ := by
  apply SimplexCategory.Hom.ext
  ext i
  simp [simplexInterval]

theorem simplexRestriction_equivariant (A : SimplicialGroupAction G S) (g : G)
    (a l n : ℕ) (h : a+l≤n) (x : S _⦋n⦌) :
    simplexRestriction S a l n h (@SMul.smul G _ (A.action n).toSMul g x) =
      @SMul.smul G _ (A.action l).toSMul g (simplexRestriction S a l n h x) := by
  induction n generalizing a l with
  | zero =>
    have ha : a=0 := by omega
    have hl : l=0 := by omega
    subst a l
    simp [simplexRestriction,simplexInterval_full]
  | succ n ih =>
    by_cases hn : a+l≤n
    · let i := Fin.last (n+1)
      have e (z : S _⦋n+1⦌) : simplexRestriction S a l (n+1) h z =
          simplexRestriction S a l n hn (S.δ i z) :=
        (simplexRestriction_face_after S a l n hn i (by simp [i]; omega) z).symm
      rw [e,e,← A.faceEquivariant,ih]
    · by_cases ha : a=0
      · subst a
        have e : l=n+1 := by omega
        subst l
        simp [simplexRestriction,simplexInterval_full]
      · have ha' : a=a-1+1 := by omega
        have hn' : a-1+l≤n := by omega
        let i : Fin (n+2) := 0
        have e (z : S _⦋n+1⦌) : simplexRestriction S a l (n+1) h z =
            simplexRestriction S (a-1) l n hn' (S.δ i z) := by
          have E := simplexRestriction_face_before S (a-1) l n hn' i (by simp [i]) z
          convert E.symm using 2
        rw [e,e,← A.faceEquivariant,ih]

def simplicialPairTranslate (A : SimplicialGroupAction G S) (p q : ℕ) (g : G) :
    S _⦋p⦌ × S _⦋q⦌ → S _⦋p⦌ × S _⦋q⦌ :=
  Prod.map (@SMul.smul G _ (A.action p).toSMul g) (@SMul.smul G _ (A.action q).toSMul g)

theorem alexanderWhitneyPair_equivariant (A : SimplicialGroupAction G S) (g : G)
    (p q n : ℕ) (h : p+q=n) (x : S _⦋n⦌) :
    alexanderWhitneyPair S p q n h (@SMul.smul G _ (A.action n).toSMul g x) =
      simplicialPairTranslate A p q g (alexanderWhitneyPair S p q n h x) :=
  Prod.ext (simplexRestriction_equivariant A g 0 p n _ x) (simplexRestriction_equivariant A g p q n _ x)

def diagonalOrbitRel (A : SimplicialGroupAction G S) (p q : ℕ)
    (x y : S _⦋p⦌ × S _⦋q⦌) : Prop := ∃ g, simplicialPairTranslate A p q g x=y

abbrev diagonalOrbit (A : SimplicialGroupAction G S) (p q : ℕ) := Quot (diagonalOrbitRel A p q)

abbrev diagonalOrbitChains (A : SimplicialGroupAction G S) (p q : ℕ) := diagonalOrbit A p q →₀ ℚ

def diagonalOrbitProject (A : SimplicialGroupAction G S) (p q : ℕ) :
    simplicialPairChains S p q →ₗ[ℚ] diagonalOrbitChains A p q :=
  Finsupp.lmapDomain ℚ ℚ (Quot.mk (diagonalOrbitRel A p q))

def diagonalOrbitLeftFace (A : SimplicialGroupAction G S) (p q : ℕ) (i : Fin (p+2)) :
    diagonalOrbit A (p+1) q → diagonalOrbit A p q :=
  Quot.map (diagonalLeftFace S p q i) (by
    rintro ⟨x,y⟩ _ ⟨g,rfl⟩
    refine ⟨g,Prod.ext ?_ rfl⟩
    exact A.faceEquivariant p g i x)

def diagonalOrbitRightFace (A : SimplicialGroupAction G S) (p q : ℕ) (i : Fin (q+2)) :
    diagonalOrbit A p (q+1) → diagonalOrbit A p q :=
  Quot.map (diagonalRightFace S p q i) (by
    rintro ⟨x,y⟩ _ ⟨g,rfl⟩
    refine ⟨g,Prod.ext rfl ?_⟩
    exact A.faceEquivariant q g i y)

def diagonalOrbitLeftBoundary (A : SimplicialGroupAction G S) (p q : ℕ) :
    diagonalOrbitChains A (p+1) q →ₗ[ℚ] diagonalOrbitChains A p q :=
  ∑ i, (-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ (diagonalOrbitLeftFace A p q i)

def diagonalOrbitRightBoundary (A : SimplicialGroupAction G S) (p q : ℕ) :
    diagonalOrbitChains A p (q+1) →ₗ[ℚ] diagonalOrbitChains A p q :=
  ∑ i, (-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ (diagonalOrbitRightFace A p q i)

theorem diagonalOrbitLeftBoundary_project (A : SimplicialGroupAction G S) (p q : ℕ) :
    (diagonalOrbitLeftBoundary A p q).comp (diagonalOrbitProject A (p+1) q) =
      (diagonalOrbitProject A p q).comp (diagonalLeftBoundary S p q) := by
  apply Finsupp.lhom_ext
  intro x a
  simp [diagonalOrbitLeftBoundary,diagonalOrbitProject,diagonalLeftBoundary,diagonalOrbitLeftFace]
  rfl

theorem diagonalOrbitRightBoundary_project (A : SimplicialGroupAction G S) (p q : ℕ) :
    (diagonalOrbitRightBoundary A p q).comp (diagonalOrbitProject A p (q+1)) =
      (diagonalOrbitProject A p q).comp (diagonalRightBoundary S p q) := by
  apply Finsupp.lhom_ext
  intro x a
  simp [diagonalOrbitRightBoundary,diagonalOrbitProject,diagonalRightBoundary,diagonalOrbitRightFace]
  rfl

variable {A : SimplicialGroupAction G S} {f : S ⟶ T} (P : FreeSimplicialOrbit A f)

def orbitAlexanderWhitneyComponent (p q n : ℕ) (h : p+q=n) :
    freeSimplicialChain T n →ₗ[ℚ] diagonalOrbitChains A p q :=
  Finsupp.lmapDomain ℚ ℚ (fun x => Quot.mk _ (alexanderWhitneyPair S p q n h (orbitSection P n x)))

theorem orbitAlexanderWhitney_lift (p q n : ℕ) (h : p+q=n) :
    (orbitAlexanderWhitneyComponent P p q n h).comp (freeSimplicialMap f n) =
      (diagonalOrbitProject A p q).comp (alexanderWhitneyComponent S p q n h) := by
  apply Finsupp.lhom_ext
  intro x a
  simp only [LinearMap.comp_apply,freeSimplicialMap_single,orbitAlexanderWhitneyComponent,
    diagonalOrbitProject,alexanderWhitneyComponent,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  obtain ⟨g,hg⟩ := P.orbit n x (orbitSection P n (f.app _ x)) (orbitSection_apply P n _).symm
  apply congrArg (fun y => Finsupp.single y a)
  apply Quot.sound
  refine ⟨g,?_⟩
  rw [← alexanderWhitneyPair_equivariant,hg]

theorem orbitAlexanderWhitney_boundary (p q : ℕ) :
    (orbitAlexanderWhitneyComponent P p q (p+q) rfl).comp (freeSimplicialBoundary T (p+q)) =
      (diagonalOrbitLeftBoundary A p q).comp (orbitAlexanderWhitneyComponent P (p+1) q (p+q+1) (by omega)) +
        (-1 : ℚ)^p • (diagonalOrbitRightBoundary A p q).comp
          (orbitAlexanderWhitneyComponent P p (q+1) (p+q+1) (by omega)) := by
  apply Finsupp.lhom_ext
  intro x a
  obtain ⟨z,rfl⟩ := P.surjective (p+q+1) x
  rw [← freeSimplicialMap_single f]
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,freeSimplicialMap_boundary]
  have hp (i j n : ℕ) (h : i+j=n) (c : freeSimplicialChain S n) :=
    LinearMap.congr_fun (orbitAlexanderWhitney_lift P i j n h) c
  simp only [LinearMap.comp_apply] at hp
  rw [hp,hp,hp]
  have hl (c : simplicialPairChains S (p+1) q) :=
    LinearMap.congr_fun (diagonalOrbitLeftBoundary_project A p q) c
  have hr (c : simplicialPairChains S p (q+1)) :=
    LinearMap.congr_fun (diagonalOrbitRightBoundary_project A p q) c
  simp only [LinearMap.comp_apply] at hl hr
  rw [hl,hr,← map_smul,← map_add]
  exact congrArg (diagonalOrbitProject A p q) (LinearMap.congr_fun (alexanderWhitney_boundary S p q) _)

end Novikov

namespace Novikov

universe u

variable {G : Type u} [Group G] {S T S' T' : SSet.{u}}
    {A : SimplicialGroupAction G S} {A' : SimplicialGroupAction G S'}
    (a : S ⟶ S') (ha : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      a.app _ (@SMul.smul G _ (A.action n).toSMul g x) =
        @SMul.smul G _ (A'.action n).toSMul g (a.app _ x))

def diagonalOrbitMap (p q : ℕ) : diagonalOrbitChains A p q →ₗ[ℚ] diagonalOrbitChains A' p q :=
  Finsupp.lmapDomain ℚ ℚ (Quot.map (Prod.map (a.app _) (a.app _)) (by
    rintro ⟨x,y⟩ _ ⟨g,rfl⟩
    exact ⟨g,Prod.ext ((ha p g x).symm) ((ha q g y).symm)⟩))

@[simp] theorem diagonalOrbitMap_single (p q : ℕ) (z : S _⦋p⦌ × S _⦋q⦌) (r : ℚ) :
    diagonalOrbitMap a ha p q (Finsupp.single (Quot.mk _ z) r) =
      Finsupp.single (Quot.mk _ (Prod.map (a.app _) (a.app _) z)) r := by
  simp [diagonalOrbitMap]
  rfl

variable {b : S ⟶ T} {b' : S' ⟶ T'} (P : FreeSimplicialOrbit A b) (P' : FreeSimplicialOrbit A' b')
    (c : T ⟶ T') (h : a ≫ b' = b ≫ c)

include h in
theorem orbitAlexanderWhitney_natural (p q n : ℕ) (hn : p+q=n) :
    (diagonalOrbitMap a ha p q).comp (orbitAlexanderWhitneyComponent P p q n hn) =
      (orbitAlexanderWhitneyComponent P' p q n hn).comp (freeSimplicialMap c n) := by
  apply Finsupp.lhom_ext
  intro x r
  obtain ⟨z,rfl⟩ := P.surjective n x
  have hl := LinearMap.congr_fun (orbitAlexanderWhitney_lift P p q n hn) (Finsupp.single z r)
  have hr := LinearMap.congr_fun (orbitAlexanderWhitney_lift P' p q n hn) (Finsupp.single (a.app _ z) r)
  simp only [LinearMap.comp_apply,freeSimplicialMap_single,diagonalOrbitProject,alexanderWhitneyComponent,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_single] at hl hr
  simp only [LinearMap.comp_apply,freeSimplicialMap_single]
  rw [hl,diagonalOrbitMap_single,alexanderWhitneyPair_natural]
  have hz := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) z
  change b'.app _ (a.app _ z) = c.app _ (b.app _ z) at hz
  rw [← hz,hr]

end Novikov
