module

public import Novikov.AlexanderWhitneyHomotopy
public import Novikov.ClassifyingPullback

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {S T : SSet.{u}}

abbrev pairOrbitTotal (A : SimplicialGroupAction G S) (n : ℕ) := ∀ p q : ℕ, PLift (p+q=n) → diagonalOrbitChains A p q

def pairOrbitTotalBoundary (A : SimplicialGroupAction G S) (n : ℕ) : pairOrbitTotal A (n+1) →ₗ[ℚ] pairOrbitTotal A n where
  toFun z p q h := diagonalOrbitLeftBoundary A p q (z (p+1) q ⟨by have := h.down; omega⟩) +
    (-1 : ℚ)^p • diagonalOrbitRightBoundary A p q (z p (q+1) ⟨by have := h.down; omega⟩)
  map_add' a b := by
    funext p q h
    simp only [Pi.add_apply,map_add,smul_add]
    abel
  map_smul' r a := by
    funext p q h
    change diagonalOrbitLeftBoundary A p q (r • a (p+1) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • diagonalOrbitRightBoundary A p q (r • a p (q+1) ⟨by have := h.down; omega⟩) =
      r • (diagonalOrbitLeftBoundary A p q (a (p+1) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • diagonalOrbitRightBoundary A p q (a p (q+1) ⟨by have := h.down; omega⟩))
    rw [map_smul,map_smul,smul_add,smul_comm ((-1 : ℚ)^p) r]

def pairOrbitTotalProject (A : SimplicialGroupAction G S) (n : ℕ) : pairTotal S n →ₗ[ℚ] pairOrbitTotal A n where
  toFun z p q h := diagonalOrbitProject A p q (z p q h)
  map_add' a b := by funext p q h; exact map_add (diagonalOrbitProject A p q) (a p q h) (b p q h)
  map_smul' r a := by funext p q h; exact map_smul (diagonalOrbitProject A p q) r (a p q h)

lemma pairOrbitTotalProject_boundary (A : SimplicialGroupAction G S) (n : ℕ) (z : pairTotal S (n+1)) :
    pairOrbitTotalProject A n (pairTotalBoundary S n z) = pairOrbitTotalBoundary A n (pairOrbitTotalProject A (n+1) z) := by
  funext p q h
  change diagonalOrbitProject A p q (diagonalLeftBoundary S p q (z (p+1) q ⟨by have := h.down; omega⟩) +
    (-1 : ℚ)^p • diagonalRightBoundary S p q (z p (q+1) ⟨by have := h.down; omega⟩)) = _
  rw [map_add,map_smul]
  have hl := LinearMap.congr_fun (diagonalOrbitLeftBoundary_project A p q) (z (p+1) q ⟨by have := h.down; omega⟩)
  have hr := LinearMap.congr_fun (diagonalOrbitRightBoundary_project A p q) (z p (q+1) ⟨by have := h.down; omega⟩)
  simp only [LinearMap.comp_apply] at hl hr
  rw [←hl,←hr]
  rfl

def orbitPairSwap (A : SimplicialGroupAction G S) (p q : ℕ) : diagonalOrbit A p q → diagonalOrbit A q p :=
  Quot.map Prod.swap (fun x y h => by obtain ⟨g,rfl⟩ := h; exact ⟨g,rfl⟩)

def orbitChainSwap (A : SimplicialGroupAction G S) (p q : ℕ) : diagonalOrbitChains A p q →ₗ[ℚ] diagonalOrbitChains A q p :=
  Finsupp.lmapDomain ℚ ℚ (orbitPairSwap A p q)

def pairOrbitTotalSwap (A : SimplicialGroupAction G S) (n : ℕ) : pairOrbitTotal A n →ₗ[ℚ] pairOrbitTotal A n where
  toFun z p q h := (-1 : ℚ)^(p*q) • orbitChainSwap A q p (z q p ⟨by have := h.down; omega⟩)
  map_add' _ _ := by funext p q h; simp only [Pi.add_apply,map_add,smul_add]
  map_smul' r a := by
    funext p q h
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
    exact smul_comm ((-1 : ℚ)^(p*q)) r _

lemma orbitChainSwap_project (A : SimplicialGroupAction G S) (p q : ℕ) (z : simplicialPairChains S p q) :
    diagonalOrbitProject A q p (simplicialPairSwap S p q z) = orbitChainSwap A p q (diagonalOrbitProject A p q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r => simp [diagonalOrbitProject,simplicialPairSwap,orbitChainSwap,orbitPairSwap]; rfl

lemma pairOrbitTotalProject_swap (A : SimplicialGroupAction G S) (n : ℕ) (z : pairTotal S n) :
    pairOrbitTotalProject A n (pairTotalSwap S n z) = pairOrbitTotalSwap A n (pairOrbitTotalProject A n z) := by
  funext p q h
  change diagonalOrbitProject A p q ((-1 : ℚ)^(p*q) • simplicialPairSwap S q p (z q p ⟨by have := h.down; omega⟩)) = _
  rw [map_smul,orbitChainSwap_project]
  rfl

variable {A : SimplicialGroupAction G S} {f : S ⟶ T} (P : FreeSimplicialOrbit A f)

def orbitAlexanderWhitneyTotal (n : ℕ) : freeSimplicialChain T n →ₗ[ℚ] pairOrbitTotal A n where
  toFun z p q h := orbitAlexanderWhitneyComponent P p q n h.down z
  map_add' a b := by funext p q h; exact map_add _ a b
  map_smul' r a := by funext p q h; exact map_smul (orbitAlexanderWhitneyComponent P p q n h.down) r a

lemma orbitAlexanderWhitneyTotal_lift (n : ℕ) (z : freeSimplicialChain S n) :
    orbitAlexanderWhitneyTotal P n (freeSimplicialMap f n z) = pairOrbitTotalProject A n (alexanderWhitneyTotal S n z) := by
  funext p q h
  exact LinearMap.congr_fun (orbitAlexanderWhitney_lift P p q n h.down) z

lemma pairOrbitProject_invariant (A : SimplicialGroupAction G S) (g : G) (t : S ⟶ S)
    (ht : ∀ n (x : S _⦋n⦌), t.app _ x = @SMul.smul G _ (A.action n).toSMul g x)
    (p q : ℕ) (z : simplicialPairChains S p q) :
    diagonalOrbitProject A p q (simplicialPairMap t p q z) = diagonalOrbitProject A p q z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    simp only [diagonalOrbitProject,simplicialPairMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    congr 1
    symm
    apply Quot.sound
    exact ⟨g,Prod.ext (ht p z.1).symm (ht q z.2).symm⟩

lemma pairOrbitTotalProject_invariant (A : SimplicialGroupAction G S) (g : G) (t : S ⟶ S)
    (ht : ∀ n (x : S _⦋n⦌), t.app _ x = @SMul.smul G _ (A.action n).toSMul g x)
    (n : ℕ) (z : pairTotal S n) : pairOrbitTotalProject A n (pairTotalMap t n z) = pairOrbitTotalProject A n z := by
  funext p q h
  exact pairOrbitProject_invariant A g t ht p q (z p q h)

def orbitAWExchangeHomotopy (n : ℕ) : freeSimplicialChain T n →ₗ[ℚ] pairOrbitTotal A (n+1) :=
  Finsupp.lsum (R := ℚ) ℚ (fun x => LinearMap.toSpanSingleton ℚ _
    (pairOrbitTotalProject A (n+1) (awExchangeHomotopy S n (Finsupp.single (orbitSection P n x) 1))))

lemma orbitAWExchangeHomotopy_single (n : ℕ) (x : T _⦋n⦌) (r : ℚ) :
    orbitAWExchangeHomotopy P n (Finsupp.single x r) = r • pairOrbitTotalProject A (n+1) (awExchangeHomotopy S n (Finsupp.single (orbitSection P n x) 1)) := by
  simp [orbitAWExchangeHomotopy,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply]

abbrev FullSimplicialAction (A : SimplicialGroupAction G S) : Prop :=
  ∀ g : G, ∃ t : S ⟶ S, ∀ n (x : S _⦋n⦌), t.app _ x = @SMul.smul G _ (A.action n).toSMul g x

theorem classifyingCoverSingularAction_full {X : TopCat.{u}} (f : X ⟶ classifyingSpace G) :
    FullSimplicialAction (classifyingCoverSingularAction f) := by
  intro g
  exact ⟨TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate f g)),fun _ _ => rfl⟩

theorem universalSingularAction_full (G : Type u) [Group G] :
    FullSimplicialAction (universalSingularAction G) := by
  intro g
  exact ⟨TopCat.toSSet.map (TopCat.ofHom (universalTranslateMap g)),fun _ _ => rfl⟩

lemma orbitAWExchangeHomotopy_lift (hA : FullSimplicialAction A) (n : ℕ) (z : freeSimplicialChain S n) :
    orbitAWExchangeHomotopy P n (freeSimplicialMap f n z) = pairOrbitTotalProject A (n+1) (awExchangeHomotopy S n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single z r =>
    let x := f.app (op ⦋n⦌) z
    let y := orbitSection P n x
    obtain ⟨g,hg⟩ := P.orbit n z y (orbitSection_apply P n x).symm
    obtain ⟨t,ht⟩ := hA g
    have he : freeSimplicialMap t n (Finsupp.single y 1) = Finsupp.single z 1 := by
      rw [freeSimplicialMap_single,ht n y,hg]
    rw [freeSimplicialMap_single,orbitAWExchangeHomotopy_single,←Finsupp.smul_single_one z r,map_smul,map_smul]
    apply congrArg (r • ·)
    change pairOrbitTotalProject A (n+1) (awExchangeHomotopy S n (Finsupp.single y 1)) = _
    rw [←he,←awExchangeHomotopy_natural t,pairOrbitTotalProject_invariant A g t ht]

lemma orbitAWExchangeHomotopy_boundary (hA : FullSimplicialAction A) (n : ℕ) (z : freeSimplicialChain T (n+1)) :
    pairOrbitTotalBoundary A (n+1) (orbitAWExchangeHomotopy P (n+1) z) +
      orbitAWExchangeHomotopy P n (freeSimplicialBoundary T n z) =
    orbitAlexanderWhitneyTotal P (n+1) z - pairOrbitTotalSwap A (n+1) (orbitAlexanderWhitneyTotal P (n+1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]; abel
  | single z r =>
    obtain ⟨x,rfl⟩ := P.surjective (n+1) z
    rw [←freeSimplicialMap_single f,orbitAWExchangeHomotopy_lift P hA,freeSimplicialMap_boundary,
      orbitAWExchangeHomotopy_lift P hA,orbitAlexanderWhitneyTotal_lift,←pairOrbitTotalProject_boundary,
      ←pairOrbitTotalProject_swap,←map_add,←map_sub]
    exact congrArg (pairOrbitTotalProject A (n+1)) (awExchangeHomotopy_boundary n S (Finsupp.single x r))

def orbitAWExchangeHomotopyComponent (p q n : ℕ) (h : p+q=n+1) : freeSimplicialChain T n →ₗ[ℚ] diagonalOrbitChains A p q where
  toFun z := orbitAWExchangeHomotopy P n z p q ⟨h⟩
  map_add' a b := congrFun (congrFun (congrFun (map_add (orbitAWExchangeHomotopy P n) a b) p) q) ⟨h⟩
  map_smul' r a := congrFun (congrFun (congrFun (map_smul (orbitAWExchangeHomotopy P n) r a) p) q) ⟨h⟩

theorem orbitAWExchangeHomotopyComponent_cycle (hA : FullSimplicialAction A) (p q n : ℕ) (h : p+q=n+1)
    (z : freeSimplicialChain T (n+1)) (hz : freeSimplicialBoundary T n z = 0) :
    diagonalOrbitLeftBoundary A p q (orbitAWExchangeHomotopyComponent P (p+1) q (n+1) (by omega) z) +
      (-1 : ℚ)^p • diagonalOrbitRightBoundary A p q (orbitAWExchangeHomotopyComponent P p (q+1) (n+1) (by omega) z) =
      orbitAlexanderWhitneyComponent P p q (n+1) h z -
        (-1 : ℚ)^(p*q) • orbitChainSwap A q p (orbitAlexanderWhitneyComponent P q p (n+1) (by omega) z) := by
  have he := orbitAWExchangeHomotopy_boundary P hA n z
  rw [hz,map_zero,add_zero] at he
  exact congrFun (congrFun (congrFun he p) q) ⟨h⟩

variable {S' T' : SSet.{u}} {A' : SimplicialGroupAction G S'} {f' : S' ⟶ T'}

def pairOrbitTotalMap (a : S ⟶ S') (ha : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      a.app _ (@SMul.smul G _ (A.action n).toSMul g x) = @SMul.smul G _ (A'.action n).toSMul g (a.app _ x))
    (n : ℕ) : pairOrbitTotal A n →ₗ[ℚ] pairOrbitTotal A' n where
  toFun z p q h := diagonalOrbitMap a ha p q (z p q h)
  map_add' x y := by funext p q h; exact map_add (diagonalOrbitMap a ha p q) (x p q h) (y p q h)
  map_smul' r x := by funext p q h; exact map_smul (diagonalOrbitMap a ha p q) r (x p q h)

lemma diagonalOrbitMap_project (a : S ⟶ S') (ha : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      a.app _ (@SMul.smul G _ (A.action n).toSMul g x) = @SMul.smul G _ (A'.action n).toSMul g (a.app _ x))
    (p q : ℕ) (z : simplicialPairChains S p q) :
    diagonalOrbitMap a ha p q (diagonalOrbitProject A p q z) = diagonalOrbitProject A' p q (simplicialPairMap a p q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single z r => simp [diagonalOrbitProject,simplicialPairMap,diagonalOrbitMap_single]

lemma pairOrbitTotalMap_project (a : S ⟶ S') (ha : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      a.app _ (@SMul.smul G _ (A.action n).toSMul g x) = @SMul.smul G _ (A'.action n).toSMul g (a.app _ x))
    (n : ℕ) (z : pairTotal S n) :
    pairOrbitTotalMap a ha n (pairOrbitTotalProject A n z) = pairOrbitTotalProject A' n (pairTotalMap a n z) := by
  funext p q h
  exact diagonalOrbitMap_project a ha p q (z p q h)

theorem orbitAWExchangeHomotopy_natural (P' : FreeSimplicialOrbit A' f') (hA : FullSimplicialAction A) (hA' : FullSimplicialAction A')
    (a : S ⟶ S') (ha : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      a.app _ (@SMul.smul G _ (A.action n).toSMul g x) = @SMul.smul G _ (A'.action n).toSMul g (a.app _ x))
    (c : T ⟶ T') (h : a ≫ f' = f ≫ c) (n : ℕ) (z : freeSimplicialChain T n) :
    pairOrbitTotalMap a ha (n+1) (orbitAWExchangeHomotopy P n z) =
      orbitAWExchangeHomotopy P' n (freeSimplicialMap c n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single z r =>
    obtain ⟨x,rfl⟩ := P.surjective n z
    rw [←freeSimplicialMap_single f,orbitAWExchangeHomotopy_lift P hA,pairOrbitTotalMap_project,awExchangeHomotopy_natural,
      freeSimplicialMap_single,freeSimplicialMap_single,freeSimplicialMap_single]
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) x
    change f'.app _ (a.app _ x) = c.app _ (f.app _ x) at he
    rw [←he,←freeSimplicialMap_single f',orbitAWExchangeHomotopy_lift P' hA']

end Novikov
