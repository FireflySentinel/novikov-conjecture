module

public import Novikov.EquivariantEilenbergZilber
public import Novikov.ProjectiveAWExchange

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial Classical

namespace Novikov

section Slant

variable (S T : SSet.{0}) (d : ℕ) (φ : freeSimplicialChain T d →ₗ[ℚ] ℚ)

def crossSlant (r : ℕ) : simplicialPairChains (simplicialProduct S T) d r →ₗ[ℚ] freeSimplicialChain S r :=
  Finsupp.linearCombination ℚ (fun v => φ (Finsupp.single v.1.2 1) • Finsupp.single v.2.1 1)

theorem crossSlant_single (r : ℕ) (u : (simplicialProduct S T) _⦋d⦌) (v : (simplicialProduct S T) _⦋r⦌) (c : ℚ) :
    crossSlant S T d φ r (Finsupp.single (u,v) c) = c • (φ (Finsupp.single u.2 1) • Finsupp.single v.1 1) :=
  Finsupp.linearCombination_single _ _ _

theorem crossSlant_leftBoundary (hφ : ∀ x : freeSimplicialChain T (d+1), φ (freeSimplicialBoundary T d x)=0)
    (r : ℕ) (z : simplicialPairChains (simplicialProduct S T) (d+1) r) :
    crossSlant S T d φ r (diagonalLeftBoundary (simplicialProduct S T) d r z)=0 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | single z c =>
    have h := hφ (Finsupp.single z.1.2 1)
    rw [freeSimplicialBoundary_single,map_sum] at h
    rw [diagonalLeftBoundary,LinearMap.sum_apply,map_sum]
    have e (i : Fin (d+2)) : crossSlant S T d φ r (((-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ
          (diagonalLeftFace (simplicialProduct S T) d r i)) (Finsupp.single z c)) =
        (c*φ ((-1 : ℚ)^i.val • Finsupp.single (T.δ i z.1.2) 1)) • Finsupp.single z.2.1 1 := by
      rw [LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,map_smul,
        show diagonalLeftFace (simplicialProduct S T) d r i z=((simplicialProduct S T).δ i z.1,z.2) from rfl,
        crossSlant_single,smul_smul,smul_smul,map_smul,smul_eq_mul,
        show ((simplicialProduct S T).δ i z.1).2=T.δ i z.1.2 from rfl]
      congr 1
      ring
    rw [Finset.sum_congr rfl (fun i _ => e i),←Finset.sum_smul,←Finset.mul_sum,h,mul_zero,zero_smul]

theorem crossSlant_rightBoundary (r : ℕ) (z : simplicialPairChains (simplicialProduct S T) d (r+1)) :
    crossSlant S T d φ r (diagonalRightBoundary (simplicialProduct S T) d r z) =
      freeSimplicialBoundary S r (crossSlant S T d φ (r+1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | single z c =>
    have e (i : Fin (r+2)) : crossSlant S T d φ r (((-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ
          (diagonalRightFace (simplicialProduct S T) d r i)) (Finsupp.single z c)) =
        (c*φ (Finsupp.single z.1.2 1)) • ((-1 : ℚ)^i.val • Finsupp.single (S.δ i z.2.1) 1) := by
      rw [LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,map_smul,
        show diagonalRightFace (simplicialProduct S T) d r i z=(z.1,(simplicialProduct S T).δ i z.2) from rfl,
        crossSlant_single,show ((simplicialProduct S T).δ i z.2).1=S.δ i z.2.1 from rfl,smul_smul,smul_smul,
        smul_smul]
      congr 1
      ring
    rw [diagonalRightBoundary,LinearMap.sum_apply,map_sum,Finset.sum_congr rfl (fun i _ => e i),
      crossSlant_single,map_smul,map_smul,freeSimplicialBoundary_single,smul_smul,←Finset.smul_sum]

def pairTotalComponent (U : SSet.{0}) (p q n : ℕ) (h : p+q=n) : pairTotal U n →ₗ[ℚ] simplicialPairChains U p q where
  toFun z := z p q ⟨h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def capExchange (m r : ℕ) (h : d+r=m+1) :
    freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r :=
  crossSlant S T d φ r ∘ₗ pairTotalComponent (simplicialProduct S T) d r (m+1) h ∘ₗ
    awExchangeHomotopy (simplicialProduct S T) m

def capLeft (m r : ℕ) (h : d+r=m) :
    freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r :=
  crossSlant S T d φ r ∘ₗ alexanderWhitneyComponent (simplicialProduct S T) d r m h

def capRight (m r : ℕ) (h : d+r=m) :
    freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r :=
  crossSlant S T d φ r ∘ₗ pairTotalComponent (simplicialProduct S T) d r m h ∘ₗ
    pairTotalSwap (simplicialProduct S T) m ∘ₗ alexanderWhitneyTotal (simplicialProduct S T) m

theorem capExchange_boundary (hφ : ∀ x : freeSimplicialChain T (d+1), φ (freeSimplicialBoundary T d x)=0)
    (m r : ℕ) (h : d+r=m+1) (μ : freeSimplicialChain (simplicialProduct S T) (m+1)) :
    (-1 : ℚ)^d • freeSimplicialBoundary S r (capExchange S T d φ (m+1) (r+1) (by omega) μ) +
        capExchange S T d φ m r h (freeSimplicialBoundary (simplicialProduct S T) m μ) =
      capLeft S T d φ (m+1) r h μ-capRight S T d φ (m+1) r h μ := by
  have e := congrArg (fun z : pairTotal (simplicialProduct S T) (m+1) => crossSlant S T d φ r (z d r ⟨h⟩))
    (awExchangeHomotopy_boundary m (simplicialProduct S T) μ)
  change crossSlant S T d φ r ((diagonalLeftBoundary (simplicialProduct S T) d r
        (awExchangeHomotopy (simplicialProduct S T) (m+1) μ (d+1) r ⟨by omega⟩) +
      (-1 : ℚ)^d • diagonalRightBoundary (simplicialProduct S T) d r
        (awExchangeHomotopy (simplicialProduct S T) (m+1) μ d (r+1) ⟨by omega⟩)) +
      awExchangeHomotopy (simplicialProduct S T) m (freeSimplicialBoundary (simplicialProduct S T) m μ) d r ⟨h⟩) =
    crossSlant S T d φ r (alexanderWhitneyComponent (simplicialProduct S T) d r (m+1) h μ -
      pairTotalSwap (simplicialProduct S T) (m+1) (alexanderWhitneyTotal (simplicialProduct S T) (m+1) μ) d r ⟨h⟩) at e
  rw [map_add,map_add,map_sub,map_smul,crossSlant_leftBoundary S T d φ hφ,zero_add,
    crossSlant_rightBoundary] at e
  exact e

theorem capExchange_zero (m r : ℕ) (h : d+r=m+1) (hm : m=0)
    (μ : freeSimplicialChain (simplicialProduct S T) m) : capExchange S T d φ m r h μ=0 := by
  subst hm
  change crossSlant S T d φ r (awExchangeHomotopy (simplicialProduct S T) 0 μ d r ⟨h⟩)=0
  rw [awExchangeHomotopy_zero]
  exact map_zero _

theorem capLeft_capRight_zero (m r : ℕ) (h : d+r=m) (hm : m=0)
    (μ : freeSimplicialChain (simplicialProduct S T) m) :
    capLeft S T d φ m r h μ=capRight S T d φ m r h μ := by
  subst hm
  have e := congrFun (congrFun (congrFun (awExchangeDifference_zero (simplicialProduct S T) μ) d) r) ⟨h⟩
  exact congrArg (crossSlant S T d φ r) (sub_eq_zero.mp e)

variable {S}

theorem crossSlant_natural {S' : SSet.{0}} (f : S ⟶ S') (r : ℕ)
    (z : simplicialPairChains (simplicialProduct S T) d r) :
    crossSlant S' T d φ r (Finsupp.lmapDomain ℚ ℚ (Prod.map ((simplicialProductMap f (𝟙 T)).app _)
        ((simplicialProductMap f (𝟙 T)).app _)) z) =
      freeSimplicialMap f r (crossSlant S T d φ r z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | single z c =>
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      show Prod.map ((simplicialProductMap f (𝟙 T)).app (op ⦋d⦌)) ((simplicialProductMap f (𝟙 T)).app (op ⦋r⦌)) z =
        ((simplicialProductMap f (𝟙 T)).app _ z.1,(simplicialProductMap f (𝟙 T)).app _ z.2) from rfl,
      crossSlant_single,crossSlant_single,map_smul,map_smul,freeSimplicialMap_single]
    rfl

end Slant

section Orbit

variable {G : Type} [Group G] {S B : SSet.{0}} {A : SimplicialGroupAction G S} {p : S ⟶ B}
  (P : FreeSimplicialOrbit A p) (T : SSet.{0}) (ρ : G → (S ⟶ S))
  (hρ : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌), (ρ g).app _ x = @SMul.smul G _ (A.action n).toSMul g x)

def orbitPairRight (A : SimplicialGroupAction G S) (a r : ℕ) (x : S _⦋a⦌) :
    freeSimplicialChain S r →ₗ[ℚ] diagonalOrbitChains A a r :=
  diagonalOrbitProject A a r ∘ₗ Finsupp.lmapDomain ℚ ℚ (fun y => (x,y))

theorem orbitPairRight_single (a r : ℕ) (x : S _⦋a⦌) (y : S _⦋r⦌) (c : ℚ) :
    orbitPairRight A a r x (Finsupp.single y c) = Finsupp.single (Quot.mk _ (x,y)) c := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single y c))=_
  rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single]

include hρ in
theorem orbitPairRight_smul (a r : ℕ) (g : G) (x : S _⦋a⦌) (y : freeSimplicialChain S r) :
    orbitPairRight A a r ((ρ g).app _ x) (freeSimplicialMap (ρ g) r y) = orbitPairRight A a r x y := by
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | single y c =>
    rw [freeSimplicialMap_single,orbitPairRight_single,orbitPairRight_single]
    refine congrArg (fun q => Finsupp.single q c) (Quot.sound ?_).symm
    exact ⟨g,Prod.ext (hρ a g x).symm (hρ r g y).symm⟩

def orbitCap (A : SimplicialGroupAction G S) (a m r n : ℕ) (h : a+m=n)
    (X : freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r) :
    freeSimplicialChain (simplicialProduct S T) n →ₗ[ℚ] diagonalOrbitChains A a r :=
  Finsupp.linearCombination ℚ (fun w => orbitPairRight A a r
    (simplexRestriction (simplicialProduct S T) 0 a n (by omega) w).1
    (X (Finsupp.single (simplexRestriction (simplicialProduct S T) a m n h.le w) 1)))

theorem orbitCap_single (a m r n : ℕ) (h : a+m=n)
    (X : freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r)
    (w : (simplicialProduct S T) _⦋n⦌) :
    orbitCap T A a m r n h X (Finsupp.single w 1) = orbitPairRight A a r
      (simplexRestriction (simplicialProduct S T) 0 a n (by omega) w).1
      (X (Finsupp.single (simplexRestriction (simplicialProduct S T) a m n h.le w) 1)) :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

include hρ in
theorem orbitCap_smul (a m r n : ℕ) (h : a+m=n)
    (X : freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r)
    (hX : ∀ (g : G) μ, X (freeSimplicialMap (simplicialProductMap (ρ g) (𝟙 T)) m μ) =
      freeSimplicialMap (ρ g) r (X μ)) (g : G) (x : S _⦋n⦌) (t : T _⦋n⦌) :
    orbitCap T A a m r n h X (Finsupp.single (@SMul.smul G _ (A.action n).toSMul g x,t) 1) =
      orbitCap T A a m r n h X (Finsupp.single (x,t) 1) := by
  have e : (@SMul.smul G _ (A.action n).toSMul g x,t) =
      (simplicialProductMap (ρ g) (𝟙 T)).app (op ⦋n⦌) (x,t) := Prod.ext (hρ n g x).symm rfl
  have hr (i j : ℕ) (hij : i+j ≤ n) :
      simplexRestriction (simplicialProduct S T) i j n hij ((simplicialProductMap (ρ g) (𝟙 T)).app _ (x,t)) =
        (simplicialProductMap (ρ g) (𝟙 T)).app _ (simplexRestriction (simplicialProduct S T) i j n hij (x,t)) :=
    (NatTrans.naturality_apply (simplicialProductMap (ρ g) (𝟙 T)) _ _).symm
  rw [e,orbitCap_single,orbitCap_single,hr,hr,←freeSimplicialMap_single,hX]
  exact orbitPairRight_smul ρ hρ a r g _ _

def orbitLift (n : ℕ) : freeSimplicialChain (simplicialProduct B T) n →ₗ[ℚ]
    freeSimplicialChain (simplicialProduct S T) n :=
  Finsupp.lmapDomain ℚ ℚ (fun w => (orbitSection P n w.1,w.2))

theorem orbitLift_single (n : ℕ) (w : (simplicialProduct B T) _⦋n⦌) (c : ℚ) :
    orbitLift P T n (Finsupp.single w c) = Finsupp.single (orbitSection P n w.1,w.2) c :=
  Finsupp.mapDomain_single

theorem orbitLift_boundary {M : Type*} [AddCommGroup M] [Module ℚ M] (n : ℕ)
    (F : freeSimplicialChain (simplicialProduct S T) n →ₗ[ℚ] M)
    (hF : ∀ (g : G) (x : S _⦋n⦌) (t : T _⦋n⦌),
      F (Finsupp.single (@SMul.smul G _ (A.action n).toSMul g x,t) 1) = F (Finsupp.single (x,t) 1))
    (c : freeSimplicialChain (simplicialProduct B T) (n+1)) :
    F (freeSimplicialBoundary (simplicialProduct S T) n (orbitLift P T (n+1) c)) =
      F (orbitLift P T n (freeSimplicialBoundary (simplicialProduct B T) n c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | single w c =>
    rw [orbitLift_single,freeSimplicialBoundary_single,freeSimplicialBoundary_single,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,map_smul,orbitLift_single]
    refine congrArg ((-1 : ℚ)^i.val • ·) ?_
    have he : p.app _ (S.δ i (orbitSection P (n+1) w.1)) =
        p.app _ (orbitSection P n (B.δ i w.1)) := by
      rw [orbitSection_apply]
      exact (NatTrans.naturality_apply p _ _).trans (congrArg (B.δ i) (orbitSection_apply P (n+1) w.1))
    obtain ⟨g,hg⟩ := P.orbit n _ _ he
    have hs (x : S _⦋n⦌) (t : T _⦋n⦌) (r : ℚ) : F (Finsupp.single (x,t) r)=r • F (Finsupp.single (x,t) 1) := by
      rw [←map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
    change F (Finsupp.single (S.δ i (orbitSection P (n+1) w.1),T.δ i w.2) c) =
      F (Finsupp.single (orbitSection P n (B.δ i w.1),T.δ i w.2) c)
    rw [hs,hs (orbitSection P n (B.δ i w.1)),←hg,hF]

theorem orbitCap_boundary (a m r n : ℕ) (h : a+m=n)
    (X : freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r)
    (w : freeSimplicialChain (simplicialProduct S T) (n+1)) :
    orbitCap T A a m r n h X (freeSimplicialBoundary (simplicialProduct S T) n w) =
      diagonalOrbitLeftBoundary A a r (orbitCap T A (a+1) m r (n+1) (by omega) X w) +
        (-1 : ℚ)^a • orbitCap T A a (m+1) r (n+1) (by omega)
          (X ∘ₗ freeSimplicialBoundary (simplicialProduct S T) m) w := by
  let U := simplicialProduct S T
  let Φ (i j : ℕ) (Y : freeSimplicialChain U j →ₗ[ℚ] freeSimplicialChain S r) :
      simplicialPairChains U i j →ₗ[ℚ] diagonalOrbitChains A i r :=
    Finsupp.linearCombination ℚ (fun v => orbitPairRight A i r v.1.1 (Y (Finsupp.single v.2 1)))
  have hΦ (i j : ℕ) (Y : freeSimplicialChain U j →ₗ[ℚ] freeSimplicialChain S r) (u : U _⦋i⦌) (v : U _⦋j⦌) :
      Φ i j Y (Finsupp.single (u,v) 1)=orbitPairRight A i r u.1 (Y (Finsupp.single v 1)) :=
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  have hc (i j k : ℕ) (hij : i+j=k) (Y : freeSimplicialChain U j →ₗ[ℚ] freeSimplicialChain S r)
      (z : freeSimplicialChain U k) :
      orbitCap T A i j r k hij Y z=Φ i j Y (alexanderWhitneyComponent U i j k hij z) := by
    have e : orbitCap T A i j r k hij Y=Φ i j Y ∘ₗ alexanderWhitneyComponent U i j k hij := by
      refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
      change orbitCap T A i j r k hij Y (Finsupp.single v 1) =
        Φ i j Y (Finsupp.mapDomain _ (Finsupp.single v 1))
      rw [orbitCap_single,Finsupp.mapDomain_single]
      exact (hΦ i j Y _ _).symm
    exact LinearMap.congr_fun e z
  have hl (z : simplicialPairChains U (a+1) m) :
      Φ a m X (diagonalLeftBoundary U a m z) = diagonalOrbitLeftBoundary A a r (Φ (a+1) m X z) := by
    have e : Φ a m X ∘ₗ diagonalLeftBoundary U a m =
        diagonalOrbitLeftBoundary A a r ∘ₗ Φ (a+1) m X := by
      refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
      change Φ a m X (diagonalLeftBoundary U a m (Finsupp.single v 1)) =
        diagonalOrbitLeftBoundary A a r (Φ (a+1) m X (Finsupp.single v 1))
      rw [hΦ (a+1) m X v.1 v.2,diagonalLeftBoundary,diagonalOrbitLeftBoundary,LinearMap.sum_apply,
        LinearMap.sum_apply,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,Finsupp.lmapDomain_apply,Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single,show diagonalLeftFace U a m i v=(U.δ i v.1,v.2) from rfl,hΦ]
      refine congrArg ((-1 : ℚ)^i.val • ·) ?_
      have eo : orbitPairRight A a r (U.δ i v.1).1 =
          Finsupp.lmapDomain ℚ ℚ (diagonalOrbitLeftFace A a r i) ∘ₗ orbitPairRight A (a+1) r v.1.1 := by
        refine Finsupp.lhom_ext fun y c => ?_
        change _=Finsupp.mapDomain _ (orbitPairRight A (a+1) r v.1.1 (Finsupp.single y c))
        rw [orbitPairRight_single,orbitPairRight_single,Finsupp.mapDomain_single]
        rfl
      exact LinearMap.congr_fun eo _
    exact LinearMap.congr_fun e z
  have hr (z : simplicialPairChains U a (m+1)) :
      Φ a m X (diagonalRightBoundary U a m z) =
        Φ a (m+1) (X ∘ₗ freeSimplicialBoundary U m) z := by
    have e : Φ a m X ∘ₗ diagonalRightBoundary U a m = Φ a (m+1) (X ∘ₗ freeSimplicialBoundary U m) := by
      refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
      change Φ a m X (diagonalRightBoundary U a m (Finsupp.single v 1)) =
        Φ a (m+1) (X ∘ₗ freeSimplicialBoundary U m) (Finsupp.single v 1)
      rw [hΦ a (m+1) _ v.1 v.2,LinearMap.comp_apply,freeSimplicialBoundary_single,diagonalRightBoundary,
        LinearMap.sum_apply,map_sum,map_sum,map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
        show diagonalRightFace U a m i v=(v.1,U.δ i v.2) from rfl,hΦ,map_smul,map_smul]
    exact LinearMap.congr_fun e z
  have hb := alexanderWhitneyTotal_boundary U n w
  have hbc : alexanderWhitneyComponent U a m n h (freeSimplicialBoundary U n w) =
      diagonalLeftBoundary U a m (alexanderWhitneyComponent U (a+1) m (n+1) (by omega) w) +
        (-1 : ℚ)^a • diagonalRightBoundary U a m (alexanderWhitneyComponent U a (m+1) (n+1) (by omega) w) :=
    congrFun (congrFun (congrFun hb a) m) ⟨h⟩
  rw [hc a m n h,hbc,map_add,map_smul,hl,hr,hc (a+1) m (n+1) (by omega),hc a (m+1) (n+1) (by omega)]

theorem orbitCap_rightBoundary (a m r n : ℕ) (h : a+m=n)
    (X : freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S (r+1))
    (w : freeSimplicialChain (simplicialProduct S T) n) :
    diagonalOrbitRightBoundary A a r (orbitCap T A a m (r+1) n h X w) =
      orbitCap T A a m r n h (freeSimplicialBoundary S r ∘ₗ X) w := by
  have e : diagonalOrbitRightBoundary A a r ∘ₗ orbitCap T A a m (r+1) n h X =
      orbitCap T A a m r n h (freeSimplicialBoundary S r ∘ₗ X) := by
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    change diagonalOrbitRightBoundary A a r (orbitCap T A a m (r+1) n h X (Finsupp.single v 1)) =
      orbitCap T A a m r n h (freeSimplicialBoundary S r ∘ₗ X) (Finsupp.single v 1)
    rw [orbitCap_single,orbitCap_single,LinearMap.comp_apply]
    have eo (x : S _⦋a⦌) : diagonalOrbitRightBoundary A a r ∘ₗ orbitPairRight A a (r+1) x =
        orbitPairRight A a r x ∘ₗ freeSimplicialBoundary S r := by
      refine Finsupp.lhom_ext fun y c => ?_
      change diagonalOrbitRightBoundary A a r (orbitPairRight A a (r+1) x (Finsupp.single y c)) =
        orbitPairRight A a r x (freeSimplicialBoundary S r (Finsupp.single y c))
      rw [orbitPairRight_single,freeSimplicialBoundary_single,map_sum,diagonalOrbitRightBoundary,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,map_smul,
        orbitPairRight_single]
      rfl
    exact LinearMap.congr_fun (eo _) _
  exact LinearMap.congr_fun e w

theorem orbitCap_add (a m r n : ℕ) (h : a+m=n)
    (X Y : freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r)
    (w : freeSimplicialChain (simplicialProduct S T) n) :
    orbitCap T A a m r n h (X+Y) w=orbitCap T A a m r n h X w+orbitCap T A a m r n h Y w := by
  have e : orbitCap T A a m r n h (X+Y)=orbitCap T A a m r n h X+orbitCap T A a m r n h Y := by
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    change orbitCap T A a m r n h (X+Y) (Finsupp.single v 1) =
      orbitCap T A a m r n h X (Finsupp.single v 1)+orbitCap T A a m r n h Y (Finsupp.single v 1)
    rw [orbitCap_single,orbitCap_single,orbitCap_single,LinearMap.add_apply,map_add]
  exact LinearMap.congr_fun e w

theorem orbitCap_scalar (a m r n : ℕ) (h : a+m=n) (c : ℚ)
    (X : freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r)
    (w : freeSimplicialChain (simplicialProduct S T) n) :
    orbitCap T A a m r n h (c • X) w=c • orbitCap T A a m r n h X w := by
  have e : orbitCap T A a m r n h (c • X)=c • orbitCap T A a m r n h X := by
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    change orbitCap T A a m r n h (c • X) (Finsupp.single v 1) = c • orbitCap T A a m r n h X (Finsupp.single v 1)
    rw [orbitCap_single,orbitCap_single,LinearMap.smul_apply,map_smul]
  exact LinearMap.congr_fun e w

include hρ in
theorem capExchange_equivariant (d : ℕ) (φ : freeSimplicialChain T d →ₗ[ℚ] ℚ) (m r : ℕ) (h : d+r=m+1)
    (g : G) (μ : freeSimplicialChain (simplicialProduct S T) m) :
    capExchange S T d φ m r h (freeSimplicialMap (simplicialProductMap (ρ g) (𝟙 T)) m μ) =
      freeSimplicialMap (ρ g) r (capExchange S T d φ m r h μ) := by
  have _ := hρ
  have e := congrFun (congrFun (congrFun
    (awExchangeHomotopy_natural (simplicialProductMap (ρ g) (𝟙 T)) m μ) d) r) ⟨h⟩
  exact (congrArg (crossSlant S T d φ r) e.symm).trans (crossSlant_natural T d φ (ρ g) r _)

def slantExchange (d : ℕ) (φ : freeSimplicialChain T d →ₗ[ℚ] ℚ) (a m r n : ℕ) (hm : d+r=m+1) (h : a+m=n) :
    freeSimplicialChain (simplicialProduct B T) n →ₗ[ℚ] diagonalOrbitChains A a r :=
  orbitCap T A a m r n h (capExchange S T d φ m r hm) ∘ₗ orbitLift P T n

def slantLeft (d : ℕ) (φ : freeSimplicialChain T d →ₗ[ℚ] ℚ) (a m r n : ℕ) (hm : d+r=m) (h : a+m=n) :
    freeSimplicialChain (simplicialProduct B T) n →ₗ[ℚ] diagonalOrbitChains A a r :=
  orbitCap T A a m r n h (capLeft S T d φ m r hm) ∘ₗ orbitLift P T n

def slantRight (d : ℕ) (φ : freeSimplicialChain T d →ₗ[ℚ] ℚ) (a m r n : ℕ) (hm : d+r=m) (h : a+m=n) :
    freeSimplicialChain (simplicialProduct B T) n →ₗ[ℚ] diagonalOrbitChains A a r :=
  orbitCap T A a m r n h (capRight S T d φ m r hm) ∘ₗ orbitLift P T n

variable (d : ℕ) (φ : freeSimplicialChain T d →ₗ[ℚ] ℚ) (k n : ℕ) (hn : n=k+d)

def slantHomotopyFamily (c : freeSimplicialChain (simplicialProduct B T) n) : pairOrbitTotal A (k+1) :=
  fun a r hr => if h : a ≤ n then
    (-1 : ℚ)^(a+d*r) • slantExchange P T d φ a (n-a) r n (by have := hr.down; omega) (by omega) c
  else 0

def slantLeftFamily (c : freeSimplicialChain (simplicialProduct B T) n) : pairOrbitTotal A k :=
  fun a r hr => (-1 : ℚ)^(d*r) •
    slantLeft P T d φ a (d+r) r n rfl (by have := hr.down; omega) c

def slantRightFamily (c : freeSimplicialChain (simplicialProduct B T) n) : pairOrbitTotal A k :=
  fun a r hr => (-1 : ℚ)^(d*r) •
    slantRight P T d φ a (d+r) r n rfl (by have := hr.down; omega) c

include hρ hn in
theorem slantHomotopyFamily_boundary
    (hφ : ∀ x : freeSimplicialChain T (d+1), φ (freeSimplicialBoundary T d x)=0)
    (c : freeSimplicialChain (simplicialProduct B T) n)
    (hc : ∀ j, ∀ h : n=j+1, freeSimplicialBoundary (simplicialProduct B T) j (h ▸ c)=0) :
    pairOrbitTotalBoundary A k (slantHomotopyFamily P T d φ k n hn c) =
      slantLeftFamily P T d φ k n hn c-slantRightFamily P T d φ k n hn c := by
  funext a r hr
  have har := hr.down
  change diagonalOrbitLeftBoundary A a r (slantHomotopyFamily P T d φ k n hn c (a+1) r ⟨by omega⟩) +
      (-1 : ℚ)^a • diagonalOrbitRightBoundary A a r
        (slantHomotopyFamily P T d φ k n hn c a (r+1) ⟨by omega⟩) =
    slantLeftFamily P T d φ k n hn c a r hr-slantRightFamily P T d φ k n hn c a r hr
  have ha : a ≤ n := by omega
  unfold slantLeftFamily slantRightFamily
  have e₂ : slantHomotopyFamily P T d φ k n hn c a (r+1) ⟨by omega⟩ =
      (-1 : ℚ)^(a+d*(r+1)) • slantExchange P T d φ a (n-a) (r+1) n (by omega) (by omega) c :=
    dite_eq_left ha
  rw [e₂]
  by_cases hm : n-a=0
  case pos =>
    have hd : d=0 := by omega
    have hr0 : r=0 := by omega
    have han : ¬a+1 ≤ n := by omega
    have e₁ : slantHomotopyFamily P T d φ k n hn c (a+1) r ⟨by omega⟩=0 := dite_eq_right han
    have h0 : slantExchange P T d φ a (n-a) (r+1) n (by omega) (by omega) c=0 := by
      change orbitCap T A a (n-a) (r+1) n (by omega) (capExchange S T d φ (n-a) (r+1) (by omega))
        (orbitLift P T n c)=0
      have z : capExchange S T d φ (n-a) (r+1) (by omega)=0 :=
        LinearMap.ext (capExchange_zero S T d φ (n-a) (r+1) _ hm)
      rw [z]
      have z' := orbitCap_scalar (A:=A) T a (n-a) (r+1) n (by omega) 0 0 (orbitLift P T n c)
      rwa [zero_smul,zero_smul] at z'
    have h1 : slantLeft P T d φ a (d+r) r n rfl (by omega) c =
        slantRight P T d φ a (d+r) r n rfl (by omega) c := by
      have z : capLeft S T d φ (d+r) r rfl=capRight S T d φ (d+r) r rfl :=
        LinearMap.ext (capLeft_capRight_zero S T d φ (d+r) r rfl (by omega))
      unfold slantLeft slantRight
      rw [z]
    simp only [e₁,h0,h1,sub_self,smul_zero,map_zero,add_zero]
  case neg =>
    obtain ⟨m,hm⟩ : ∃ m, n-a=m+1 := Nat.exists_eq_succ_of_ne_zero hm
    obtain ⟨n0,rfl⟩ : ∃ n0, n=n0+1 := ⟨a+m,by omega⟩
    have hdr : d+r=m+1 := by omega
    have e₁ : slantHomotopyFamily P T d φ k (n0+1) hn c (a+1) r ⟨by omega⟩ =
        (-1 : ℚ)^(a+1+d*r) • slantExchange P T d φ (a+1) m r (n0+1) hdr (by omega) c := by
      have han : a+1 ≤ n0+1 := by omega
      refine (dite_eq_left han).trans ?_
      have e : n0+1-(a+1)=m := by omega
      subst e
      rfl
    have gL (q : ℕ) (hq : q=m+1) (h₁ : d+r=q) (h₂ : a+q=n0+1) :
        slantLeft P T d φ a q r (n0+1) h₁ h₂ c =
          orbitCap T A a (m+1) r (n0+1) (by omega) (capLeft S T d φ (m+1) r hdr) (orbitLift P T (n0+1) c) := by
      subst hq
      rfl
    have gR (q : ℕ) (hq : q=m+1) (h₁ : d+r=q) (h₂ : a+q=n0+1) :
        slantRight P T d φ a q r (n0+1) h₁ h₂ c =
          orbitCap T A a (m+1) r (n0+1) (by omega) (capRight S T d φ (m+1) r hdr) (orbitLift P T (n0+1) c) := by
      subst hq
      rfl
    have hL := gL (d+r) hdr rfl (by omega)
    have hR := gR (d+r) hdr rfl (by omega)
    rw [e₁,hL,hR]
    let w := orbitLift P T (n0+1) c
    let K := capExchange S T d φ m r hdr
    let Y := orbitCap T A a (m+1) r (n0+1) (by omega) (K ∘ₗ freeSimplicialBoundary (simplicialProduct S T) m) w
    have h1 : diagonalOrbitLeftBoundary A a r
        (orbitCap T A (a+1) m r (n0+1) (by omega) K w) = -((-1 : ℚ)^a • Y) := by
      have hz : orbitCap T A a m r n0 (by omega) K
          (freeSimplicialBoundary (simplicialProduct S T) n0 w)=0 := by
        refine (orbitLift_boundary P T n0 (orbitCap T A a m r n0 (by omega) K)
          (orbitCap_smul T ρ hρ a m r n0 (by omega) K (capExchange_equivariant T ρ hρ d φ m r hdr)) c).trans ?_
        have h0 : freeSimplicialBoundary (simplicialProduct B T) n0 c=0 := hc n0 rfl
        rw [h0,map_zero,map_zero]
      rw [orbitCap_boundary] at hz
      exact eq_neg_of_add_eq_zero_left hz
    have h2 : diagonalOrbitRightBoundary A a r
        (orbitCap T A a (m+1) (r+1) (n0+1) (by omega) (capExchange S T d φ (m+1) (r+1) (by omega)) w) =
        (-1 : ℚ)^d • (orbitCap T A a (m+1) r (n0+1) (by omega) (capLeft S T d φ (m+1) r hdr) w -
          orbitCap T A a (m+1) r (n0+1) (by omega) (capRight S T d φ (m+1) r hdr) w - Y) := by
      rw [orbitCap_rightBoundary]
      have e : freeSimplicialBoundary S r ∘ₗ capExchange S T d φ (m+1) (r+1) (by omega) =
          (-1 : ℚ)^d • (capLeft S T d φ (m+1) r hdr+(-1 : ℚ) • capRight S T d φ (m+1) r hdr+
            (-1 : ℚ) • (K ∘ₗ freeSimplicialBoundary (simplicialProduct S T) m)) := by
        refine LinearMap.ext fun μ => ?_
        have h := capExchange_boundary S T d φ hφ m r hdr μ
        have hs : (-1 : ℚ)^d*(-1 : ℚ)^d=1 := by rw [←mul_pow,neg_one_mul,neg_neg,one_pow]
        have h' := congrArg (fun z => (-1 : ℚ)^d • z) (eq_sub_of_add_eq h)
        simp only [smul_smul,hs,one_smul] at h'
        refine h'.trans (congrArg ((-1 : ℚ)^d • ·) ?_)
        simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,neg_one_smul]
        rw [←sub_eq_add_neg,←sub_eq_add_neg]
      rw [e,orbitCap_scalar,orbitCap_add,orbitCap_add,orbitCap_scalar,orbitCap_scalar,neg_one_smul,
        neg_one_smul,←sub_eq_add_neg,←sub_eq_add_neg]
    have h3 : slantExchange P T d φ a (n0+1-a) (r+1) (n0+1) (by omega) (by omega) c =
        orbitCap T A a (m+1) (r+1) (n0+1) (by omega) (capExchange S T d φ (m+1) (r+1) (by omega)) w := by
      have gen (q : ℕ) (hq : q=m+1) (h₁ : d+(r+1)=q+1) (h₂ : a+q=n0+1) :
          slantExchange P T d φ a q (r+1) (n0+1) h₁ h₂ c =
            orbitCap T A a (m+1) (r+1) (n0+1) (by omega) (capExchange S T d φ (m+1) (r+1) (by omega)) w := by
        subst hq
        rfl
      exact gen _ hm _ _
    have h4 : slantExchange P T d φ (a+1) m r (n0+1) hdr (by omega) c =
        orbitCap T A (a+1) m r (n0+1) (by omega) K w := rfl
    rw [h3,h4,map_smul,map_smul,h1,h2]
    have s₁ : (-1 : ℚ)^(a+1+d*r) = -((-1 : ℚ)^a*(-1 : ℚ)^(d*r)) := by
      rw [pow_add,pow_add,pow_one]
      ring
    have s₂ : (-1 : ℚ)^a*((-1 : ℚ)^(a+d*(r+1))*(-1 : ℚ)^d)=(-1 : ℚ)^(d*r) := by
      have e : a+(a+d*(r+1))+d=d*r+2*(a+d) := by ring
      rw [←pow_add,←pow_add,←add_assoc,e,pow_add,pow_mul (-1 : ℚ) 2,neg_one_sq,one_pow,mul_one]
    have s₃ : (-1 : ℚ)^a*(-1 : ℚ)^(d*r)*(-1 : ℚ)^a=(-1 : ℚ)^(d*r) := by
      rw [mul_comm ((-1 : ℚ)^a),mul_assoc,←mul_pow,neg_one_mul,neg_neg,one_pow,mul_one]
    have s₄ : (-1 : ℚ)^a*(-1 : ℚ)^(a+d*(r+1))*(-1 : ℚ)^d=(-1 : ℚ)^(d*r) := (mul_assoc _ _ _).trans s₂
    rw [s₁,neg_smul,smul_neg,neg_neg,smul_smul,smul_smul,smul_smul]
    rw [s₃,s₄,←smul_add,add_sub_cancel,smul_sub]

end Orbit

end Novikov
