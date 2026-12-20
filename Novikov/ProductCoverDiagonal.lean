module

public import Novikov.ProductSlantHomotopy
public import Novikov.ProductCoverModel
public import Novikov.ChainHomologyBasis
public import Novikov.FormTensorStructure
public import Novikov.AWCrossChainHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Opposite HomologicalComplex Novikov.AdditiveAdjoint
open scoped Simplicial Classical

namespace Novikov

section Capping

variable (B T : SSet.{0}) (d : ℕ) (φ : freeSimplicialChain T d →ₗ[ℚ] ℚ)

def capBackPair (m : ℕ) :
    simplicialPairChains (simplicialProduct B T) m d →ₗ[ℚ] freeSimplicialChain (simplicialProduct B T) m :=
  Finsupp.linearCombination ℚ (fun v => φ (Finsupp.single v.2.2 1) • Finsupp.single v.1 1)

theorem capBackPair_single (m : ℕ) (u : (simplicialProduct B T) _⦋m⦌) (v : (simplicialProduct B T) _⦋d⦌) :
    capBackPair B T d φ m (Finsupp.single (u,v) 1) = φ (Finsupp.single v.2 1) • Finsupp.single u 1 :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

def capBack (m n : ℕ) (h : m+d=n) :
    freeSimplicialChain (simplicialProduct B T) n →ₗ[ℚ] freeSimplicialChain (simplicialProduct B T) m :=
  capBackPair B T d φ m ∘ₗ alexanderWhitneyComponent (simplicialProduct B T) m d n h

theorem capBack_single (m n : ℕ) (h : m+d=n) (w : (simplicialProduct B T) _⦋n⦌) :
    capBack B T d φ m n h (Finsupp.single w 1) =
      φ (Finsupp.single (simplexRestriction (simplicialProduct B T) m d n h.le w).2 1) •
        Finsupp.single (simplexRestriction (simplicialProduct B T) 0 m n (by omega) w) 1 := by
  change capBackPair B T d φ m (Finsupp.mapDomain _ (Finsupp.single w 1))=_
  rw [Finsupp.mapDomain_single]
  exact capBackPair_single B T d φ m _ _

theorem capBack_boundary (hφ : ∀ x : freeSimplicialChain T (d+1), φ (freeSimplicialBoundary T d x)=0)
    (m n : ℕ) (h : m+d=n) (w : freeSimplicialChain (simplicialProduct B T) (n+1)) :
    freeSimplicialBoundary (simplicialProduct B T) m (capBack B T d φ (m+1) (n+1) (by omega) w) =
      capBack B T d φ m n h (freeSimplicialBoundary (simplicialProduct B T) n w) := by
  let U := simplicialProduct B T
  have hl (z : simplicialPairChains U (m+1) d) :
      capBackPair B T d φ m (diagonalLeftBoundary U m d z) =
        freeSimplicialBoundary U m (capBackPair B T d φ (m+1) z) := by
    have e : capBackPair B T d φ m ∘ₗ diagonalLeftBoundary U m d =
        freeSimplicialBoundary U m ∘ₗ capBackPair B T d φ (m+1) := by
      refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
      change capBackPair B T d φ m (diagonalLeftBoundary U m d (Finsupp.single v 1)) =
        freeSimplicialBoundary U m (capBackPair B T d φ (m+1) (Finsupp.single v 1))
      rw [capBackPair_single B T d φ (m+1) v.1 v.2,map_smul,freeSimplicialBoundary_single,
        diagonalLeftBoundary,LinearMap.sum_apply,map_sum,Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
        show diagonalLeftFace U m d i v=(U.δ i v.1,v.2) from rfl,capBackPair_single,smul_comm]
    exact LinearMap.congr_fun e z
  have hr (z : simplicialPairChains U m (d+1)) :
      capBackPair B T d φ m (diagonalRightBoundary U m d z)=0 := by
    have e : capBackPair B T d φ m ∘ₗ diagonalRightBoundary U m d=0 := by
      refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
      change capBackPair B T d φ m (diagonalRightBoundary U m d (Finsupp.single v 1))=0
      have h0 := hφ (Finsupp.single v.2.2 1)
      rw [freeSimplicialBoundary_single,map_sum] at h0
      rw [diagonalRightBoundary,LinearMap.sum_apply,map_sum]
      have he (i : Fin (d+2)) : capBackPair B T d φ m (((-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ
            (diagonalRightFace U m d i)) (Finsupp.single v 1)) =
          φ ((-1 : ℚ)^i.val • Finsupp.single (T.δ i v.2.2) 1) • Finsupp.single v.1 1 := by
        rw [LinearMap.smul_apply,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
          show diagonalRightFace U m d i v=(v.1,U.δ i v.2) from rfl,capBackPair_single,smul_smul,map_smul,
          smul_eq_mul]
        rfl
      rw [Finset.sum_congr rfl (fun i _ => he i),←Finset.sum_smul,h0,zero_smul]
    exact LinearMap.congr_fun e z
  have hbc : alexanderWhitneyComponent U m d n h (freeSimplicialBoundary U n w) =
      diagonalLeftBoundary U m d (alexanderWhitneyComponent U (m+1) d (n+1) (by omega) w) +
        (-1 : ℚ)^m • diagonalRightBoundary U m d (alexanderWhitneyComponent U m (d+1) (n+1) (by omega) w) :=
    congrFun (congrFun (congrFun (alexanderWhitneyTotal_boundary U n w) m) d) ⟨h⟩
  change _ = capBackPair B T d φ m (alexanderWhitneyComponent U m d n h (freeSimplicialBoundary U n w))
  rw [hbc,map_add,map_smul,hl,hr,smul_zero,add_zero]
  rfl

end Capping

section Cup

variable (T : SSet.{0}) (p q : ℕ) (φ : freeSimplicialChain T p →ₗ[ℚ] ℚ) (ψ : freeSimplicialChain T q →ₗ[ℚ] ℚ)

def cupPairEval : simplicialPairChains T p q →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun v => φ (Finsupp.single v.1 1)*ψ (Finsupp.single v.2 1))

theorem cupPairEval_single (x : T _⦋p⦌) (y : T _⦋q⦌) :
    cupPairEval T p q φ ψ (Finsupp.single (x,y) 1)=φ (Finsupp.single x 1)*ψ (Finsupp.single y 1) :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

def cupChainEval (r : ℕ) : freeSimplicialChain T r →ₗ[ℚ] ℚ :=
  if h : p+q=r then cupPairEval T p q φ ψ ∘ₗ alexanderWhitneyComponent T p q r h else 0

theorem cupChainEval_single (r : ℕ) (h : p+q=r) (x : T _⦋r⦌) :
    cupChainEval T p q φ ψ r (Finsupp.single x 1) =
      φ (Finsupp.single (simplexRestriction T 0 p r (by omega) x) 1) *
        ψ (Finsupp.single (simplexRestriction T p q r h.le x) 1) := by
  rw [cupChainEval,dite_eq_left h]
  change cupPairEval T p q φ ψ (Finsupp.mapDomain _ (Finsupp.single x 1))=_
  rw [Finsupp.mapDomain_single]
  exact cupPairEval_single T p q φ ψ _ _

theorem cupChainEval_boundary (hφ : ∀ x : freeSimplicialChain T (p+1), φ (freeSimplicialBoundary T p x)=0)
    (hψ : ∀ x : freeSimplicialChain T (q+1), ψ (freeSimplicialBoundary T q x)=0)
    (r : ℕ) (w : freeSimplicialChain T (r+1)) :
    cupChainEval T p q φ ψ r (freeSimplicialBoundary T r w)=0 := by
  by_cases h : p+q=r
  swap
  · rw [cupChainEval,dite_eq_right h,LinearMap.zero_apply]
  have hl (z : simplicialPairChains T (p+1) q) : cupPairEval T p q φ ψ (diagonalLeftBoundary T p q z)=0 := by
    have e : cupPairEval T p q φ ψ ∘ₗ diagonalLeftBoundary T p q=0 := by
      refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
      change cupPairEval T p q φ ψ (diagonalLeftBoundary T p q (Finsupp.single v 1))=0
      have h0 := hφ (Finsupp.single v.1 1)
      rw [freeSimplicialBoundary_single,map_sum] at h0
      rw [diagonalLeftBoundary,LinearMap.sum_apply,map_sum]
      have he (i : Fin (p+2)) : cupPairEval T p q φ ψ (((-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ
            (diagonalLeftFace T p q i)) (Finsupp.single v 1)) =
          φ ((-1 : ℚ)^i.val • Finsupp.single (T.δ i v.1) 1)*ψ (Finsupp.single v.2 1) := by
        rw [LinearMap.smul_apply,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
          show diagonalLeftFace T p q i v=(T.δ i v.1,v.2) from rfl,cupPairEval_single,map_smul,smul_eq_mul,
          smul_eq_mul,mul_assoc]
      rw [Finset.sum_congr rfl (fun i _ => he i),←Finset.sum_mul,h0,zero_mul]
    exact LinearMap.congr_fun e z
  have hr (z : simplicialPairChains T p (q+1)) : cupPairEval T p q φ ψ (diagonalRightBoundary T p q z)=0 := by
    have e : cupPairEval T p q φ ψ ∘ₗ diagonalRightBoundary T p q=0 := by
      refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
      change cupPairEval T p q φ ψ (diagonalRightBoundary T p q (Finsupp.single v 1))=0
      have h0 := hψ (Finsupp.single v.2 1)
      rw [freeSimplicialBoundary_single,map_sum] at h0
      rw [diagonalRightBoundary,LinearMap.sum_apply,map_sum]
      have he (i : Fin (q+2)) : cupPairEval T p q φ ψ (((-1 : ℚ)^i.val • Finsupp.lmapDomain ℚ ℚ
            (diagonalRightFace T p q i)) (Finsupp.single v 1)) =
          φ (Finsupp.single v.1 1)*ψ ((-1 : ℚ)^i.val • Finsupp.single (T.δ i v.2) 1) := by
        rw [LinearMap.smul_apply,map_smul,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
          show diagonalRightFace T p q i v=(v.1,T.δ i v.2) from rfl,cupPairEval_single,map_smul,smul_eq_mul,
          smul_eq_mul,mul_left_comm]
      rw [Finset.sum_congr rfl (fun i _ => he i),←Finset.mul_sum,h0,mul_zero]
    exact LinearMap.congr_fun e z
  have hbc : alexanderWhitneyComponent T p q r h (freeSimplicialBoundary T r w) =
      diagonalLeftBoundary T p q (alexanderWhitneyComponent T (p+1) q (r+1) (by omega) w) +
        (-1 : ℚ)^p • diagonalRightBoundary T p q (alexanderWhitneyComponent T p (q+1) (r+1) (by omega) w) :=
    congrFun (congrFun (congrFun (alexanderWhitneyTotal_boundary T r w) p) q) ⟨h⟩
  rw [cupChainEval,dite_eq_left h,LinearMap.comp_apply,hbc,map_add,map_smul,hl,hr,smul_zero,add_zero]

end Cup

section Orbit

variable {G : Type} [Group G] {S B : SSet.{0}} {A : SimplicialGroupAction G S} {p : S ⟶ B}
  (P : FreeSimplicialOrbit A p) (T : SSet.{0})

include P in
theorem productFirstOrbit : FreeSimplicialOrbit (productFirstAction A T) (simplicialProductMap p (𝟙 T)) where
  surjective n y := by
    obtain ⟨x,hx⟩ := P.surjective n y.1
    exact ⟨(x,y.2),Prod.ext hx rfl⟩
  equivariant n g x := Prod.ext (P.equivariant n g x.1) rfl
  orbit n x y h := by
    obtain ⟨g,hg⟩ := P.orbit n x.1 y.1 (congrArg Prod.fst h)
    exact ⟨g,Prod.ext hg (congrArg Prod.snd h).symm⟩
  free n x g h e := P.free n x.1 g h (congrArg Prod.fst e)

end Orbit

section Start

theorem simplexRestriction_start (T : SSet.{0}) {a a' : ℕ} (e : a=a') (l n : ℕ) (h : a+l≤n) (x : T _⦋n⦌) :
    simplexRestriction T a l n h x = simplexRestriction T a' l n (e ▸ h) x := by
  subst e
  rfl

end Start

section Cycle

variable (Bs T : SSet.{0})

def tensorSlant (e : ℕ) (β : freeSimplicialChain T e →ₗ[ℚ] ℚ) (k n : ℕ) (h : k+e=n) :
    tensorTotal Bs T n →ₗ[ℚ] freeSimplicialChain Bs k where
  toFun z := tensorContract Bs T k e β (z k e ⟨h⟩)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul (tensorContract Bs T k e β) _ _

theorem tensorContract_zero (k e : ℕ) (z : tensorPairChains Bs T k e) : tensorContract Bs T k e 0 z=0 := by
  have h : tensorContract Bs T k e 0=0 := by
    refine tensorPairChains_ext Bs T fun x y => ?_
    rw [tensorContract_single]
    exact zero_smul ℚ _
  exact LinearMap.congr_fun h z

theorem tensorSlant_boundary (e : ℕ) (β : freeSimplicialChain T e →ₗ[ℚ] ℚ)
    (hβ : ∀ x : freeSimplicialChain T (e+1), β (freeSimplicialBoundary T e x)=0)
    (k n : ℕ) (h : k+e=n) (z : tensorTotal Bs T (n+1)) :
    tensorSlant Bs T e β k n h (tensorTotalBoundary Bs T n z) =
      freeSimplicialBoundary Bs k (tensorSlant Bs T e β (k+1) (n+1) (by omega) z) := by
  have h0 : β.comp (freeSimplicialBoundary T e)=0 := LinearMap.ext hβ
  change tensorContract Bs T k e β (tensorLeftBoundary Bs T k e (z (k+1) e ⟨by omega⟩) +
      (-1 : ℚ)^k • tensorRightBoundary Bs T k e (z k (e+1) ⟨by omega⟩))=_
  rw [map_add,map_smul,tensorContract_leftBoundary,tensorContract_rightBoundary,h0,tensorContract_zero,
    smul_zero,add_zero]
  rfl

theorem capBack_fst (e : ℕ) (β : freeSimplicialChain T e →ₗ[ℚ] ℚ) (k n : ℕ) (h : k+e=n)
    (w : freeSimplicialChain (simplicialProduct Bs T) n) :
    freeSimplicialMap (simplicialProductFst Bs T) k (capBack Bs T e β k n h w) =
      tensorSlant Bs T e β k n h (tensorAlexanderWhitney Bs T n w) := by
  have hl : freeSimplicialMap (simplicialProductFst Bs T) k ∘ₗ capBack Bs T e β k n h =
      tensorSlant Bs T e β k n h ∘ₗ tensorAlexanderWhitney Bs T n := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    change freeSimplicialMap (simplicialProductFst Bs T) k (capBack Bs T e β k n h (Finsupp.single x 1)) =
      tensorContract Bs T k e β (Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single x 1)))
    rw [capBack_single,map_smul,freeSimplicialMap_single,Finsupp.mapDomain_single,Finsupp.mapDomain_single]
    exact (tensorContract_single Bs T k e β _ _).symm
  exact LinearMap.congr_fun hl w

theorem capBack_capBack (e₁ e₂ : ℕ) (φ : freeSimplicialChain T e₁ →ₗ[ℚ] ℚ) (ψ : freeSimplicialChain T e₂ →ₗ[ℚ] ℚ)
    (k m n : ℕ) (h₁ : k+e₁=m) (h₂ : m+e₂=n) (c : freeSimplicialChain (simplicialProduct Bs T) n) :
    capBack Bs T e₁ φ k m h₁ (capBack Bs T e₂ ψ m n h₂ c) =
      capBack Bs T (e₁+e₂) (cupChainEval T e₁ e₂ φ ψ (e₁+e₂)) k n (by omega) c := by
  have hl : capBack Bs T e₁ φ k m h₁ ∘ₗ capBack Bs T e₂ ψ m n h₂ =
      capBack Bs T (e₁+e₂) (cupChainEval T e₁ e₂ φ ψ (e₁+e₂)) k n (by omega) := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    change capBack Bs T e₁ φ k m h₁ (capBack Bs T e₂ ψ m n h₂ (Finsupp.single x 1)) =
      capBack Bs T (e₁+e₂) (cupChainEval T e₁ e₂ φ ψ (e₁+e₂)) k n (by omega) (Finsupp.single x 1)
    rw [capBack_single,map_smul,capBack_single,capBack_single,cupChainEval_single T e₁ e₂ φ ψ _ rfl,smul_smul]
    let U := simplicialProduct Bs T
    have a : (simplexRestriction U k e₁ m h₁.le (simplexRestriction U 0 m n (by omega) x)).2 =
        simplexRestriction T 0 e₁ (e₁+e₂) (by omega) (simplexRestriction U k (e₁+e₂) n (by omega) x).2 := by
      refine (congrArg Prod.snd (simplexRestriction_comp_interval U 0 k e₁ m n _ _ x)).trans ?_
      refine Eq.trans ?_ (simplexRestriction_comp_interval T k 0 e₁ (e₁+e₂) n _ _ x.2).symm
      exact simplexRestriction_start T (by omega) _ _ _ _
    have b : (simplexRestriction U m e₂ n h₂.le x).2 =
        simplexRestriction T e₁ e₂ (e₁+e₂) le_rfl (simplexRestriction U k (e₁+e₂) n (by omega) x).2 := by
      refine Eq.trans ?_ (simplexRestriction_comp_interval T k e₁ e₂ (e₁+e₂) n _ _ x.2).symm
      exact simplexRestriction_start T (by omega) _ _ _ _
    have c' : simplexRestriction U 0 k m (by omega) (simplexRestriction U 0 m n (by omega) x) =
        simplexRestriction U 0 k n (by omega) x :=
      (simplexRestriction_comp_interval U 0 0 k m n _ _ x).trans (by simp only [add_zero])
    rw [a,b,c',mul_comm]
  exact LinearMap.congr_fun hl c

theorem tensorAlexanderWhitney_cross (n : ℕ) (z : tensorTotal Bs T n)
    (hz : ∀ j, ∀ h : n=j+1, tensorTotalBoundary Bs T j (h ▸ z)=0) :
    tensorAlexanderWhitney Bs T n (simplicialCrossProduct Bs T n z) =
      z+tensorTotalBoundary Bs T n (awCrossHomotopy Bs T n z) := by
  have h : tensorTotalBoundary Bs T n (awCrossHomotopy Bs T n z) = awCrossDifference Bs T n z := by
    cases n with
    | zero => rw [awCrossHomotopy_zero,map_zero,awCrossDifference_zero]
    | succ j =>
      have e := awCrossHomotopy_boundary j Bs T z
      rw [show tensorTotalBoundary Bs T j z=0 from hz j rfl,map_zero,add_zero] at e
      exact e
  rw [h]
  exact (add_sub_cancel z _).symm

theorem tensorContract_pureChain (p e : ℕ) (β : freeSimplicialChain T e →ₗ[ℚ] ℚ) (a : freeSimplicialChain Bs p)
    (b : freeSimplicialChain T e) : tensorContract Bs T p e β (tensorPureChain Bs T p e a b) = β b • a := by
  induction a using Finsupp.induction_linear with
  | zero =>
    have h : tensorPureChain Bs T p e 0 b=0 := by
      rw [tensorPureChain,TensorProduct.zero_tmul,map_zero]
    rw [h,map_zero,smul_zero]
  | add a a' ha ha' =>
    have h : tensorPureChain Bs T p e (a+a') b=tensorPureChain Bs T p e a b+tensorPureChain Bs T p e a' b := by
      rw [tensorPureChain,TensorProduct.add_tmul,map_add]
      rfl
    rw [h,map_add,ha,ha',smul_add]
  | single x r =>
    induction b using Finsupp.induction_linear with
    | zero =>
      have h : tensorPureChain Bs T p e (Finsupp.single x r) 0=0 := by
        rw [tensorPureChain,TensorProduct.tmul_zero,map_zero]
      rw [h,map_zero,map_zero,zero_smul]
    | add b b' hb hb' =>
      have h : tensorPureChain Bs T p e (Finsupp.single x r) (b+b') =
          tensorPureChain Bs T p e (Finsupp.single x r) b+tensorPureChain Bs T p e (Finsupp.single x r) b' := by
        rw [tensorPureChain,TensorProduct.tmul_add,map_add]
        rfl
      rw [h,map_add,hb,hb',map_add,add_smul]
    | single y t =>
      rw [tensorPureChain_single,←Finsupp.smul_single_one (x,y),map_smul,tensorContract_single,
        ←Finsupp.smul_single_one x r,←Finsupp.smul_single_one y t,map_smul,smul_eq_mul,smul_smul,smul_smul]
      congr 1
      ring

theorem tensorSlant_insert (p N q : ℕ) (hq : p+N=q) (a : freeSimplicialChain Bs p) (b : freeSimplicialChain T N)
    (β : freeSimplicialChain T N →ₗ[ℚ] ℚ) (h : p+N=q) :
    tensorSlant Bs T N β p q h (tensorTotalInsert Bs T p N q hq (tensorPureChain Bs T p N a b)) = β b • a := by
  change tensorContract Bs T p N β (if hp : p=p then if hN : N=N then
    cast (congrArg₂ (tensorPairChains Bs T) hp hN) (tensorPureChain Bs T p N a b) else 0 else 0)=_
  rw [dite_eq_left rfl,dite_eq_left rfl,cast_eq,tensorContract_pureChain]

theorem tensorSlant_insert_off (p N q : ℕ) (hq : p+N=q) (z : tensorPairChains Bs T p N) (e k : ℕ) (hne : e≠N)
    (β : freeSimplicialChain T e →ₗ[ℚ] ℚ) (h : k+e=q) :
    tensorSlant Bs T e β k q h (tensorTotalInsert Bs T p N q hq z) = 0 := by
  change tensorContract Bs T k e β (if hp : p=k then if hN : N=e then
    cast (congrArg₂ (tensorPairChains Bs T) hp hN) z else 0 else 0)=_
  split
  · rw [dite_eq_right (Ne.symm hne),map_zero]
  · rw [map_zero]

end Cycle

section Sums

variable {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear ℚ C]
  (d : AdditiveAdjoint C) {X Xp : ProjectiveChain (C:=C)} {ι : Type} [Fintype ι] (F : FormFrame X Xp ι)

def singleForm (i j : ι) : ι → ι → ℚ := fun i' j' => if i'=i ∧ j'=j then 1 else 0

theorem formPairing_single (i j : ι) (r r' : ℤ) (h : r'=r+(F.degree i+F.degree j)) (φ : GradedPairing d X r)
    (t : GradingIndex r') :
    formPairing d F (F.degree i+F.degree j) (singleForm i j) r r' h φ t =
      formCoefficient F (singleForm (ι:=ι) i j) i j t.val.2 • (projectiveAdjoint d (F.incl i t.val.1) ≫
        φ ⟨(t.val.1-F.degree i,t.val.2-F.degree j),by have := t.property; dsimp; omega⟩ ≫ F.incl j t.val.2) := by
  rw [formPairing_apply,Finset.sum_eq_single i,Finset.sum_eq_single j]
  · exact dite_eq_left rfl
  · intro j' _ hj
    unfold formTerm
    split
    · have e : formCoefficient F (singleForm (ι:=ι) i j) i j' t.val.2=0 := by
        rw [formCoefficient,singleForm,ite_eq_right (fun h => hj h.2),zero_mul]
      rw [e,zero_smul]
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro i' _ hi
    refine Finset.sum_eq_zero fun j' _ => ?_
    unfold formTerm
    split
    · have e : formCoefficient F (singleForm (ι:=ι) i j) i' j' t.val.2=0 := by
        rw [formCoefficient,singleForm,ite_eq_right (fun h => hi h.1),zero_mul]
      rw [e,zero_smul]
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

omit [CategoryTheory.Linear ℚ C] in
theorem pairingBoundary_finsetSum (r : ℤ) {κ : Type*} (s : Finset κ) (f : κ → GradedPairing d Xp r)
    (t : GradingIndex (r-1)) :
    pairingBoundary d Xp r (∑ i ∈ s, f i) t = ∑ i ∈ s, pairingBoundary d Xp r (f i) t := by
  rw [map_sum,Finset.sum_apply]

theorem formPairing_pairingBoundary (N : ℤ) (B : ι → ι → ℚ) (k q : ℕ) (h : (q:ℤ)=k+N)
    (h' : ((q+1 : ℕ):ℤ)=((k+1 : ℕ):ℤ)+N) (p : GradedPairing d X ((k+1 : ℕ):ℤ)) (p' : GradedPairing d X (k:ℤ))
    (hp : ∀ t : GradingIndex (k:ℤ), pairingBoundary d X ((k+1 : ℕ):ℤ) p ⟨t.val,by
      have _ht := t.property; omega⟩ = p' t) (t : GradingIndex (q:ℤ)) :
    pairingBoundary d Xp ((q+1 : ℕ):ℤ) (formPairing d F N B ((k+1 : ℕ):ℤ) ((q+1 : ℕ):ℤ) h' p)
        ⟨t.val,by have _ht := t.property; omega⟩ =
      formPairing d F N B (k:ℤ) (q:ℤ) h p' t := by
  rw [formPairing_boundary]
  exact eq_of_heq (formPairing_congr d F N B _ _ (k:ℤ) (q:ℤ) _ h (by omega) _ p' hp t _ rfl)

theorem formPairing_eq_sum_single (N : ℤ) (B : ι → ι → ℚ) (r r' : ℤ) (h : r'=r+N) (p : GradedPairing d X r)
    (t : GradingIndex r') :
    formPairing d F N B r r' h p t = ∑ i, ∑ j, if e : F.degree i+F.degree j=N then
      B i j • formPairing d F (F.degree i+F.degree j) (singleForm i j) r r' (by omega) p t else 0 := by
  rw [formPairing_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold formTerm
  split
  · rw [formPairing_single,smul_smul]
    refine congrArg (fun a : ℚ => a • _) ?_
    rw [formCoefficient,formCoefficient,singleForm,ite_eq_left ⟨rfl,rfl⟩,one_mul]
  · rfl

end Sums

section Product

variable {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear ℚ C]
  {G : Type} [Group G] {S Bs T : SSet.{0}} {A : SimplicialGroupAction G S} {p : S ⟶ Bs}
  (P : FreeSimplicialOrbit A p) (d : AdditiveAdjoint C) {X Xp : ProjectiveChain (C:=C)}
  (L : EquivariantProjectiveChainMap A d X) {ι : Type} [Fintype ι] (B : ChainHomologyBasis T ι)
  (F : FormFrame X Xp ι)

def vertexAt (q : ℕ) (j : ℤ) (x : S _⦋q⦌) : L.unit ⟶ X.X j :=
  if h : (q:ℤ)=j then L.vertex q x ≫ eqToHom (by rw [h]) else 0

def productVertex (q : ℕ) (w : (simplicialProduct S T) _⦋q⦌) : L.unit ⟶ Xp.X q :=
  ∑ i, if h : B.degree i ≤ q then
    B.coord i (B.degree i)
        (Finsupp.single (simplexRestriction T (q-B.degree i) (B.degree i) q (by omega) w.2) 1) •
      (vertexAt d L (q-B.degree i) ((q:ℤ)-F.degree i)
        (simplexRestriction S 0 (q-B.degree i) q (by omega) w.1) ≫ F.incl i q)
  else 0

variable (h₁ : ∀ (n : ℕ) (g : G) (x : (simplicialProduct S T) _⦋n⦌),
    productVertex d L B F n (@SMul.smul G _ ((productFirstAction A T).action n).toSMul g x) =
      L.action g ≫ productVertex d L B F n x)
  (h₂ : ∀ (n : ℕ) (x : (simplicialProduct S T) _⦋n+1⦌), productVertex d L B F (n+1) x ≫ Xp.d (n+1 : ℕ) n =
    ∑ i : Fin (n+2), (-1 : ℚ)^i.val • productVertex d L B F n ((simplicialProduct S T).δ i x))
  (h₃ : ∀ x : (simplicialProduct S T) _⦋0⦌, productVertex d L B F 0 x ≫ Xp.d 0 (-1)=0)

def productPath : EquivariantProjectiveChainMap (productFirstAction A T) d Xp where
  unit := L.unit
  unitPairing := L.unitPairing
  action := L.action
  action_preserves := L.action_preserves
  vertex := productVertex d L B F
  vertex_equivariant := h₁
  boundary := h₂
  degreeZero := h₃

variable (hF : ∀ i, F.degree i=B.degree i)

include hF in
def productTerm (i j : ι) (q k : ℕ) (hk : k+B.degree i+B.degree j=q) :
    pairOrbitTotal A k →+ GradedPairing d Xp (q:ℤ) :=
  (formPairing d F (F.degree i+F.degree j) (singleForm i j) (k:ℤ) (q:ℤ) (by
    rw [hF,hF]
    omega)).comp (orbitFamilyPairing A d L k)

theorem orbitFamilyPairing_vertex (k a b : ℕ) (j j' : ℤ) (ha : (a:ℤ)=j) (hb : (b:ℤ)=j') (h : j+j'=k)
    (hab : a+b=k) (z : pairOrbitTotal A k) (x : S _⦋a⦌) (y : S _⦋b⦌) (c : ℚ)
    (hz : z a b ⟨hab⟩=Finsupp.single (Quot.mk _ (x,y)) c) :
    orbitFamilyPairing A d L k z ⟨(j,j'),h⟩ =
      c • (projectiveAdjoint d (vertexAt d L a j x) ≫ L.unitPairing ≫ vertexAt d L b j' y) := by
  subst ha hb
  refine (orbitFamilyPairingComponent_nat A d L a b k hab z).trans ?_
  rw [hz,diagonalOrbitToPairing_single,vertexAt,vertexAt,dite_eq_left rfl,dite_eq_left rfl,eqToHom_refl,
    eqToHom_refl,Category.comp_id,Category.comp_id]
  rfl

variable (ρ : G → (S ⟶ S))
  (hρ : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌), (ρ g).app _ x = @SMul.smul G _ (A.action n).toSMul g x)

include hρ in
theorem orbitCap_lift (a m r n : ℕ) (h : a+m=n)
    (Y : freeSimplicialChain (simplicialProduct S T) m →ₗ[ℚ] freeSimplicialChain S r)
    (hY : ∀ (g : G) μ, Y (freeSimplicialMap (simplicialProductMap (ρ g) (𝟙 T)) m μ) =
      freeSimplicialMap (ρ g) r (Y μ)) (w : (simplicialProduct Bs T) _⦋n⦌) (x : S _⦋n⦌) (hx : p.app _ x=w.1) :
    orbitCap T A a m r n h Y (orbitLift P T n (Finsupp.single w 1)) =
      orbitCap T A a m r n h Y (Finsupp.single (x,w.2) 1) := by
  rw [orbitLift_single]
  have e : p.app _ x=p.app _ (orbitSection P n w.1) := by rw [orbitSection_apply,hx]
  obtain ⟨g,hg⟩ := P.orbit n _ _ e
  rw [←hg]
  exact (orbitCap_smul T ρ hρ a m r n h Y hY g _ _).symm

theorem capLeft_single (e : ℕ) (φ : freeSimplicialChain T e →ₗ[ℚ] ℚ) (m r : ℕ) (h : e+r=m)
    (z : (simplicialProduct S T) _⦋m⦌) :
    capLeft S T e φ m r h (Finsupp.single z 1) =
      φ (Finsupp.single (simplexRestriction T 0 e m (by omega) z.2) 1) •
        Finsupp.single (simplexRestriction S e r m h.le z.1) 1 := by
  change crossSlant S T e φ r (Finsupp.mapDomain _ (Finsupp.single z 1))=_
  rw [Finsupp.mapDomain_single]
  exact (crossSlant_single S T e φ r _ _ 1).trans (one_smul _ _)

theorem capRight_single (e : ℕ) (φ : freeSimplicialChain T e →ₗ[ℚ] ℚ) (m r : ℕ) (h : e+r=m)
    (z : (simplicialProduct S T) _⦋m⦌) :
    capRight S T e φ m r h (Finsupp.single z 1) =
      (-1 : ℚ)^(e*r) • (φ (Finsupp.single (simplexRestriction T r e m (by omega) z.2) 1) •
        Finsupp.single (simplexRestriction S 0 r m (by omega) z.1) 1) := by
  change crossSlant S T e φ r ((-1 : ℚ)^(e*r) • Finsupp.mapDomain Prod.swap
    (Finsupp.mapDomain _ (Finsupp.single z 1)))=_
  rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single,map_smul]
  exact congrArg _ ((crossSlant_single S T e φ r _ _ 1).trans (one_smul _ _))

include hρ in
theorem capLeft_equivariant (e : ℕ) (φ : freeSimplicialChain T e →ₗ[ℚ] ℚ) (m r : ℕ) (h : e+r=m)
    (g : G) (μ : freeSimplicialChain (simplicialProduct S T) m) :
    capLeft S T e φ m r h (freeSimplicialMap (simplicialProductMap (ρ g) (𝟙 T)) m μ) =
      freeSimplicialMap (ρ g) r (capLeft S T e φ m r h μ) := by
  have _ := hρ
  have hn := alexanderWhitneyTotal_natural (simplicialProductMap (ρ g) (𝟙 T)) m μ
  have h' := congrFun (congrFun (congrFun hn e) r) ⟨h⟩
  exact (congrArg (crossSlant S T e φ r) h'.symm).trans (crossSlant_natural T e φ (ρ g) r _)

theorem slantLeftFamily_add (e : ℕ) (φ : freeSimplicialChain T e →ₗ[ℚ] ℚ) (k n : ℕ) (hn : n=k+e)
    (c c' : freeSimplicialChain (simplicialProduct Bs T) n) :
    slantLeftFamily P T e φ k n hn (c+c') =
      slantLeftFamily P T e φ k n hn c+slantLeftFamily P T e φ k n hn c' := by
  funext a r h
  change (-1 : ℚ)^(e*r) • slantLeft P T e φ a (e+r) r n rfl _ (c+c')=_
  rw [map_add,smul_add]
  rfl

def productLeftTerm (i j : ι) (q : ℕ) :
    freeSimplicialChain (simplicialProduct Bs T) q →+ GradedPairing d Xp (q:ℤ) :=
  if h : B.degree i+B.degree j ≤ q then
    (productTerm d L B F hF i j q (q-(B.degree i+B.degree j)) (by omega)).comp
      (AddMonoidHom.mk' (fun c => slantLeftFamily P T (B.degree i) (B.coord i (B.degree i))
          (q-(B.degree i+B.degree j)) (q-B.degree j) (by omega)
          (capBack Bs T (B.degree j) (B.coord j (B.degree j)) (q-B.degree j) q (by omega) c))
        (fun c c' => by rw [map_add,slantLeftFamily_add]))
  else 0

include hρ hF in
theorem productPath_diagonal (q : ℕ) (c : freeSimplicialChain (simplicialProduct Bs T) q) :
    projectiveDiagonal (productFirstAction A T) d (productPath d L B F h₁ h₂ h₃) (productFirstOrbit P T) q c =
      ∑ i, ∑ j, productLeftTerm P d L B F hF i j q c := by
  have key : projectiveDiagonalAddHom (productFirstAction A T) d (productPath d L B F h₁ h₂ h₃)
      (productFirstOrbit P T) q = ∑ i, ∑ j, productLeftTerm P d L B F hF i j q := by
    refine Finsupp.addHom_ext fun w z => ?_
    have hz : Finsupp.single w z = z • (Finsupp.single w 1 : freeSimplicialChain (simplicialProduct Bs T) q) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_rat_smul,map_rat_smul]
    refine congrArg (z • ·) ?_
    funext t
    obtain ⟨⟨u,v⟩,ht⟩ := t
    change u+v=(q:ℤ) at ht
    simp only [AddMonoidHom.finsetSum_apply,Finset.sum_apply]
    change projectiveDiagonalComponent (productFirstAction A T) d (productPath d L B F h₁ h₂ h₃)
      (productFirstOrbit P T) q (Finsupp.single w 1) ⟨(u,v),ht⟩=_
    by_cases hu : u<0
    · rw [projectiveDiagonalComponent_neg_left _ _ _ _ _ _ _ hu]
      refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
      unfold productLeftTerm
      split
      · change formPairing d F (F.degree i+F.degree j) (singleForm (ι:=ι) i j) _ _ _ _ _=0
        rw [formPairing_single]
        have e0 : u-F.degree i<0 := by rw [hF]; omega
        have z0 := orbitFamilyPairingComponent_neg_left A d L
        refine (congrArg (_ • ·) ((congrArg (_ ≫ ·) (?_ : _=0 ≫ F.incl j v)).trans ?_)).trans (smul_zero _)
        · exact congrArg (· ≫ F.incl j v) (z0 _ _ ⟨(u-F.degree i,v-F.degree j),by
            rw [hF,hF]; dsimp; omega⟩ e0)
        · rw [zero_comp,comp_zero]
      · rfl
    by_cases hv : v<0
    · rw [projectiveDiagonalComponent_neg_right _ _ _ _ _ _ _ hv]
      refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).symm
      unfold productLeftTerm
      split
      · change formPairing d F (F.degree i+F.degree j) (singleForm (ι:=ι) i j) _ _ _ _ _=0
        rw [formPairing_single]
        have e0 : v-F.degree j<0 := by rw [hF]; omega
        have z0 := orbitFamilyPairingComponent_neg_right A d L
        refine (congrArg (_ • ·) ((congrArg (_ ≫ ·) (?_ : _=0 ≫ F.incl j v)).trans ?_)).trans (smul_zero _)
        · exact congrArg (· ≫ F.incl j v) (z0 _ _ ⟨(u-F.degree i,v-F.degree j),by
            rw [hF,hF]; dsimp; omega⟩ e0)
        · rw [zero_comp,comp_zero]
      · rfl
    obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hu)
    obtain ⟨b,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hv)
    have hab : a+b=q := by omega
    let s := orbitSection P q w.1
    have hs : p.app _ s=w.1 := orbitSection_apply P q w.1
    rw [projectiveDiagonalComponent_nat _ _ _ _ a b q hab]
    have hw : (Finsupp.single w 1 : freeSimplicialChain (simplicialProduct Bs T) q) =
        freeSimplicialMap (simplicialProductMap p (𝟙 T)) q (Finsupp.single (s,w.2) 1) := by
      rw [freeSimplicialMap_single]
      exact congrArg (fun y => Finsupp.single y 1) (Prod.ext hs.symm rfl)
    have hl := LinearMap.congr_fun (orbitAlexanderWhitney_lift (productFirstOrbit (A:=A) P T) a b q hab)
      (Finsupp.single (s,w.2) 1)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,←hw] at hl
    rw [hl]
    have hp : diagonalOrbitProject (productFirstAction A T) a b
          (alexanderWhitneyComponent (simplicialProduct S T) a b q hab (Finsupp.single (s,w.2) 1)) =
        Finsupp.single (Quot.mk _ ((simplexRestriction S 0 a q (by omega) s,
            simplexRestriction T 0 a q (by omega) w.2),
          (simplexRestriction S a b q hab.le s,simplexRestriction T a b q hab.le w.2))) 1 := by
      change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single (s,w.2) 1))=_
      rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single]
      rfl
    rw [hp,diagonalOrbitToPairing_single,one_smul]
    change projectiveAdjoint d (productVertex d L B F a _) ≫ L.unitPairing ≫ productVertex d L B F b _ = _
    have hsum {Y : Karoubi C} (f : ι → (Y ⟶ Xp.X (a:ℤ))) :
        projectiveAdjoint d (∑ i, f i)=∑ i, projectiveAdjoint d (f i) :=
      map_sum (projectiveAdjointHom d _ _) f Finset.univ
    unfold productVertex
    rw [hsum,Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_sum,Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : B.degree i ≤ a
    swap
    · rw [dite_eq_right hi,show projectiveAdjoint d (0 : L.unit ⟶ Xp.X (a:ℤ))=0 from
        projectiveAdjoint_zero d _ _,zero_comp]
      unfold productLeftTerm
      split
      · change 0=formPairing d F (F.degree i+F.degree j) (singleForm (ι:=ι) i j) _ (q:ℤ) _ _ ⟨((a:ℤ),(b:ℤ)),ht⟩
        rw [formPairing_single]
        have e0 : (a:ℤ)-F.degree i<0 := by rw [hF]; omega
        have z0 := orbitFamilyPairingComponent_neg_left A d L
        refine ((congrArg (_ • ·) ((congrArg (_ ≫ ·) (?_ : _=0 ≫ F.incl j b)).trans ?_)).trans
          (smul_zero _)).symm
        · exact congrArg (· ≫ F.incl j b) (z0 _ _ ⟨((a:ℤ)-F.degree i,(b:ℤ)-F.degree j),by
            rw [hF,hF]; dsimp; omega⟩ e0)
        · rw [zero_comp,comp_zero]
      · rfl
    by_cases hj : B.degree j ≤ b
    swap
    · rw [dite_eq_right hj,comp_zero,comp_zero]
      unfold productLeftTerm
      split
      · change 0=formPairing d F (F.degree i+F.degree j) (singleForm (ι:=ι) i j) _ (q:ℤ) _ _ ⟨((a:ℤ),(b:ℤ)),ht⟩
        rw [formPairing_single]
        have e0 : (b:ℤ)-F.degree j<0 := by rw [hF]; omega
        have z0 := orbitFamilyPairingComponent_neg_right A d L
        refine ((congrArg (_ • ·) ((congrArg (_ ≫ ·) (?_ : _=0 ≫ F.incl j b)).trans ?_)).trans
          (smul_zero _)).symm
        · exact congrArg (· ≫ F.incl j b) (z0 _ _ ⟨((a:ℤ)-F.degree i,(b:ℤ)-F.degree j),by
            rw [hF,hF]; dsimp; omega⟩ e0)
        · rw [zero_comp,comp_zero]
      · rfl
    have hij : B.degree i+B.degree j ≤ q := by omega
    obtain ⟨x,hx⟩ : ∃ x, a=x+B.degree i := ⟨a-B.degree i,by omega⟩
    obtain ⟨y,hy⟩ : ∃ y, b=y+B.degree j := ⟨b-B.degree j,by omega⟩
    rw [dite_eq_left hi,dite_eq_left hj]
    unfold productLeftTerm
    rw [dite_eq_left hij]
    change _=formPairing d F (F.degree i+F.degree j) (singleForm (ι:=ι) i j) _ (q:ℤ) _ _ ⟨((a:ℤ),(b:ℤ)),ht⟩
    rw [formPairing_single]
    let k := q-(B.degree i+B.degree j)
    let n := q-B.degree j
    let cj := B.coord j (B.degree j) (Finsupp.single (simplexRestriction T n (B.degree j) q (by omega) w.2) 1)
    let ci := B.coord i (B.degree i) (Finsupp.single (simplexRestriction T x (B.degree i) q (by omega) w.2) 1)
    let us := simplexRestriction S 0 x q (by omega) s
    let vs := simplexRestriction S a y q (by omega) s
    have hfam : slantLeftFamily P T (B.degree i) (B.coord i (B.degree i)) k n (by omega)
          (capBack Bs T (B.degree j) (B.coord j (B.degree j)) n q (by omega) (Finsupp.single w 1)) x y
            ⟨by omega⟩ =
        Finsupp.single (Quot.mk _ (us,vs)) ((-1 : ℚ)^(B.degree i*y)*(cj*ci)) := by
      change (-1 : ℚ)^(B.degree i*y) • orbitCap T A x (B.degree i+y) y n (by omega)
          (capLeft S T (B.degree i) (B.coord i (B.degree i)) (B.degree i+y) y rfl)
          (orbitLift P T n (capBack Bs T (B.degree j) (B.coord j (B.degree j)) n q (by omega)
            (Finsupp.single w 1)))=_
      let w' := simplexRestriction (simplicialProduct Bs T) 0 n q (by omega) w
      have hc : capBack Bs T (B.degree j) (B.coord j (B.degree j)) n q (by omega) (Finsupp.single w 1) =
          cj • Finsupp.single w' 1 := capBack_single Bs T _ _ n q (by omega) w
      have hx' : p.app _ (simplexRestriction S 0 n q (by omega) s)=w'.1 := by
        refine (NatTrans.naturality_apply p _ _).trans ?_
        rw [hs]
        rfl
      rw [hc,map_smul,map_smul,orbitCap_lift P ρ hρ x (B.degree i+y) y n (by omega) _
        (capLeft_equivariant ρ hρ (B.degree i) _ (B.degree i+y) y rfl) w' _ hx',orbitCap_single]
      have hz : simplexRestriction (simplicialProduct S T) x (B.degree i+y) n (by omega)
            (simplexRestriction S 0 n q (by omega) s,w'.2) =
          (simplexRestriction S x (B.degree i+y) q (by omega) s,
            simplexRestriction T x (B.degree i+y) q (by omega) w.2) := by
        refine Prod.ext ?_ ?_
        · exact (simplexRestriction_comp_interval S 0 x _ n q _ _ s).trans (by simp only [zero_add])
        · exact (simplexRestriction_comp_interval T 0 x _ n q _ _ w.2).trans (by simp only [zero_add])
      have hfr : (simplexRestriction (simplicialProduct S T) 0 x n (by omega)
            (simplexRestriction S 0 n q (by omega) s,w'.2)).1 = us := by
        exact (simplexRestriction_comp_interval S 0 0 x n q _ _ s).trans (by simp only [add_zero]; rfl)
      rw [hz,hfr,capLeft_single]
      have h1 : simplexRestriction T 0 (B.degree i) (B.degree i+y) (by omega)
            (simplexRestriction T x (B.degree i+y) q (by omega) w.2) =
          simplexRestriction T x (B.degree i) q (by omega) w.2 :=
        (simplexRestriction_comp_interval T x 0 _ _ q _ _ w.2).trans (by simp only [add_zero])
      have h2 : simplexRestriction S (B.degree i) y (B.degree i+y) le_rfl
            (simplexRestriction S x (B.degree i+y) q (by omega) s) = vs := by
        refine (simplexRestriction_comp_interval S x (B.degree i) _ _ q _ _ s).trans ?_
        subst hx
        rfl
      rw [h1,h2,map_smul,orbitPairRight_single,Finsupp.smul_single,Finsupp.smul_single,Finsupp.smul_single,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one]
    have hW := orbitFamilyPairing_vertex d L k x y ((a:ℤ)-F.degree i) ((b:ℤ)-F.degree j)
      (by rw [hF]; omega) (by rw [hF]; omega) (by rw [hF,hF]; omega) (by omega) _ us vs _ hfam
    refine Eq.trans ?_ (congrArg (fun z => formCoefficient F (singleForm (ι:=ι) i j) i j (b:ℤ) •
      (projectiveAdjoint d (F.incl i a) ≫ z ≫ F.incl j b)) hW.symm)
    have eu : simplexRestriction T (a-B.degree i) (B.degree i) a (by omega)
          (simplexRestriction T 0 a q (by omega) w.2) =
        simplexRestriction T x (B.degree i) q (by omega) w.2 := by
      refine (simplexRestriction_comp_interval T 0 _ _ a q _ _ w.2).trans ?_
      have e : a-B.degree i=x := by omega
      subst e
      simp only [zero_add]
    have ev : simplexRestriction T (b-B.degree j) (B.degree j) b (by omega)
          (simplexRestriction T a b q (by omega) w.2) =
        simplexRestriction T n (B.degree j) q (by omega) w.2 := by
      refine (simplexRestriction_comp_interval T a _ _ b q _ _ w.2).trans ?_
      have e : a+(b-B.degree j)=n := by omega
      exact simplexRestriction_start T e _ _ _ _
    have su : simplexRestriction S 0 (a-B.degree i) a (by omega)
          (simplexRestriction S 0 a q (by omega) s) =
        simplexRestriction S 0 (a-B.degree i) q (by omega) s :=
      (simplexRestriction_comp_interval S 0 0 _ a q _ _ s).trans (by simp only [add_zero])
    have sv : simplexRestriction S 0 (b-B.degree j) b (by omega)
          (simplexRestriction S a b q (by omega) s) =
        simplexRestriction S a (b-B.degree j) q (by omega) s :=
      (simplexRestriction_comp_interval S a 0 _ b q _ _ s).trans (by simp only [add_zero])
    have vu : vertexAt d L (a-B.degree i) ((a:ℤ)-F.degree i)
          (simplexRestriction S 0 (a-B.degree i) q (by omega) s) =
        vertexAt d L x ((a:ℤ)-F.degree i) us := by
      have e : a-B.degree i=x := by omega
      subst e
      rfl
    have vv : vertexAt d L (b-B.degree j) ((b:ℤ)-F.degree j)
          (simplexRestriction S a (b-B.degree j) q (by omega) s) =
        vertexAt d L y ((b:ℤ)-F.degree j) vs := by
      have e : b-B.degree j=y := by omega
      subst e
      rfl
    have hsign : formCoefficient F (singleForm (ι:=ι) i j) i j (b:ℤ)=(-1 : ℚ)^(B.degree i*y) := by
      have e : F.degree i*((b:ℤ)-F.degree j)=((B.degree i*y : ℕ):ℤ) := by
        rw [hF,hF,hy]
        push_cast
        ring
      rw [formCoefficient,singleForm,ite_eq_left ⟨rfl,rfl⟩,one_mul,e,orientationSign]
      split
      · rename_i h
        rw [Int.cast_one,(Int.even_coe_nat _).mp h |>.neg_one_pow]
      · rename_i h
        rw [Int.cast_neg,Int.cast_one,(Nat.not_even_iff_odd.mp (mt (Int.even_coe_nat _).mpr h)).neg_one_pow]
    dsimp only
    rw [eu,ev,su,sv,vu,vv,hsign,projectiveAdjoint_ratSmul,projectiveAdjoint_comp]
    simp only [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,smul_smul,Category.assoc]
    have hs' : (-1 : ℚ)^(B.degree i*y)*((-1 : ℚ)^(B.degree i*y)*(cj*ci))=cj*ci := by
      rw [←mul_assoc,←mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
    rw [hs']
  exact DFunLike.congr_fun key c |>.trans (by
    rw [AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [AddMonoidHom.finsetSum_apply])


theorem capBack_closed (e : ℕ) (β : freeSimplicialChain T e →ₗ[ℚ] ℚ)
    (hβ : ∀ x : freeSimplicialChain T (e+1), β (freeSimplicialBoundary T e x)=0)
    (m n : ℕ) (h : m+e=n) (w : freeSimplicialChain (simplicialProduct Bs T) n)
    (hw : ∀ j, ∀ h : n=j+1, freeSimplicialBoundary (simplicialProduct Bs T) j (h ▸ w)=0) :
    ∀ j, ∀ h' : m=j+1, freeSimplicialBoundary (simplicialProduct Bs T) j (h' ▸ capBack Bs T e β m n h w)=0 := by
  intro j hj
  subst hj
  obtain rfl : n=j+e+1 := by omega
  change freeSimplicialBoundary (simplicialProduct Bs T) j (capBack Bs T e β (j+1) (j+e+1) h w)=0
  rw [capBack_boundary Bs T e β hβ j (j+e) rfl w,hw (j+e) rfl,map_zero]

theorem slantRightFamily_eq (e : ℕ) (φ : freeSimplicialChain T e →ₗ[ℚ] ℚ) (k n : ℕ) (hn : n=k+e)
    (c : freeSimplicialChain (simplicialProduct Bs T) n) :
    slantRightFamily P T e φ k n hn c = orbitAlexanderWhitneyTotal P k
      (freeSimplicialMap (simplicialProductFst Bs T) k (capBack Bs T e φ k n hn.symm c)) := by
  funext a r har
  have h : a+r=k := har.down
  have hl : (-1 : ℚ)^(e*r) • slantRight P T e φ a (e+r) r n rfl (by omega) =
      orbitAlexanderWhitneyComponent P a r k h ∘ₗ freeSimplicialMap (simplicialProductFst Bs T) k ∘ₗ
        capBack Bs T e φ k n hn.symm := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
    change (-1 : ℚ)^(e*r) • orbitCap T A a (e+r) r n (by omega) (capRight S T e φ (e+r) r rfl)
        (orbitLift P T n (Finsupp.single w 1)) =
      orbitAlexanderWhitneyComponent P a r k h (freeSimplicialMap (simplicialProductFst Bs T) k
        (capBack Bs T e φ k n hn.symm (Finsupp.single w 1)))
    let s := orbitSection P n w.1
    have hs : p.app _ s=w.1 := orbitSection_apply P n w.1
    let s' := simplexRestriction S 0 k n (by omega) s
    have hs' : freeSimplicialMap p k (Finsupp.single s' 1) =
        Finsupp.single (simplexRestriction Bs 0 k n (by omega) w.1) 1 := by
      rw [freeSimplicialMap_single]
      refine congrArg (fun y => Finsupp.single y 1) ((NatTrans.naturality_apply p _ _).trans ?_)
      rw [hs]
      rfl
    have hl := LinearMap.congr_fun (orbitAlexanderWhitney_lift P a r k h) (Finsupp.single s' 1)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hs'] at hl
    rw [capBack_single,map_smul,freeSimplicialMap_single,map_smul]
    change _ = φ _ • orbitAlexanderWhitneyComponent P a r k h
      (Finsupp.single (simplexRestriction Bs 0 k n (by omega) w.1) 1)
    rw [hl,orbitLift_single,orbitCap_single,capRight_single,map_smul,map_smul,orbitPairRight_single,smul_smul,
      ←mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]
    have h1 : simplexRestriction T r e (e+r) (by omega)
          (simplexRestriction (simplicialProduct S T) a (e+r) n (by omega) (s,w.2)).2 =
        (simplexRestriction (simplicialProduct Bs T) k e n (by omega) w).2 :=
      (simplexRestriction_comp_interval T a r e (e+r) n _ _ w.2).trans
        (simplexRestriction_start T h _ _ _ _)
    have h2 : (simplexRestriction (simplicialProduct S T) 0 a n (by omega) (s,w.2)).1 =
        simplexRestriction S 0 a k (by omega) s' :=
      ((simplexRestriction_comp_interval S 0 0 a k n _ _ s).trans (by simp only [add_zero]; rfl)).symm
    have h3 : simplexRestriction S 0 r (e+r) (by omega)
          (simplexRestriction (simplicialProduct S T) a (e+r) n (by omega) (s,w.2)).1 =
        simplexRestriction S a r k h.le s' := by
      refine (simplexRestriction_comp_interval S a 0 r (e+r) n _ _ s).trans ?_
      refine Eq.trans ?_ (simplexRestriction_comp_interval S 0 a r k n _ _ s).symm
      exact simplexRestriction_start S (by omega) _ _ _ _
    rw [h1,h2,h3]
    refine congrArg (φ _ • ·) ?_
    change _ = Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single s' 1))
    rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single]
    rfl
  exact LinearMap.congr_fun hl c

include hρ hF in
theorem productLeftTerm_cycle (N q k₀ : ℕ) (hq : k₀+N=q) (m : freeSimplicialChain Bs k₀) (n : freeSimplicialChain T N)
    (hz : ∀ j, ∀ h : q=j+1, tensorTotalBoundary Bs T j
      (h ▸ tensorTotalInsert Bs T k₀ N q hq (tensorPureChain Bs T k₀ N m n))=0) (i j : ι) :
    ∃ H : GradedPairing d Xp ((q+1 : ℕ):ℤ), ∀ t : GradingIndex (q:ℤ),
      productLeftTerm P d L B F hF i j q (simplicialCrossProduct Bs T q
          (tensorTotalInsert Bs T k₀ N q hq (tensorPureChain Bs T k₀ N m n))) t =
        (if e : F.degree i+F.degree j=(N:ℤ) then
          cupChainEval T (B.degree i) (B.degree j) (B.coord i (B.degree i)) (B.coord j (B.degree j)) N n •
            formPairing d F (F.degree i+F.degree j) (singleForm i j) (k₀:ℤ) (q:ℤ) (by omega)
              (projectiveDiagonal A d L P k₀ m) t else 0) +
          pairingBoundary d Xp ((q+1 : ℕ):ℤ) H ⟨t.val,by have _ht := t.property; omega⟩ := by
  set z := tensorTotalInsert Bs T k₀ N q hq (tensorPureChain Bs T k₀ N m n) with hzdef
  set c := simplicialCrossProduct Bs T q z with hcdef
  by_cases hij : B.degree i+B.degree j ≤ q
  swap
  · refine ⟨0,fun t => ?_⟩
    have e : ¬F.degree i+F.degree j=(N:ℤ) := by rw [hF,hF]; omega
    rw [dite_eq_right e,zero_add,productLeftTerm,dite_eq_right hij]
    change (0 : projectiveDualObj d (Xp.X t.val.1) ⟶ Xp.X t.val.2) = _
    change _ = projectiveAdjoint d (Xp.d (t.val.1+1) t.val.1) ≫ 0 + orientationSign t.val.1 • (0 ≫ _)
    rw [comp_zero,zero_comp,smul_zero,add_zero]
  let k := q-(B.degree i+B.degree j)
  let n' := q-B.degree j
  let β := cupChainEval T (B.degree i) (B.degree j) (B.coord i (B.degree i)) (B.coord j (B.degree j))
    (B.degree i+B.degree j)
  have hβ : ∀ x : freeSimplicialChain T (B.degree i+B.degree j+1),
      β (freeSimplicialBoundary T (B.degree i+B.degree j) x)=0 := fun x =>
    cupChainEval_boundary T _ _ _ _ (B.coord_boundary i _) (B.coord_boundary j _) _ x
  have hc : ∀ j', ∀ h : q=j'+1, freeSimplicialBoundary (simplicialProduct Bs T) j' (h ▸ c)=0 := by
    intro j' hj'
    subst hj'
    change freeSimplicialBoundary (simplicialProduct Bs T) j' c=0
    rw [hcdef,simplicialCrossProduct_boundary,show tensorTotalBoundary Bs T j' z=0 from hz j' rfl,map_zero]
  let cj := capBack Bs T (B.degree j) (B.coord j (B.degree j)) n' q (by omega) c
  have hcj : ∀ j', ∀ h : n'=j'+1, freeSimplicialBoundary (simplicialProduct Bs T) j' (h ▸ cj)=0 :=
    capBack_closed _ _ (B.coord_boundary j _) n' q (by omega) c hc
  have hn' : n'=k+B.degree i := by omega
  let f := tensorSlant Bs T (B.degree i+B.degree j) β (k+1) (q+1) (by omega) (awCrossHomotopy Bs T q z)
  have hG : freeSimplicialMap (simplicialProductFst Bs T) k
        (capBack Bs T (B.degree i) (B.coord i (B.degree i)) k n' hn'.symm cj) =
      tensorSlant Bs T (B.degree i+B.degree j) β k q (by omega) z + freeSimplicialBoundary Bs k f := by
    rw [capBack_capBack,capBack_fst,hcdef,tensorAlexanderWhitney_cross Bs T q z hz,map_add,
      tensorSlant_boundary Bs T _ β hβ]
  let H₀ := slantHomotopyFamily P T (B.degree i) (B.coord i (B.degree i)) k n' hn' cj
  let Y : GradedPairing d X ((k+1 : ℕ):ℤ) := projectiveDiagonal A d L P (k+1) f +
    orbitFamilyPairing A d L (k+1) H₀
  let W : GradedPairing d X (k:ℤ) := projectiveDiagonal A d L P k
    (tensorSlant Bs T (B.degree i+B.degree j) β k q (by omega) z)
  have hN : ((q:ℕ):ℤ)=k+(F.degree i+F.degree j) := by rw [hF,hF]; omega
  have hN' : ((q+1 : ℕ):ℤ)=((k+1 : ℕ):ℤ)+(F.degree i+F.degree j) := by rw [hF,hF]; omega
  refine ⟨formPairing d F (F.degree i+F.degree j) (singleForm i j) _ _ hN' Y,fun t => ?_⟩
  have hfam : slantLeftFamily P T (B.degree i) (B.coord i (B.degree i)) k n' hn' cj =
      slantRightFamily P T (B.degree i) (B.coord i (B.degree i)) k n' hn' cj +
        pairOrbitTotalBoundary A k H₀ := by
    rw [slantHomotopyFamily_boundary P T ρ hρ (B.degree i) (B.coord i (B.degree i)) k n' hn'
      (B.coord_boundary i _) cj hcj]
    abel
  have hleft : productLeftTerm P d L B F hF i j q c t =
      formPairing d F (F.degree i+F.degree j) (singleForm i j) (k:ℤ) (q:ℤ) hN
        (orbitFamilyPairing A d L k
          (slantLeftFamily P T (B.degree i) (B.coord i (B.degree i)) k n' hn' cj)) t := by
    rw [productLeftTerm,dite_eq_left hij]
    rfl
  have hsplit : orbitFamilyPairing A d L k
        (slantLeftFamily P T (B.degree i) (B.coord i (B.degree i)) k n' hn' cj) =
      W + (orbitFamilyPairing A d L k (pairOrbitTotalBoundary A k H₀) +
        projectiveDiagonal A d L P k (freeSimplicialBoundary Bs k f)) := by
    rw [hfam,map_add,slantRightFamily_eq,orbitFamilyPairing_aw,hG]
    rw [show projectiveDiagonal A d L P k (tensorSlant Bs T (B.degree i+B.degree j) β k q (by omega) z +
        freeSimplicialBoundary Bs k f) = W + projectiveDiagonal A d L P k (freeSimplicialBoundary Bs k f) from
      (projectiveDiagonalAddHom A d L P k).map_add _ _]
    abel
  have hbd := formPairing_pairingBoundary d F (F.degree i+F.degree j) (singleForm i j) k q hN hN' Y
    (orbitFamilyPairing A d L k (pairOrbitTotalBoundary A k H₀) +
      projectiveDiagonal A d L P k (freeSimplicialBoundary Bs k f)) (fun u => by
      have h1 := projectiveDiagonal_boundary A d L P k f u
      have h2 := orbitFamilyPairing_boundary A d L k H₀ u
      refine Eq.trans ?_ ((congrArg₂ (·+·) h1 h2).trans (add_comm _ _))
      change pairingBoundary d X _ (_+_) _=_
      rw [map_add]
      rfl) t
  rw [hleft,hsplit,map_add,Pi.add_apply,hbd]
  refine congrArg₂ (·+·) ?_ rfl
  split
  · rename_i e
    have hN0 : B.degree i+B.degree j=N := by
      rw [hF,hF] at e
      omega
    have hk : k=k₀ := by omega
    have gen : ∀ (e₁ k₁ : ℕ) (_ : e₁=N) (_ : k₁=k₀) (h₁ : k₁+e₁=q) (h₂ : ((q:ℕ):ℤ)=k₁+(F.degree i+F.degree j)),
        formPairing d F (F.degree i+F.degree j) (singleForm i j) (k₁:ℤ) (q:ℤ) h₂
            (projectiveDiagonal A d L P k₁ (tensorSlant Bs T e₁ (cupChainEval T (B.degree i) (B.degree j)
              (B.coord i (B.degree i)) (B.coord j (B.degree j)) e₁) k₁ q h₁ z)) t =
          cupChainEval T (B.degree i) (B.degree j) (B.coord i (B.degree i)) (B.coord j (B.degree j)) N n •
            formPairing d F (F.degree i+F.degree j) (singleForm i j) (k₀:ℤ) (q:ℤ) (by rw [hF,hF]; omega)
              (projectiveDiagonal A d L P k₀ m) t := by
      intro e₁ k₁ he hk h₁ h₂
      subst he hk
      rw [hzdef,tensorSlant_insert,
        show projectiveDiagonal A d L P k₁ (cupChainEval T (B.degree i) (B.degree j)
            (B.coord i (B.degree i)) (B.coord j (B.degree j)) e₁ n • m) =
          cupChainEval T (B.degree i) (B.degree j) (B.coord i (B.degree i)) (B.coord j (B.degree j)) e₁ n •
            projectiveDiagonal A d L P k₁ m from map_rat_smul (projectiveDiagonalAddHom A d L P k₁) _ _,
        map_rat_smul,Pi.smul_apply]
    exact gen _ k hN0 hk (by omega) hN
  · rename_i e
    have hne : B.degree i+B.degree j≠N := by
      rw [hF,hF] at e
      omega
    have hW : W=0 := by
      change projectiveDiagonal A d L P k (tensorSlant Bs T _ β k q _ z)=0
      rw [hzdef,tensorSlant_insert_off Bs T k₀ N q hq _ _ k hne]
      exact (projectiveDiagonalAddHom A d L P k).map_zero
    rw [hW,map_zero]
    rfl

include hρ hF in
theorem productPath_diagonal_cycle (N q k₀ : ℕ) (hq : k₀+N=q) (m : freeSimplicialChain Bs k₀)
    (n : freeSimplicialChain T N)
    (hz : ∀ j, ∀ h : q=j+1, tensorTotalBoundary Bs T j
      (h ▸ tensorTotalInsert Bs T k₀ N q hq (tensorPureChain Bs T k₀ N m n))=0) :
    ∃ H : GradedPairing d Xp ((q+1 : ℕ):ℤ), ∀ t : GradingIndex (q:ℤ),
      projectiveDiagonal (productFirstAction A T) d (productPath d L B F h₁ h₂ h₃) (productFirstOrbit P T) q
          (simplicialCrossProduct Bs T q (tensorTotalInsert Bs T k₀ N q hq (tensorPureChain Bs T k₀ N m n))) t =
        formPairing d F (N:ℤ) (fun i j => cupChainEval T (B.degree i) (B.degree j) (B.coord i (B.degree i))
            (B.coord j (B.degree j)) N n) (k₀:ℤ) (q:ℤ) (by omega) (projectiveDiagonal A d L P k₀ m) t +
          pairingBoundary d Xp ((q+1 : ℕ):ℤ) H ⟨t.val,by have _ht := t.property; omega⟩ := by
  choose H hH using productLeftTerm_cycle P d L B F hF ρ hρ N q k₀ hq m n hz
  refine ⟨∑ i, ∑ j, H i j,fun t => ?_⟩
  rw [productPath_diagonal P d L B F h₁ h₂ h₃ hF ρ hρ,formPairing_eq_sum_single,
    pairingBoundary_finsetSum d _ Finset.univ (fun i => ∑ j, H i j),Finset.sum_apply,
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairingBoundary_finsetSum d _ Finset.univ (H i),Finset.sum_apply,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hH i j t

end Product

end Novikov
