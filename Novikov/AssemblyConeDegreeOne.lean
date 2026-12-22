module

public import Novikov.AssemblyConeNatural
public import Novikov.AssemblyConeLoopForm
public import Novikov.RationalWittLComparison
public import Novikov.WittStable
public import Novikov.AssemblyConeOddShift
public import Novikov.AssemblyConeCylinderClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Novikov.LTheory Novikov.BottIndex Novikov.BottPeriodicity Novikov.KK
open Novikov.AdditiveAdjoint Novikov.ProjectiveLFunctor Novikov.LTheory.SplitWitt
open scoped TensorProduct unitInterval

namespace Novikov.Banach

universe u

theorem exists_natSmul_eq_one_tmul {M : Type*} [AddCommGroup M] (t : ℚ ⊗[ℤ] M) :
    ∃ (N : ℕ) (w : M), 0 < N ∧ (N:ℤ) • t=(1:ℚ) ⊗ₜ[ℤ] w := by
  induction t using TensorProduct.inductionOn with
  | tmul r w =>
    refine ⟨r.den,r.num • w,r.den_pos,?_⟩
    have h : (r.den:ℤ) • r=r.num • (1:ℚ) := by
      rw [zsmul_eq_mul,zsmul_eq_mul,mul_one,mul_comm]
      exact_mod_cast Rat.mul_den_eq_num r
    rw [TensorProduct.smul_tmul',h,TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨N,v,hN,hv⟩ := hx
    obtain ⟨P,w,hP,hw⟩ := hy
    refine ⟨N*P,(P:ℤ) • v+(N:ℤ) • w,Nat.mul_pos hN hP,?_⟩
    have hx : ((N*P:ℕ):ℤ) • x=(1:ℚ) ⊗ₜ[ℤ] ((P:ℤ) • v) := by
      rw [Nat.cast_mul,mul_comm,mul_smul,hv,TensorProduct.tmul_smul]
    have hy : ((N*P:ℕ):ℤ) • y=(1:ℚ) ⊗ₜ[ℤ] ((N:ℤ) • w) := by
      rw [Nat.cast_mul,mul_smul,hw,TensorProduct.tmul_smul]
    rw [smul_add,hx,hy,TensorProduct.tmul_add]

theorem bijective_of_multiple_lifts {W P X Y Z : Type*} [AddCommGroup W] [AddCommGroup P]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module ℚ Y] (u : W ≃+ P) (b : X →+ P)
    (hb : Function.Bijective b) (f : X →+ Y) (g : W →+ Z) (hg : Function.Bijective g) (v : Z ≃+ Y)
    (h : ∀ x : W, ∃ N : ℕ, 0 < N ∧ ∃ γ : X, b γ=u (N • x) ∧ f γ=v (g (N • x))) :
    Function.Bijective f := by
  let c := AddEquiv.ofBijective b hb
  let L : W ≃+ X := u.trans c.symm
  have agree (x : W) : f (L x)=v (g x) := by
    obtain ⟨N,hN,γ,h₁,h₂⟩ := h x
    have e : L (N • x)=γ := by
      apply c.injective
      change c (c.symm (u (N • x)))=b γ
      rw [c.apply_symm_apply,h₁]
    rw [← e,map_nsmul,map_nsmul,map_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul ℚ,
      ← Nat.cast_smul_eq_nsmul ℚ N (v (g x))] at h₂
    exact smul_right_injective Y (show (N:ℚ)≠0 by exact_mod_cast hN.ne') h₂
  have hc : Function.Bijective (fun x => f (L x)) := by
    rw [funext agree]
    exact v.bijective.comp hg
  exact (Function.Bijective.of_comp_iff _ L.bijective).mp hc

theorem exists_of_multiple {W J : Type*} [AddCommMonoid W] (P : W → Prop) (c : J → W)
    (h : ∀ a, P (c a)) (x : W) (e : ∃ (N : ℕ) (a : J), 0<N ∧ N • x=c a) :
    ∃ N : ℕ, 0<N ∧ P (N • x) := by
  obtain ⟨N,a,hN,ha⟩ := e
  exact ⟨N,hN,ha ▸ h a⟩

theorem exists_reduced_lift {U V W S : ChainComplex (ModuleCat.{u} ℚ) ℤ} (a : U ⟶ S) (b : V ⟶ S)
    (c : W ⟶ S) (i : U ⟶ V) (q : V ⟶ W) (s : S ⟶ U) (hi : i ≫ b=a) (hq : q ≫ c=b) (hs : s ≫ a=𝟙 S)
    (h : reducedStableChainMap a b i hi ≫ reducedStableChainMap b c q hq=0) (n : ℤ)
    (x : U.X (n-1)) (hx : U.d (n-1) (n-1-1) x=0) (y : V.X n)
    (hy : V.d n (n-1) y=i.f (n-1) x-i.f (n-1) (s.f (n-1) (a.f (n-1) x)))
    (w : W.X n) (hw : q.f n y=w) (hcw : c.f n w=0) (hwc : W.d n (n-1) w=0)
    (z : (kernel a).homology (n-1))
    (hz : homologyMap (kernel.ι a) (n-1) z=
      homologyMap s (n-1) (homologyMap a (n-1) (chainClass U (n-1) x hx))-chainClass U (n-1) x hx)
    (t : (kernel c).homology n) (ht : homologyMap (kernel.ι c) n t=chainClass W n w hwc) :
    ∃ γ : (homotopyCofiber (reducedStableChainMap a b i hi)).homology n,
      cofiberHomologyBoundary (reducedStableChainMap a b i hi) n γ=z ∧
        homologyMap (extensionChainCofiberMap (reducedStableChainMap a b i hi)
          (reducedStableChainMap b c q hq) h) n γ=t := by
  have hsb : (s ≫ i) ≫ b=𝟙 S := by rw [Category.assoc,hi,hs]
  have hsc : (s ≫ i ≫ q) ≫ c=𝟙 S := by rw [Category.assoc,Category.assoc,hq,hi,hs]
  let rA := stableAugmentationRetraction a s hs
  let rB := stableAugmentationRetraction b (s ≫ i) hsb
  let rC := stableAugmentationRetraction c (s ≫ i ≫ q) hsc
  let i' := reducedStableChainMap a b i hi
  let q' := reducedStableChainMap b c q hq
  have hrA : rA ≫ kernel.ι a=𝟙 U-a ≫ s := kernel.lift_ι _ _ _
  have hrB : rB ≫ kernel.ι b=𝟙 V-b ≫ s ≫ i := kernel.lift_ι _ _ _
  have hrC : rC ≫ kernel.ι c=𝟙 W-c ≫ s ≫ i ≫ q := kernel.lift_ι _ _ _
  have h₁ : rA ≫ i'=i ≫ rB := by
    apply (cancel_mono (kernel.ι b)).mp
    rw [Category.assoc,reducedStableChainMap_ι,← Category.assoc,hrA,Category.assoc,hrB]
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,
      Category.assoc,reassoc_of% hi]
  have h₂ : rB ≫ q'=q ≫ rC := by
    apply (cancel_mono (kernel.ι c)).mp
    rw [Category.assoc,reducedStableChainMap_ι,← Category.assoc,hrB,Category.assoc,hrC]
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,
      Category.assoc,reassoc_of% hq]
  have h₃ : s ≫ rA=0 := by
    apply (cancel_mono (kernel.ι a)).mp
    rw [Category.assoc,hrA,zero_comp,Preadditive.comp_sub,Category.comp_id,← Category.assoc,hs,
      Category.id_comp,sub_self]
  have hx' : (kernel a).d (n-1) (n-1-1) (rA.f (n-1) x)=0 := by
    have e := ConcreteCategory.congr_hom (rA.comm (n-1) (n-1-1)) x
    change (kernel a).d (n-1) (n-1-1) (rA.f (n-1) x)=rA.f (n-1-1) (U.d (n-1) (n-1-1) x) at e
    rw [e,hx,map_zero]
  have hy' : (kernel b).d n (n-1) (rB.f n y)=i'.f (n-1) (rA.f (n-1) x) := by
    have e := ConcreteCategory.congr_hom (rB.comm n (n-1)) y
    change (kernel b).d n (n-1) (rB.f n y)=rB.f (n-1) (V.d n (n-1) y) at e
    have f := ConcreteCategory.congr_hom (congrArg (fun m => m.f (n-1)) h₁) x
    change i'.f (n-1) (rA.f (n-1) x)=rB.f (n-1) (i.f (n-1) x) at f
    have g := ConcreteCategory.congr_hom (congrArg (fun m => m.f (n-1)) h₁) (s.f (n-1) (a.f (n-1) x))
    change i'.f (n-1) (rA.f (n-1) (s.f (n-1) (a.f (n-1) x)))=
      rB.f (n-1) (i.f (n-1) (s.f (n-1) (a.f (n-1) x))) at g
    have k := ConcreteCategory.congr_hom (congrArg (fun m => m.f (n-1)) h₃) (a.f (n-1) x)
    change rA.f (n-1) (s.f (n-1) (a.f (n-1) x))=0 at k
    rw [k,map_zero] at g
    rw [e,hy,map_sub,← f,← g,sub_zero]
  obtain ⟨γ,g₁,g₂⟩ := coneMap_lift i' q' h n (rA.f (n-1) x) hx' (rB.f n y) hy'
  have inj (K L : ChainComplex (ModuleCat.{u} ℚ) ℤ) (f : K ⟶ L) (g : L ⟶ K) (e : f ≫ g=𝟙 K) (m : ℤ) :
      Function.Injective (homologyMap f m) := by
    apply Function.LeftInverse.injective (g:=homologyMap g m)
    intro v
    have k : homologyMap f m ≫ homologyMap g m=𝟙 _ := by
      rw [← homologyMap_comp,e,homologyMap_id]
    exact ConcreteCategory.congr_hom k v
  have ia : kernel.ι a ≫ rA=𝟙 _ := by
    apply (cancel_mono (kernel.ι a)).mp
    rw [Category.assoc,hrA,Preadditive.comp_sub,Category.comp_id,← Category.assoc,kernel.condition,
      zero_comp,sub_zero,Category.id_comp]
  have ic : kernel.ι c ≫ rC=𝟙 _ := by
    apply (cancel_mono (kernel.ι c)).mp
    rw [Category.assoc,hrC,Preadditive.comp_sub,Category.comp_id,← Category.assoc,kernel.condition,
      zero_comp,sub_zero,Category.id_comp]
  refine ⟨γ,?_,?_⟩
  · rw [g₂]
    apply inj _ _ (kernel.ι a) rA ia (n-1)
    rw [map_neg,hz]
    have hv : U.d (n-1) (n-1-1) ((kernel.ι a).f (n-1) (rA.f (n-1) x))=0 := by
      have e := ConcreteCategory.congr_hom ((kernel.ι a).comm (n-1) (n-1-1)) (rA.f (n-1) x)
      change U.d (n-1) (n-1-1) ((kernel.ι a).f (n-1) (rA.f (n-1) x))=
        (kernel.ι a).f (n-1-1) ((kernel a).d (n-1) (n-1-1) (rA.f (n-1) x)) at e
      rw [e,hx',map_zero]
    rw [Novikov.ConeClass.chainClass_map (kernel.ι a) (n-1) _ hx' hv]
    have k : homologyMap (rA ≫ kernel.ι a) (n-1) (chainClass U (n-1) x hx)=
        chainClass U (n-1) ((kernel.ι a).f (n-1) (rA.f (n-1) x)) hv :=
      Novikov.ConeClass.chainClass_map (rA ≫ kernel.ι a) (n-1) x hx hv
    have l : homologyMap (rA ≫ kernel.ι a) (n-1) (chainClass U (n-1) x hx)=
        chainClass U (n-1) x hx-
          homologyMap s (n-1) (homologyMap a (n-1) (chainClass U (n-1) x hx)) := by
      rw [hrA,homologyMap_sub,homologyMap_id,homologyMap_comp]
      rfl
    rw [← k,l,neg_sub]
  · rw [g₁]
    apply inj _ _ (kernel.ι c) rC ic n
    rw [ht]
    have he : (kernel.ι c).f n (q'.f n (rB.f n y))=w := by
      have f := ConcreteCategory.congr_hom (congrArg (fun m => (m ≫ kernel.ι c).f n) h₂) y
      change (kernel.ι c).f n (q'.f n (rB.f n y))=(rC ≫ kernel.ι c).f n (q.f n y) at f
      rw [f,hrC,hw]
      change w-q.f n (i.f n (s.f n (c.f n w)))=w
      rw [hcw,map_zero,map_zero,map_zero,sub_zero]
    rw [Novikov.ConeClass.chainClass_map (kernel.ι c) n _ _ (by rw [he]; exact hwc)]
    exact Novikov.ConeClass.chainClass_congr _ n _ _ he _ _

theorem witt_diagonal_forms {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    [Algebra ℝ R] [StarModule ℝ R] (a : HermitianForm R) (c : HermitianFormData R (Fin a.size)) :
    Witt.ofData (Novikov.ConeClass.diagonalForm a.data c)=Witt.of ⟨a.size,c⟩-Witt.of a := by
  have double (b : HermitianFormData R (Fin a.size)) :
      Witt.ofData (Novikov.ConeClass.doubledForm b)=Witt.ofData b := by
    have e : Novikov.ConeClass.halvedForm (Novikov.ConeClass.doubledForm b)=b := by
      apply HermitianFormData.ext'
      · rfl
      · change (2 : ℂ) • ((1/2 : ℂ) • b.gram)=b.gram
        rw [smul_smul]
        norm_num
      · change (2 : ℂ)⁻¹ • ((1/2 : ℂ)⁻¹ • b.inverse)=b.inverse
        rw [smul_smul]
        norm_num
    exact (Novikov.ConeClass.witt_halved (Novikov.ConeClass.doubledForm b)).symm.trans
      (congrArg Witt.ofData e)
  have form (b : HermitianForm R) : Witt.ofData b.data=Witt.of b :=
    (Witt.of_isometry b b.data.toFin (b.data.reindexIsometry (Fintype.equivFin _))).symm
  rw [Novikov.ConeClass.witt_diagonal,double,double]
  exact congrArg₂ (· - ·) (form ⟨a.size,c⟩) (form a)

theorem witt_idempotent_difference {R : Type} [Ring R] [StarRing R] (f : R →⋆ₙ+* R)
    (hf : f.comp f=f) (a : HermitianForm R) : Witt.map f (Witt.of (a.map f)-Witt.of a)=0 := by
  have e : (a.map f).map f=a.map f := by
    rw [← HermitianForm.map_comp,hf]
  rw [map_sub,Witt.map_of,Witt.map_of,e,sub_self]

theorem hurewicz_witt_map_zero {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    (f : R →+* R) (h : ∀ x, f (star x)=star (f x)) (w : Witt R)
    (z : Witt.map (ringHomAsStar f h) w=0) :
    homologyMap (stableRingChainMap f h) 0 (ringHurewiczEquiv R 0 (1 ⊗ₜ[ℤ] wittToSymmetricL w))=0 := by
  have n : projectiveRingLMap f h 0 (wittToSymmetricL w)=
      wittToSymmetricL (Witt.map (ringHomAsStar f h) w) :=
    DFunLike.congr_fun (wittToSymmetricL_natural f h) w
  have v : projectiveRingLMap f h 0 (wittToSymmetricL w)=0 :=
    n.trans ((congrArg wittToSymmetricL z).trans (map_zero _))
  have e : rationalProjectiveRingLMap f h 0 (1 ⊗ₜ[ℤ] wittToSymmetricL w)=0 :=
    (congrArg (fun t => (1:ℚ) ⊗ₜ[ℤ] t) v).trans (TensorProduct.tmul_zero _ _)
  exact (ringHurewiczEquiv_natural f h 0 _).trans
    ((congrArg (ringHurewiczEquiv R 0) e).trans (map_zero _))

theorem cylinder_difference {R S T : Type} [Ring R] [StarRing R] [Ring S] [StarRing S] [Ring T]
    [StarRing T] (i : R →+* S) (hi : ∀ x, i (star x)=star (i x)) (κ : R →+* R)
    (hκ : ∀ x, κ (star x)=star (κ x)) (p : S →+* S) (hp : ∀ x, p (star x)=star (p x))
    (q : S →+* T) (hq : ∀ x, q (star x)=star (q x)) (t : T →+* T) (ht : ∀ x, t (star x)=star (t x))
    (h₁ : p.comp i=i.comp κ) (h₂ : q.comp p=t.comp q) (v : (stableRingChains R).X 0)
    (E : (stableRingChains S).X 1) (hE : (stableRingChains S).d 1 0 E=(stableRingChainMap i hi).f 0 v) :
    (stableRingChains S).d 1 0 (E-(stableRingChainMap p hp).f 1 E)=
        (stableRingChainMap i hi).f 0 v-(stableRingChainMap i hi).f 0 ((stableRingChainMap κ hκ).f 0 v) ∧
      (stableRingChainMap q hq).f 1 (E-(stableRingChainMap p hp).f 1 E)=
        (stableRingChainMap q hq).f 1 E-
          (stableRingChainMap t ht).f 1 ((stableRingChainMap q hq).f 1 E) := by
  have first : stableRingChainMap i hi ≫ stableRingChainMap p hp=
      stableRingChainMap κ hκ ≫ stableRingChainMap i hi :=
    (stableRingChainMap_comp _ _ _ _).trans (Eq.trans (stableRingChainMap_congr _ _ _ _ h₁)
      (stableRingChainMap_comp _ _ _ _).symm)
  have second : stableRingChainMap p hp ≫ stableRingChainMap q hq=
      stableRingChainMap q hq ≫ stableRingChainMap t ht :=
    (stableRingChainMap_comp _ _ _ _).trans (Eq.trans (stableRingChainMap_congr _ _ _ _ h₂)
      (stableRingChainMap_comp _ _ _ _).symm)
  constructor
  · have comm := ConcreteCategory.congr_hom ((stableRingChainMap p hp).comm 1 0) E
    change (stableRingChains S).d 1 0 ((stableRingChainMap p hp).f 1 E)=
      (stableRingChainMap p hp).f 0 ((stableRingChains S).d 1 0 E) at comm
    have value := ConcreteCategory.congr_hom (congrArg (fun m => m.f 0) first) v
    change (stableRingChainMap p hp).f 0 ((stableRingChainMap i hi).f 0 v)=
      (stableRingChainMap i hi).f 0 ((stableRingChainMap κ hκ).f 0 v) at value
    rw [map_sub,comm,hE,value]
  · have value := ConcreteCategory.congr_hom (congrArg (fun m => m.f 1) second) E
    change (stableRingChainMap q hq).f 1 ((stableRingChainMap p hp).f 1 E)=
      (stableRingChainMap t ht).f 1 ((stableRingChainMap q hq).f 1 E) at value
    rw [map_sub,value]

theorem augmented_difference {T U : Type} [Ring T] [StarRing T] [Ring U] [StarRing U]
    (t : T →+* T) (ht : ∀ x, t (star x)=star (t x)) (a : T →+* U) (ha : ∀ x, a (star x)=star (a x))
    (h : a.comp t=a) (u : (stableRingChains T).X 1) :
    (stableRingChainMap a ha).f 1 (u-(stableRingChainMap t ht).f 1 u)=0 := by
  have square : stableRingChainMap t ht ≫ stableRingChainMap a ha=stableRingChainMap a ha :=
    (stableRingChainMap_comp _ _ _ _).trans (stableRingChainMap_congr _ _ _ _ h)
  have value := ConcreteCategory.congr_hom (congrArg (fun m => m.f 1) square) u
  change (stableRingChainMap a ha).f 1 ((stableRingChainMap t ht).f 1 u)=
    (stableRingChainMap a ha).f 1 u at value
  rw [map_sub,value,sub_self]

theorem exists_reduced_lift_one {U V W S : ChainComplex (ModuleCat.{u} ℚ) ℤ} (a : U ⟶ S) (b : V ⟶ S)
    (c : W ⟶ S) (i : U ⟶ V) (q : V ⟶ W) (s : S ⟶ U) (hi : i ≫ b=a) (hq : q ≫ c=b) (hs : s ≫ a=𝟙 S)
    (h : reducedStableChainMap a b i hi ≫ reducedStableChainMap b c q hq=0)
    (x : U.X 0) (hx : U.d 0 (0-1) x=0) (y : V.X 1)
    (hy : V.d 1 0 y=i.f 0 x-i.f 0 (s.f 0 (a.f 0 x)))
    (w : W.X 1) (hw : q.f 1 y=w) (hcw : c.f 1 w=0) (hwc : W.d 1 (1-1) w=0)
    (z : (kernel a).homology 0)
    (hz : homologyMap (kernel.ι a) 0 z=homologyMap s 0 (homologyMap a 0 (chainClass U 0 x hx))-chainClass U 0 x hx)
    (t : (kernel c).homology 1) (ht : homologyMap (kernel.ι c) 1 t=chainClass W 1 w hwc) :
    ∃ γ : (homotopyCofiber (reducedStableChainMap a b i hi)).homology 1,
      cofiberHomologyBoundary (reducedStableChainMap a b i hi) 1 γ=z ∧
        homologyMap (extensionChainCofiberMap (reducedStableChainMap a b i hi)
          (reducedStableChainMap b c q hq) h) 1 γ=t :=
  exists_reduced_lift a b c i q s hi hq hs h 1 x hx y hy w hw hcw hwc z hz t ht

theorem exists_extension_lift {A B : Type} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [StarModule ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [NonUnitalRing B] [StarRing B]
    [Module ℂ B] [StarModule ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] (f : A →⋆ₙₐ[ℂ] B)
    (x : (stableRingChains (Unitization ℂ (nonUnitalKernel f))).X 0)
    (hx : (stableRingChains (Unitization ℂ (nonUnitalKernel f))).d 0 (0-1) x=0)
    (y : (stableRingChains (Unitization ℂ A)).X 1)
    (hy : (stableRingChains (Unitization ℂ A)).d 1 0 y=
      (stableUnitizationMap (nonUnitalKernelInclusion f)).f 0 x-
        (stableUnitizationMap (nonUnitalKernelInclusion f)).f 0
          ((stableScalarSection (nonUnitalKernel f)).f 0 ((stableAugmentation (nonUnitalKernel f)).f 0 x)))
    (w : (stableRingChains (Unitization ℂ B)).X 1) (hw : (stableUnitizationMap f).f 1 y=w)
    (hcw : (stableAugmentation B).f 1 w=0) (hwc : (stableRingChains (Unitization ℂ B)).d 1 (1-1) w=0)
    (z : (stableReducedRingChains (nonUnitalKernel f)).homology 0)
    (hz : homologyMap (kernel.ι (stableAugmentation (nonUnitalKernel f))) 0 z=
      homologyMap (stableScalarSection (nonUnitalKernel f)) 0
        (homologyMap (stableAugmentation (nonUnitalKernel f)) 0
          (chainClass (stableRingChains (Unitization ℂ (nonUnitalKernel f))) 0 x hx))-
        chainClass (stableRingChains (Unitization ℂ (nonUnitalKernel f))) 0 x hx)
    (t : (stableReducedRingChains B).homology 1)
    (ht : homologyMap (kernel.ι (stableAugmentation B)) 1 t=
      chainClass (stableRingChains (Unitization ℂ B)) 1 w hwc) :
    ∃ γ : (homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion f))).homology 1,
      cofiberHomologyBoundary (stableReducedRingMap (nonUnitalKernelInclusion f)) 1 γ=z ∧
        homologyMap (stableBanachExtensionCofiberMap f) 1 γ=t :=
  exists_reduced_lift_one (stableAugmentation (nonUnitalKernel f)) (stableAugmentation A)
    (stableAugmentation B) (stableUnitizationMap (nonUnitalKernelInclusion f)) (stableUnitizationMap f)
    (stableScalarSection (nonUnitalKernel f)) (stableUnitizationMap_augmentation _)
    (stableUnitizationMap_augmentation _) (stableScalarSection_augmentation (B:=nonUnitalKernel f))
    (stableReducedKernel_comp_zero f) x hx y hy w hw hcw hwc z hz t ht

variable (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
  [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]

def kernelFormDifference (a : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D)))) :
    RationalWitt (Unitization ℂ (nonUnitalKernel (coneEnd D))) :=
  (1:ℚ) ⊗ₜ[ℤ] Witt.of a-
    (1:ℚ) ⊗ₜ[ℤ] Witt.of (a.map (NonUnitalStarRingHom.ofClass (kernelScalar D)))

omit [CompleteSpace D] in
theorem kernelScalar_eq_inl (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) :
    kernelScalar D r=Unitization.inl r.fst := by
  change algebraMap ℂ (Unitization ℂ (nonUnitalKernel (coneEnd D))) r.fst+0=_
  rw [add_zero,Unitization.algebraMap_eq_inl]

omit [CompleteSpace D] in
theorem kernelFormDifference_reduced
    (a : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D)))) :
    kernelFormDifference D a ∈
      (RationalWitt.map (augmentation (nonUnitalKernel (coneEnd D)))).ker := by
  have h : (augmentation (nonUnitalKernel (coneEnd D))).comp
      (NonUnitalStarRingHom.ofClass (kernelScalar D)) =
        augmentation (nonUnitalKernel (coneEnd D)) := by
    apply NonUnitalStarRingHom.ext
    intro r
    change (kernelScalar D r).fst=r.fst
    rw [kernelScalar_eq_inl,Unitization.fst_inl]
  rw [LinearMap.mem_ker,kernelFormDifference,map_sub,sub_eq_zero]
  have e : (1:ℚ) ⊗ₜ[ℤ] Witt.of (a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))) =
      RationalWitt.map (NonUnitalStarRingHom.ofClass (kernelScalar D)) ((1:ℚ) ⊗ₜ[ℤ] Witt.of a) := by
    rw [RationalWitt.map_tmul,Witt.map_of]
  rw [e,← LinearMap.comp_apply,← RationalWitt.map_comp,h]

def kernelFormClass (a : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D)))) :
    ReducedRationalWitt (nonUnitalKernel (coneEnd D)) :=
  ⟨kernelFormDifference D a,kernelFormDifference_reduced D a⟩

omit [CompleteSpace D] in
theorem exists_kernelFormClass (x : ReducedRationalWitt (nonUnitalKernel (coneEnd D))) :
    ∃ (N : ℕ) (a : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D)))),
      0 < N ∧ (N:ℤ) • x=kernelFormClass D a := by
  obtain ⟨N,w,hN,hw⟩ := exists_natSmul_eq_one_tmul x.val
  let : Algebra ℝ (Unitization ℂ (nonUnitalKernel (coneEnd D))) :=
    Algebra.compHom _ (algebraMap ℝ ℂ)
  have : StarModule ℝ (Unitization ℂ (nonUnitalKernel (coneEnd D))) := ⟨fun r b => by
    change star ((algebraMap ℝ ℂ r) • b)=(algebraMap ℝ ℂ (star r)) • star b
    rw [star_smul,algebraMap_star_comm]⟩
  obtain ⟨a,rfl⟩ := Witt.exists_form w
  refine ⟨N,a,hN,Subtype.ext ?_⟩
  change N • x.val=kernelFormDifference D a
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  have hz : RationalWitt.map (augmentation (nonUnitalKernel (coneEnd D)))
      ((1:ℚ) ⊗ₜ[ℤ] Witt.of a)=0 := by
    rw [← hw,map_smul,LinearMap.mem_ker.mp x.property,smul_zero]
  have hs : (1:ℚ) ⊗ₜ[ℤ] Witt.of (a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))) =
      RationalWitt.map (scalarSection (nonUnitalKernel (coneEnd D)))
        (RationalWitt.map (augmentation (nonUnitalKernel (coneEnd D)))
          ((1:ℚ) ⊗ₜ[ℤ] Witt.of a)) := by
    have h : (scalarSection (nonUnitalKernel (coneEnd D))).comp
        (augmentation (nonUnitalKernel (coneEnd D))) =
          NonUnitalStarRingHom.ofClass (kernelScalar D) := by
      apply NonUnitalStarRingHom.ext
      intro r
      exact (kernelScalar_eq_inl D r).symm
    rw [← LinearMap.comp_apply,← RationalWitt.map_comp,h,RationalWitt.map_tmul,Witt.map_of]
  rw [kernelFormDifference,hs,hz,map_zero,sub_zero,hw]

theorem coneCofiber_bijective_one_of_lifts
    (m : ReducedRationalWitt (nonUnitalKernel (coneEnd D)) →+ ReducedProjectiveRationalL D 1)
    (hm : Function.Bijective m)
    (h : ∀ a : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D))),
      ∃ γ : (homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D)))).homology 1,
        cofiberHomologyBoundary (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D))) 1 γ =
          coneHurewicz (nonUnitalKernel (coneEnd D)) 0
            (reducedWittSymmetricLEquiv (nonUnitalKernel (coneEnd D)) (kernelFormClass D a)) ∧
        homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) 1 γ =
          coneHurewicz D 1 (m (kernelFormClass D a))) :
    Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) 1) := by
  let b : (homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D)))).homology 1 →+
      (stableReducedRingChains (nonUnitalKernel (coneEnd D))).homology 0 :=
    cofiberHomologyBoundary (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D))) 1
  have hb : Function.Bijective b := coneBoundary_bijective D 1
  let u : ReducedRationalWitt (nonUnitalKernel (coneEnd D)) ≃+
      (stableReducedRingChains (nonUnitalKernel (coneEnd D))).homology 0 :=
    (reducedWittSymmetricLEquiv (nonUnitalKernel (coneEnd D))).toAddEquiv.trans
      (coneHurewicz (nonUnitalKernel (coneEnd D)) 0)
  let f : (homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D)))).homology 1 →+
      (stableReducedRingChains D).homology 1 :=
    (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) 1).hom.toAddMonoidHom
  change Function.Bijective f
  refine bijective_of_multiple_lifts u b hb f m hm (coneHurewicz D 1) (fun x => ?_)
  exact exists_of_multiple (fun y => ∃ γ, b γ=u y ∧ f γ=coneHurewicz D 1 (m y)) (kernelFormClass D)
    h x (exists_kernelFormClass D x)

def pathScalar : Unitization ℂ (PathCone D) →⋆ₐ[ℂ] Unitization ℂ (PathCone D) :=
  Unitization.starLift 0

def baseScalar : Unitization ℂ D →⋆ₐ[ℂ] Unitization ℂ D := Unitization.starLift 0

omit [CompleteSpace D] in
theorem pathScalar_eq_inl (r : Unitization ℂ (PathCone D)) : pathScalar D r=Unitization.inl r.fst := by
  change algebraMap ℂ (Unitization ℂ (PathCone D)) r.fst+0=_
  rw [add_zero,Unitization.algebraMap_eq_inl]

omit [CompleteSpace D] [ContinuousStar D] in
theorem baseScalar_eq_inl (r : Unitization ℂ D) : baseScalar D r=Unitization.inl r.fst := by
  change algebraMap ℂ (Unitization ℂ D) r.fst+0=_
  rw [add_zero,Unitization.algebraMap_eq_inl]

def liftInclusion : Unitization ℂ (nonUnitalKernel (coneEnd D)) →⋆ₐ[ℂ] Unitization ℂ (PathCone D) :=
  Unitization.starMap (nonUnitalKernelInclusion (coneEnd D))

def liftEvaluation : Unitization ℂ (PathCone D) →⋆ₐ[ℂ] Unitization ℂ D :=
  Unitization.starMap (coneEnd D)

omit [CompleteSpace D] in
theorem pathScalar_inclusion :
    (pathScalar D).comp (liftInclusion D)=(liftInclusion D).comp (kernelScalar D) := by
  apply StarAlgHom.ext
  intro r
  change pathScalar D (liftInclusion D r)=liftInclusion D (kernelScalar D r)
  rw [pathScalar_eq_inl,kernelScalar_eq_inl]
  apply Unitization.ext
  · exact (unitizationMap_fst _ _ : (liftInclusion D r).fst=r.fst).trans
      (unitizationMap_fst _ _ : (liftInclusion D (Unitization.inl r.fst)).fst=r.fst).symm
  · refine Eq.trans ?_ ((unitizationMap_snd _ _ :
        (liftInclusion D (Unitization.inl r.fst)).snd=nonUnitalKernelInclusion (coneEnd D) 0).trans
          (map_zero _)).symm
    rfl

omit [CompleteSpace D] in
theorem liftEvaluation_scalar :
    (liftEvaluation D).comp (pathScalar D)=(baseScalar D).comp (liftEvaluation D) := by
  apply StarAlgHom.ext
  intro r
  change liftEvaluation D (pathScalar D r)=baseScalar D (liftEvaluation D r)
  rw [pathScalar_eq_inl,baseScalar_eq_inl]
  apply Unitization.ext
  · exact (unitizationMap_fst _ _ : (liftEvaluation D (Unitization.inl r.fst)).fst=r.fst).trans
      (unitizationMap_fst _ _ : (liftEvaluation D r).fst=r.fst).symm
  · refine ((unitizationMap_snd _ _ :
        (liftEvaluation D (Unitization.inl r.fst)).snd=coneEnd D 0).trans (map_zero _)).trans ?_
    rfl

omit [CompleteSpace D] in
theorem baseScalar_evaluation :
    (baseScalar D).comp ((liftEvaluation D).comp (liftInclusion D))=
      (liftEvaluation D).comp (liftInclusion D) := by
  apply StarAlgHom.ext
  intro r
  change baseScalar D (liftEvaluation D (liftInclusion D r))=liftEvaluation D (liftInclusion D r)
  have first : (liftEvaluation D (liftInclusion D r)).fst=r.fst :=
    (unitizationMap_fst _ _).trans (unitizationMap_fst _ _)
  have second : (liftEvaluation D (liftInclusion D r)).snd=0 := by
    have h₁ : (liftEvaluation D (liftInclusion D r)).snd=coneEnd D (liftInclusion D r).snd :=
      unitizationMap_snd _ _
    have h₂ : (liftInclusion D r).snd=nonUnitalKernelInclusion (coneEnd D) r.snd := unitizationMap_snd _ _
    rw [h₁,h₂]
    exact r.snd.property
  rw [baseScalar_eq_inl,first]
  apply Unitization.ext
  · exact first.symm
  · exact second.symm

omit [CompleteSpace D] in
theorem kernelScalar_idem : (kernelScalar D).comp (kernelScalar D)=kernelScalar D := by
  apply StarAlgHom.ext
  intro r
  change kernelScalar D (kernelScalar D r)=kernelScalar D r
  rw [kernelScalar_eq_inl,kernelScalar_eq_inl,Unitization.fst_inl]

omit [CompleteSpace D] [ContinuousStar D] in
theorem baseScalar_unitization (x : BanachUnitization D) :
    baseScalar D (unitizationStarRing D x)=unitizationStarRing D (scalarStar D x) := by
  rw [baseScalar_eq_inl]
  rfl

attribute [local instance] loopFormRealAlgebra loopFormRealStar loopFormNormedAlgebra
  loopFormCircleModule

theorem exists_coneTransport_normalized {ι : Type} [Fintype ι]
    (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι) :
    ∃ (T : CircleFormTransport (loopForm D a))
      (W : (a.map (coneInclusionStar D)).Isometry
          ((a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))).map (coneInclusionStar D))),
      W.forward.map (coneEvalStar D)=(coneEndpoint D a T).forward ∧
        (coneEndpoint D a T).forward.map (baseScalar D)=
          ((a.map (coneInclusionStar D)).map (coneEvalStar D)).projection := by
  refine Exists.elim (normalized_transport D (loopForm D a) (loopForm_scalar D a).1 (loopForm_scalar D a).2)
    (fun T hT => ?_)
  refine Exists.elim (transport_gauge D (loopForm D a) (loopForm_scalar D a).1 (loopForm_scalar D a).2 T hT)
    (fun M hM => ?_)
  refine Exists.elim (lift_matrix D _ (loopForm_base D a) M.forward hM.2.2.1 hM.1) (fun F hF => ?_)
  refine Exists.elim (lift_matrix D _ (loopForm_base D a) M.backward hM.2.2.2.1 hM.2.1) (fun G hG => ?_)
  refine Exists.elim (cone_lift D a M F G hF hG) (fun W hW => ?_)
  have end_forward : (coneEndpoint D a T).forward=T.endpoint.forward.map (unitizationStarRing D) := by
    unfold coneEndpoint
    rw [HermitianFormData.Isometry.castForms_forward]
    rfl
  refine ⟨T,W,?_,?_⟩
  · rw [end_forward,hW]
    ext i j : 1
    change coneEvalStar D (F i j)=unitizationStarRing D (T.endpoint.forward i j)
    rw [coneEval_eq,hF i j]
    exact congrArg (unitizationStarRing D) (congrFun (congrFun hM.2.2.2.2 i) j)
  · rw [end_forward,← endpoint_form D a]
    ext i j : 1
    change baseScalar D (unitizationStarRing D (T.endpoint.forward i j))=
      unitizationStarRing D ((circleBaseForm (loopForm D a)).projection i j)
    rw [baseScalar_unitization]
    refine congrArg (unitizationStarRing D) ?_
    rw [T.endpoint_forward]
    have e := congrArg (fun f : C(I,BanachUnitization D) => f 1) (congrFun (congrFun hT i) j)
    exact e.trans (congrFun (congrFun (congrArg HermitianFormData.projection
      (circleConstant_eval (loopForm D a) 1)) i) j)

omit [CompleteSpace D] in
theorem coneCofiber_data_lift
    (a : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D))))
    (T : CircleFormTransport (loopForm D a.data))
    (HT : ProjectiveHomUniqueHalf (C:=RingFree (Unitization ℂ D)))
    (y : ReducedProjectiveRationalL D 1)
    (hy : y.val=(1:ℚ) ⊗ₜ[ℤ] hermitianTorusClass
      ((a.data.map (coneInclusionStar D)).map (coneEvalStar D)) (coneEndpoint D a.data T) HT)
    (V : stageAd (singleObjAdjointData (Unitization ℂ (nonUnitalKernel (coneEnd D)))) 0 0)
    (E : stageAd (singleObjAdjointData (Unitization ℂ (PathCone D))) 0 1)
    (hE : (stableRingChains (Unitization ℂ (PathCone D))).d 1 0
        ((ringData (Unitization ℂ (PathCone D))).stableGenerator 0 1 1 rfl E)=
      (stableRingChainMap (liftInclusion D).toRingHom (map_star (liftInclusion D))).f 0
        ((ringData (Unitization ℂ (nonUnitalKernel (coneEnd D)))).stableGenerator 0 0 0 rfl V))
    (hV : (stableRingChains (Unitization ℂ (nonUnitalKernel (coneEnd D)))).d 0 (0-1)
      ((ringData (Unitization ℂ (nonUnitalKernel (coneEnd D)))).stableGenerator 0 0 0 rfl V)=0)
    (classV : Banach.chainClass (stableRingChains (Unitization ℂ (nonUnitalKernel (coneEnd D)))) 0
        ((ringData (Unitization ℂ (nonUnitalKernel (coneEnd D)))).stableGenerator 0 0 0 rfl V) hV=
      ringHurewiczEquiv (Unitization ℂ (nonUnitalKernel (coneEnd D))) 0 (1 ⊗ₜ[ℤ] wittToSymmetricL (Witt.ofData
        (Novikov.ConeClass.diagonalForm a.data
          (a.data.map (NonUnitalStarRingHom.ofClass (kernelScalar D)))))))
    (hw : (stableRingChains (Unitization ℂ D)).d 1 (1-1)
      ((stableRingChainMap (liftEvaluation D).toRingHom (map_star (liftEvaluation D))).f 1
          ((ringData (Unitization ℂ (PathCone D))).stableGenerator 0 1 1 rfl E)-
        (stableRingChainMap (baseScalar D).toRingHom (map_star (baseScalar D))).f 1
          ((stableRingChainMap (liftEvaluation D).toRingHom (map_star (liftEvaluation D))).f 1
            ((ringData (Unitization ℂ (PathCone D))).stableGenerator 0 1 1 rfl E)))=0)
    (classw : Banach.chainClass (stableRingChains (Unitization ℂ D)) 1
      ((stableRingChainMap (liftEvaluation D).toRingHom (map_star (liftEvaluation D))).f 1
          ((ringData (Unitization ℂ (PathCone D))).stableGenerator 0 1 1 rfl E)-
        (stableRingChainMap (baseScalar D).toRingHom (map_star (baseScalar D))).f 1
          ((stableRingChainMap (liftEvaluation D).toRingHom (map_star (liftEvaluation D))).f 1
            ((ringData (Unitization ℂ (PathCone D))).stableGenerator 0 1 1 rfl E))) hw=
      ringHurewiczEquiv (Unitization ℂ D) 1 (1 ⊗ₜ[ℤ] hermitianTorusClass
        ((a.data.map (coneInclusionStar D)).map (coneEvalStar D)) (coneEndpoint D a.data T) HT)) :
    ∃ γ : (homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D)))).homology 1,
      cofiberHomologyBoundary (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D))) 1 γ =
        coneHurewicz (nonUnitalKernel (coneEnd D)) 0
          (reducedWittSymmetricLEquiv (nonUnitalKernel (coneEnd D)) (kernelFormClass D a)) ∧
      homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) 1 γ = coneHurewicz D 1 y := by
  let R := Unitization ℂ (nonUnitalKernel (coneEnd D))
  let c := a.data.map (NonUnitalStarRingHom.ofClass (kernelScalar D))
  let X := wittToSymmetricL (Witt.ofData (Novikov.ConeClass.diagonalForm a.data c))
  have wittDifference : Witt.ofData (Novikov.ConeClass.diagonalForm a.data c)=
      Witt.of (a.map (NonUnitalStarRingHom.ofClass (kernelScalar D)))-Witt.of a := by
    let : Algebra ℝ R := Algebra.compHom _ (algebraMap ℝ ℂ)
    have : StarModule ℝ R := ⟨fun r b => by
      change star ((algebraMap ℝ ℂ r) • b)=(algebraMap ℝ ℂ (star r)) • star b
      rw [star_smul,algebraMap_star_comm]⟩
    exact witt_diagonal_forms a c
  have scalar_zero : Witt.map (NonUnitalStarRingHom.ofClass (kernelScalar D))
      (Witt.ofData (Novikov.ConeClass.diagonalForm a.data c))=0 :=
    (congrArg (Witt.map (NonUnitalStarRingHom.ofClass (kernelScalar D))) wittDifference).trans
      (witt_idempotent_difference (NonUnitalStarRingHom.ofClass (kernelScalar D))
        (NonUnitalStarRingHom.ext fun r => DFunLike.congr_fun (kernelScalar_idem D) r) a)
  let κ := (kernelScalar D).toRingHom
  have κs : ∀ r, κ (star r)=star (κ r) := map_star (kernelScalar D)
  have augmentScalar : stableAugmentation (nonUnitalKernel (coneEnd D)) ≫
      stableScalarSection (nonUnitalKernel (coneEnd D))=stableRingChainMap κ κs := by
    refine (stableRingChainMap_comp _ _ (fun x => Unitization.fst_star x) Unitization.inl_star).trans
      (stableRingChainMap_congr _ _ _ κs (RingHom.ext fun r => ?_))
    change Unitization.inl r.fst=kernelScalar D r
    rw [kernelScalar_eq_inl]
  have zero : homologyMap (stableRingChainMap κ κs) 0 (ringHurewiczEquiv R 0 (1 ⊗ₜ[ℤ] X))=0 :=
    hurewicz_witt_map_zero κ κs _ scalar_zero
  have compInclusion : (pathScalar D).toRingHom.comp (liftInclusion D).toRingHom=
      (liftInclusion D).toRingHom.comp κ :=
    RingHom.ext fun r => DFunLike.congr_fun (pathScalar_inclusion D) r
  have compEvaluation : (liftEvaluation D).toRingHom.comp (pathScalar D).toRingHom=
      (baseScalar D).toRingHom.comp (liftEvaluation D).toRingHom :=
    RingHom.ext fun r => DFunLike.congr_fun (liftEvaluation_scalar D) r
  have augmentBase : (Unitization.fstHom ℂ D).toRingHom.comp (baseScalar D).toRingHom=
      (Unitization.fstHom ℂ D).toRingHom := by
    refine RingHom.ext fun r => ?_
    change (baseScalar D r).fst=r.fst
    rw [baseScalar_eq_inl,Unitization.fst_inl]
  have difference := cylinder_difference (liftInclusion D).toRingHom (map_star (liftInclusion D)) κ κs
    (pathScalar D).toRingHom (map_star (pathScalar D)) (liftEvaluation D).toRingHom
    (map_star (liftEvaluation D)) (baseScalar D).toRingHom (map_star (baseScalar D)) compInclusion
    compEvaluation _ _ hE
  have formClass : (reducedWittSymmetricLEquiv (nonUnitalKernel (coneEnd D)) (kernelFormClass D a)).val=
      -((1:ℚ) ⊗ₜ[ℤ] X) := by
    change (1:ℚ) ⊗ₜ[ℤ] wittToSymmetricL (Witt.of a)-
      (1:ℚ) ⊗ₜ[ℤ] wittToSymmetricL (Witt.of (a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))))=
        -((1:ℚ) ⊗ₜ[ℤ] wittToSymmetricL (Witt.ofData (Novikov.ConeClass.diagonalForm a.data c)))
    have v : X=wittToSymmetricL (Witt.of (a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))))-
        wittToSymmetricL (Witt.of a) :=
      (congrArg wittToSymmetricL wittDifference).trans (map_sub _ _ _)
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg
      ((TensorProduct.tmul_sub _ _ _).symm.trans (congrArg (fun t => (1:ℚ) ⊗ₜ[ℤ] t) v.symm)))
  have scalarValue := ConcreteCategory.congr_hom (congrArg (fun m => m.f 0) augmentScalar.symm)
    ((ringData R).stableGenerator 0 0 0 rfl V)
  have hyV := difference.1.trans (congrArg (fun t =>
    (stableRingChainMap (liftInclusion D).toRingHom (map_star (liftInclusion D))).f 0
      ((ringData R).stableGenerator 0 0 0 rfl V)-
      (stableRingChainMap (liftInclusion D).toRingHom (map_star (liftInclusion D))).f 0 t) scalarValue)
  exact exists_extension_lift (coneEnd D) ((ringData R).stableGenerator 0 0 0 rfl V) hV _ hyV _
    difference.2 (augmented_difference _ _ _ _ augmentBase _) hw
    (coneHurewicz (nonUnitalKernel (coneEnd D)) 0
      (reducedWittSymmetricLEquiv (nonUnitalKernel (coneEnd D)) (kernelFormClass D a)))
    (by
      refine (stableReducedProjectiveLHurewicz_inclusion (nonUnitalKernel (coneEnd D)) 0
        (ringHurewiczEquiv R 0) (ringHurewiczEquiv ℂ 0)
        (coneHurewicz_augmentation (nonUnitalKernel (coneEnd D)) 0) _).trans ?_
      refine (congrArg (ringHurewiczEquiv R 0) formClass).trans (((ringHurewiczEquiv R 0).map_neg _).trans ?_)
      have e : homologyMap (stableScalarSection (nonUnitalKernel (coneEnd D))) 0
          (homologyMap (stableAugmentation (nonUnitalKernel (coneEnd D))) 0
            (ringHurewiczEquiv R 0 (1 ⊗ₜ[ℤ] X)))=0 := by
        rw [← ConcreteCategory.comp_apply,← homologyMap_comp,augmentScalar]
        exact zero
      have e' := (congrArg (fun v => homologyMap (stableScalarSection (nonUnitalKernel (coneEnd D))) 0
        (homologyMap (stableAugmentation (nonUnitalKernel (coneEnd D))) 0 v)) classV).trans e
      exact (congrArg Neg.neg classV.symm).trans ((zero_sub _).symm.trans
        (congrArg (fun t => t-Banach.chainClass (stableRingChains R) 0
          ((ringData R).stableGenerator 0 0 0 rfl V) hV) e'.symm)))
    (coneHurewicz D 1 y)
    (by
      refine (stableReducedProjectiveLHurewicz_inclusion D 1 (ringHurewiczEquiv (Unitization ℂ D) 1)
        (ringHurewiczEquiv ℂ 1) (coneHurewicz_augmentation D 1) y).trans ?_
      rw [hy]
      exact classw.symm)

omit [CompleteSpace D] in
theorem coneCofiber_form_lift
    (a : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D))))
    (T : CircleFormTransport (loopForm D a.data))
    (W : (a.data.map (coneInclusionStar D)).Isometry
        ((a.data.map (NonUnitalStarRingHom.ofClass (kernelScalar D))).map (coneInclusionStar D)))
    (hU : W.forward.map (coneEvalStar D)=(coneEndpoint D a.data T).forward)
    (hW : (coneEndpoint D a.data T).forward.map (baseScalar D)=
      ((a.data.map (coneInclusionStar D)).map (coneEvalStar D)).projection)
    (HT : ProjectiveHomUniqueHalf (C:=RingFree (Unitization ℂ D)))
    (y : ReducedProjectiveRationalL D 1)
    (hy : y.val=(1:ℚ) ⊗ₜ[ℤ] hermitianTorusClass
      ((a.data.map (coneInclusionStar D)).map (coneEvalStar D)) (coneEndpoint D a.data T) HT) :
    ∃ γ : (homotopyCofiber (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D)))).homology 1,
      cofiberHomologyBoundary (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D))) 1 γ =
        coneHurewicz (nonUnitalKernel (coneEnd D)) 0
          (reducedWittSymmetricLEquiv (nonUnitalKernel (coneEnd D)) (kernelFormClass D a)) ∧
      homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) 1 γ = coneHurewicz D 1 y := by
  let R := Unitization ℂ (nonUnitalKernel (coneEnd D))
  let c := a.data.map (NonUnitalStarRingHom.ofClass (kernelScalar D))
  let d := (a.data.map (coneInclusionStar D)).map (coneEvalStar D)
  have h2 : (c.map (NonUnitalStarRingHom.ofClass (liftInclusion D))).map
      (NonUnitalStarRingHom.ofClass (liftEvaluation D))=d := by
    have value (r : R) : liftEvaluation D (liftInclusion D (kernelScalar D r))=
        liftEvaluation D (liftInclusion D r) := by
      have p := DFunLike.congr_fun (pathScalar_inclusion D) r
      change pathScalar D (liftInclusion D r)=liftInclusion D (kernelScalar D r) at p
      have q := DFunLike.congr_fun (liftEvaluation_scalar D) (liftInclusion D r)
      change liftEvaluation D (pathScalar D (liftInclusion D r))=
        baseScalar D (liftEvaluation D (liftInclusion D r)) at q
      have s := DFunLike.congr_fun (baseScalar_evaluation D) r
      change baseScalar D (liftEvaluation D (liftInclusion D r))=liftEvaluation D (liftInclusion D r) at s
      rw [← p,q,s]
    apply HermitianFormData.ext' <;> ext i j : 1 <;> exact value _
  have cylinder := Novikov.ConeClass.cylinder_class (liftInclusion D) (liftEvaluation D) (baseScalar D)
    (baseScalar_evaluation D) a.data c W d rfl h2 (coneEndpoint D a.data T) hU hW
  exact cylinder.elim fun V s => s.elim fun E t => t.2.1.elim fun hV classV =>
    (t.2.2 HT).elim fun hw classw =>
      coneCofiber_data_lift D a T HT y hy V E t.1 hV classV hw classw

theorem coneCofiber_bijective_one_of_monodromy
    (m : ReducedRationalWitt (nonUnitalKernel (coneEnd D)) →+ ReducedProjectiveRationalL D 1)
    (hm : Function.Bijective m)
    (hval : ∀ (a : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D))))
      (T : CircleFormTransport (loopForm D a.data))
      (HT : ProjectiveHomUniqueHalf (C:=RingFree (Unitization ℂ D))),
      (m (kernelFormClass D a)).val=(1:ℚ) ⊗ₜ[ℤ] hermitianTorusClass
        ((a.data.map (coneInclusionStar D)).map (coneEvalStar D)) (coneEndpoint D a.data T) HT) :
    Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) 1) := by
  refine coneCofiber_bijective_one_of_lifts D m hm (fun a => ?_)
  obtain ⟨T,W,hU,hW⟩ := exists_coneTransport_normalized D a.data
  exact coneCofiber_form_lift D a T W hU hW (complexRingUniqueHalf (Unitization ℂ D)) _
    (hval a T (complexRingUniqueHalf (Unitization ℂ D)))

end Novikov.Banach
