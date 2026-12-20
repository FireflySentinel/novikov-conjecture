module

public import Novikov.AssemblyConeShift
public import Novikov.AssemblyConeNatural
public import Novikov.AssemblyConeEdge

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Novikov.LTheory

namespace Novikov.Banach

universe u

section Classes

variable (K : ChainComplex (ModuleCat.{u} ℚ) ℤ)

def elementHom {M : ModuleCat.{u} ℚ} (v : M) : ModuleCat.of ℚ (ULift.{u} ℚ) ⟶ M :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℚ M v).comp ULift.moduleEquiv.toLinearMap)

theorem elementHom_one {M : ModuleCat.{u} ℚ} (v : M) : elementHom v (ULift.up 1)=v := by
  change (1:ℚ) • v=v
  rw [one_smul]

theorem elementHom_cycle (n : ℤ) (v : K.X n) (hv : K.d n (n-1) v=0) :
    elementHom v ≫ K.d n (n-1)=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change K.d n (n-1) (r.down • v)=0
  rw [map_smul,hv,smul_zero]

def chainClass (n : ℤ) (v : K.X n) (hv : K.d n (n-1) v=0) : K.homology n :=
  K.homologyπ n (K.liftCycles (elementHom v) (n-1)
    ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) (elementHom_cycle K n v hv) (ULift.up 1))

theorem iCycles_lift (n : ℤ) (v : K.X n) (hv : K.d n (n-1) v=0) :
    K.iCycles n (K.liftCycles (elementHom v) (n-1)
      ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) (elementHom_cycle K n v hv) (ULift.up 1))=v :=
  (ConcreteCategory.congr_hom (K.liftCycles_i (elementHom v) (n-1)
    ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) (elementHom_cycle K n v hv)) (ULift.up 1)).trans
    (elementHom_one v)

theorem chainClass_surjective (n : ℤ) (z : K.homology n) :
    ∃ (v : K.X n) (hv : K.d n (n-1) v=0), chainClass K n v hv=z := by
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance z
  have hv : K.d n (n-1) (K.iCycles n c)=0 := ConcreteCategory.congr_hom (K.iCycles_d n (n-1)) c
  refine ⟨K.iCycles n c,hv,?_⟩
  rw [← hc]
  refine congrArg (K.homologyπ n) ?_
  apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
  exact iCycles_lift K n _ hv

theorem chainClass_boundary (n : ℤ) (v : K.X n) (hv : K.d n (n-1) v=0) (h : chainClass K n v hv=0) :
    ∃ u : K.X (n+1), K.d (n+1) n u=v := by
  have hz : K.liftCycles (elementHom v) (n-1)
      ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) (elementHom_cycle K n v hv) ≫
        K.homologyπ n=0 := by
    apply Novikov.RationalStableSemiSimplicialData.rationalSource_hom_ext
    exact h
  obtain ⟨u,hu⟩ := homology_boundary K n (elementHom v) (elementHom_cycle K n v hv) hz (ULift.up 1)
  exact ⟨u,hu.trans (elementHom_one v)⟩

theorem chainClass_of_boundary (n : ℤ) (v : K.X n) (hv : K.d n (n-1) v=0) (u : K.X (n+1))
    (hu : K.d (n+1) n u=v) : chainClass K n v hv=0 := by
  have e : K.liftCycles (elementHom v) (n-1)
      ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) (elementHom_cycle K n v hv) (ULift.up 1)=
      K.toCycles (n+1) n u := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    rw [iCycles_lift K n v hv]
    exact hu.symm.trans (ConcreteCategory.congr_hom (K.toCycles_i (n+1) n) u).symm
  unfold chainClass
  rw [e]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n+1) n) u

theorem chainClass_add (n : ℤ) (v w : K.X n) (hv : K.d n (n-1) v=0) (hw : K.d n (n-1) w=0)
    (h : K.d n (n-1) (v+w)=0) :
    chainClass K n (v+w) h=chainClass K n v hv+chainClass K n w hw := by
  unfold chainClass
  rw [← map_add]
  refine congrArg (K.homologyπ n) ?_
  apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
  rw [map_add,iCycles_lift K n _ h,iCycles_lift K n v hv,iCycles_lift K n w hw]

end Classes

section Cone

variable {A B Z : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i : A ⟶ B) (q : B ⟶ Z) (h : i ≫ q=0)

include h in
theorem target_cycle (n : ℤ) (x : A.X (n-1)) (y : B.X n)
    (hy : B.d n (n-1) y=i.f (n-1) x) : Z.d n (n-1) (q.f n y)=0 := by
  have c := ConcreteCategory.congr_hom (q.comm n (n-1)) y
  change Z.d n (n-1) (q.f n y)=q.f (n-1) (B.d n (n-1) y) at c
  rw [c,hy]
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.f (n-1)) h) x

theorem coneMap_lift (n : ℤ) (x : A.X (n-1)) (hx : A.d (n-1) (n-1-1) x=0) (y : B.X n)
    (hy : B.d n (n-1) y=i.f (n-1) x) :
    ∃ z : (homotopyCofiber i).homology n,
      homologyMap (extensionChainCofiberMap i q h) n z=chainClass Z n (q.f n y) (target_cycle i q h n x y hy) ∧
      cofiberHomologyBoundary i n z= -chainClass A (n-1) x hx := by
  have hx' := elementHom_cycle A (n-1) x hx
  have hy' : elementHom y ≫ B.d n (n-1)=elementHom x ≫ i.f (n-1) := by
    apply Novikov.RationalStableSemiSimplicialData.rationalSource_hom_ext
    change B.d n (n-1) (elementHom y (ULift.up 1))=i.f (n-1) (elementHom x (ULift.up 1))
    rw [elementHom_one,elementHom_one,hy]
  have hz : (elementHom y ≫ q.f n) ≫ Z.d n (n-1)=0 := by
    apply Novikov.RationalStableSemiSimplicialData.rationalSource_hom_ext
    change Z.d n (n-1) (q.f n (elementHom y (ULift.up 1)))=0
    rw [elementHom_one]
    exact target_cycle i q h n x y hy
  obtain ⟨γ,g₁,g₂⟩ := extensionCofiber_edge_lift i q h n (elementHom x) hx' (elementHom y) hy' hz
  refine ⟨γ (ULift.up 1),?_,?_⟩
  · refine (ConcreteCategory.congr_hom g₁ (ULift.up 1)).trans ?_
    have e : elementHom y ≫ q.f n=elementHom (q.f n y) := by
      apply Novikov.RationalStableSemiSimplicialData.rationalSource_hom_ext
      change q.f n (elementHom y (ULift.up 1))=elementHom (q.f n y) (ULift.up 1)
      rw [elementHom_one,elementHom_one]
    unfold chainClass
    simp only [e]
    rfl
  · exact ConcreteCategory.congr_hom g₂ (ULift.up 1)

variable (hB : ∀ n : ℤ, Subsingleton (B.homology n))

include hB in
theorem coneBoundary_bijective_of_acyclic (n : ℤ) : Function.Bijective (cofiberHomologyBoundary i n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,hz⟩ := (cofiberHomology_exact_at_cofiber_boundary i n x).mp hx
    have := hB n
    rw [← hz,Subsingleton.elim z 0,map_zero]
  · intro y
    have := hB (n-1)
    exact (cofiberHomology_exact_at_shifted_source i n y).mp (Subsingleton.elim _ _)

include hB in
theorem acyclic_lift (n : ℤ) (x : A.X (n-1)) (hx : A.d (n-1) (n-1-1) x=0) :
    ∃ y : B.X n, B.d n (n-1) y=i.f (n-1) x := by
  have c : B.d (n-1) (n-1-1) (i.f (n-1) x)=0 := by
    have e := ConcreteCategory.congr_hom (i.comm (n-1) (n-1-1)) x
    change B.d (n-1) (n-1-1) (i.f (n-1) x)=i.f (n-1-1) (A.d (n-1) (n-1-1) x) at e
    rw [e,hx,map_zero]
  have := hB (n-1)
  obtain ⟨u,hu⟩ := chainClass_boundary B (n-1) _ c (Subsingleton.elim _ _)
  have transport (a : ℤ) (ha : a=n) (w : B.X a) (hw : B.d a (n-1) w=i.f (n-1) x) :
      ∃ y : B.X n, B.d n (n-1) y=i.f (n-1) x := by
    subst a
    exact ⟨w,hw⟩
  exact transport (n-1+1) (by omega) u hu

variable (n m : ℤ)
    (φA : ∀ j j' : ℤ, j'=j+m → (A.X j ⟶ A.X j'))
    (φB : ∀ j j' : ℤ, j'=j+m → (B.X j ⟶ B.X j'))
    (φZ : ∀ j j' : ℤ, j'=j+m → (Z.X j ⟶ Z.X j'))
    (ψA : ∀ j j' : ℤ, j'=j+m → (A.X j' ⟶ A.X j))
    (ψZ : ∀ j j' : ℤ, j'=j+m → (Z.X j' ⟶ Z.X j))
    (dA : ∀ (j l j' l' : ℤ) (e : j'=j+m) (e' : l'=l+m), A.d j l ≫ φA l l' e'=φA j j' e ≫ A.d j' l')
    (dB : ∀ (j l j' l' : ℤ) (e : j'=j+m) (e' : l'=l+m), B.d j l ≫ φB l l' e'=φB j j' e ≫ B.d j' l')
    (dZ : ∀ (j l j' l' : ℤ) (e : j'=j+m) (e' : l'=l+m), Z.d j l ≫ φZ l l' e'=φZ j j' e ≫ Z.d j' l')
    (dψA : ∀ (j l j' l' : ℤ) (e : j'=j+m) (e' : l'=l+m), A.d j' l' ≫ ψA l l' e'=ψA j j' e ≫ A.d j l)
    (dψZ : ∀ (j l j' l' : ℤ) (e : j'=j+m) (e' : l'=l+m), Z.d j' l' ≫ ψZ l l' e'=ψZ j j' e ≫ Z.d j l)
    (iφ : ∀ (j j' : ℤ) (e : j'=j+m), φA j j' e ≫ i.f j'=i.f j ≫ φB j j' e)
    (qφ : ∀ (j j' : ℤ) (e : j'=j+m), φB j j' e ≫ q.f j'=q.f j ≫ φZ j j' e)
    (cancelA : ∀ (j j' : ℤ) (e : j'=j+m), ψA j j' e ≫ φA j j' e=𝟙 _)
    (cancelZ : ∀ (j j' : ℤ) (e : j'=j+m), ψZ j j' e ≫ φZ j j' e=𝟙 _)
    (retractZ : ∀ (j j' : ℤ) (e : j'=j+m), φZ j j' e ≫ ψZ j j' e=𝟙 _)

include hB dA dB dZ dψA dψZ iφ qφ cancelA cancelZ retractZ in
theorem coneMap_bijective_shift
    (base : Function.Bijective (homologyMap (extensionChainCofiberMap i q h) n)) :
    Function.Bijective (homologyMap (extensionChainCofiberMap i q h) (n+m)) := by
  have e₀ : n+m=n+m := rfl
  have e₁ : n+m-1=(n-1)+m := by omega
  have e₂ : n+m-1-1=(n-1-1)+m := by omega
  have e₃ : n+m+1=(n+1)+m := by omega
  have comm {X Y : ChainComplex (ModuleCat.{u} ℚ) ℤ} {j l j' l' : ℤ} {f : X.X l ⟶ Y.X l'}
      {g : X.X j ⟶ Y.X j'} (s : X.d j l ≫ f=g ≫ Y.d j' l') (v : X.X j) :
      f (X.d j l v)=Y.d j' l' (g v) := ConcreteCategory.congr_hom s v
  have back {X : ChainComplex (ModuleCat.{u} ℚ) ℤ} {a b : ℤ} {f : X.X a ⟶ X.X b} {g : X.X b ⟶ X.X a}
      (s : f ≫ g=𝟙 _) (v : X.X a) : g (f v)=v := ConcreteCategory.congr_hom s v
  have shiftB (x : A.X (n-1)) (y : B.X n) (hy : B.d n (n-1) y=i.f (n-1) x) :
      B.d (n+m) (n+m-1) (φB n (n+m) e₀ y)=i.f (n+m-1) (φA (n-1) (n+m-1) e₁ x) := by
    rw [← comm (dB n (n-1) (n+m) (n+m-1) e₀ e₁) y,hy]
    exact (ConcreteCategory.congr_hom (iφ (n-1) (n+m-1) e₁) x).symm
  have qs (y : B.X n) : q.f (n+m) (φB n (n+m) e₀ y)=φZ n (n+m) e₀ (q.f n y) :=
    ConcreteCategory.congr_hom (qφ n (n+m) e₀) y
  have zcycle (v : Z.X n) (hv : Z.d n (n-1) v=0) : Z.d (n+m) (n+m-1) (φZ n (n+m) e₀ v)=0 := by
    rw [← comm (dZ n (n-1) (n+m) (n+m-1) e₀ e₁) v,hv,map_zero]
  have acycle (x : A.X (n-1)) (hx : A.d (n-1) (n-1-1) x=0) :
      A.d (n+m-1) (n+m-1-1) (φA (n-1) (n+m-1) e₁ x)=0 := by
    rw [← comm (dA (n-1) (n-1-1) (n+m-1) (n+m-1-1) e₁ e₂) x,hx,map_zero]
  have δ₀ := coneBoundary_bijective_of_acyclic i hB n
  have δ₁ := coneBoundary_bijective_of_acyclic i hB (n+m)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,hx,hxz⟩ := chainClass_surjective A (n+m-1) (cofiberHomologyBoundary i (n+m) z)
    let x₀ := ψA (n-1) (n+m-1) e₁ x
    have hx₀ : A.d (n-1) (n-1-1) x₀=0 := by
      rw [← comm (dψA (n-1) (n-1-1) (n+m-1) (n+m-1-1) e₁ e₂) x,hx,map_zero]
    have hxx : φA (n-1) (n+m-1) e₁ x₀=x := back (cancelA (n-1) (n+m-1) e₁) x
    obtain ⟨y₀,hy₀⟩ := acyclic_lift i hB n x₀ hx₀
    have hy : B.d (n+m) (n+m-1) (φB n (n+m) e₀ y₀)=i.f (n+m-1) x :=
      (shiftB x₀ y₀ hy₀).trans (congrArg _ hxx)
    obtain ⟨z',h₁,h₂⟩ := coneMap_lift i q h (n+m) x hx _ hy
    have hz' : z'= -z := δ₁.1 (by rw [h₂,map_neg,hxz])
    rw [hz',map_neg,hz,neg_zero] at h₁
    obtain ⟨u,hu⟩ := chainClass_boundary Z (n+m) _ _ h₁.symm
    have hu₀ : Z.d (n+1) n (ψZ (n+1) (n+m+1) e₃ u)=q.f n y₀ := by
      rw [← comm (dψZ (n+1) n (n+m+1) (n+m) e₃ e₀) u,hu,qs]
      exact back (retractZ n (n+m) e₀) _
    obtain ⟨z₀,k₁,k₂⟩ := coneMap_lift i q h n x₀ hx₀ y₀ hy₀
    rw [chainClass_of_boundary Z n _ _ _ hu₀] at k₁
    have hz₀ : z₀=0 := (injective_iff_map_eq_zero _).mp base.1 _ k₁
    rw [hz₀,map_zero] at k₂
    obtain ⟨w,hw⟩ := chainClass_boundary A (n-1) x₀ hx₀ (neg_eq_zero.mp k₂.symm)
    have shiftw (a : ℤ) (ha : a=n-1+1) (w : A.X a) (hw : A.d a (n-1) w=x₀) :
        ∃ t : A.X (n+m-1+1), A.d (n+m-1+1) (n+m-1) t=x := by
      have e : n+m-1+1=a+m := by omega
      refine ⟨φA a (n+m-1+1) e w,?_⟩
      rw [← comm (dA a (n-1) (n+m-1+1) (n+m-1) e e₁) w,hw,hxx]
    obtain ⟨t,ht⟩ := shiftw _ rfl w hw
    rw [chainClass_of_boundary A (n+m-1) x hx t ht] at hxz
    exact (injective_iff_map_eq_zero _).mp δ₁.1 _ hxz.symm
  · intro w
    obtain ⟨v,hv,hvw⟩ := chainClass_surjective Z (n+m) w
    let v₀ := ψZ n (n+m) e₀ v
    have hv₀ : Z.d n (n-1) v₀=0 := by
      rw [← comm (dψZ n (n-1) (n+m) (n+m-1) e₀ e₁) v,hv,map_zero]
    have hvv : φZ n (n+m) e₀ v₀=v := back (cancelZ n (n+m) e₀) v
    obtain ⟨z₀,hz₀⟩ := base.2 (chainClass Z n v₀ hv₀)
    obtain ⟨x₀,hx₀,hxz⟩ := chainClass_surjective A (n-1) (cofiberHomologyBoundary i n z₀)
    obtain ⟨y₀,hy₀⟩ := acyclic_lift i hB n x₀ hx₀
    obtain ⟨z',h₁,h₂⟩ := coneMap_lift i q h n x₀ hx₀ y₀ hy₀
    have hz' : z'= -z₀ := δ₀.1 (by rw [h₂,map_neg,hxz])
    rw [hz',map_neg,hz₀] at h₁
    have qc := target_cycle i q h n x₀ y₀ hy₀
    have sc : Z.d n (n-1) (v₀+q.f n y₀)=0 := by rw [map_add,hv₀,qc,add_zero]
    have zero : chainClass Z n (v₀+q.f n y₀) sc=0 := by
      rw [chainClass_add Z n v₀ (q.f n y₀) hv₀ qc,← h₁,add_neg_cancel]
    obtain ⟨u,hu⟩ := chainClass_boundary Z n _ sc zero
    obtain ⟨z,k₁,_⟩ := coneMap_lift i q h (n+m) _ (acycle x₀ hx₀) _ (shiftB x₀ y₀ hy₀)
    refine ⟨-z,?_⟩
    have qc' := target_cycle i q h (n+m) _ _ (shiftB x₀ y₀ hy₀)
    have sum : Z.d (n+m) (n+m-1) (v+q.f (n+m) (φB n (n+m) e₀ y₀))=0 := by
      rw [map_add,hv,qc',add_zero]
    have zero' : chainClass Z (n+m) (v+q.f (n+m) (φB n (n+m) e₀ y₀)) sum=0 := by
      refine chainClass_of_boundary Z (n+m) _ _ (φZ (n+1) (n+m+1) e₃ u) ?_
      rw [← comm (dZ (n+1) n (n+m+1) (n+m) e₃ e₀) u,hu,map_add,hvv,qs]
    rw [chainClass_add Z (n+m) v _ hv qc'] at zero'
    rw [map_neg,k₁,← hvw]
    exact (eq_neg_of_add_eq_zero_left zero').symm

end Cone

section Banach

variable (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
  [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]

theorem coneCofiber_bijective_shift (a : ℤ) (ha : Odd a) (n : ℤ)
    (base : Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) n)) :
    Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) (n+2*a)) := by
  have hb : Odd (-a) := ha.neg
  let K := nonUnitalKernel (coneEnd D)
  exact coneMap_bijective_shift (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D)))
    (stableReducedRingMap (coneEnd D)) (stableReducedKernel_comp_zero (coneEnd D))
    (coneChains_subsingleton D) n (2*a)
    (fun j j' e => reducedShift K a ha j j' e)
    (fun j j' e => reducedShift (PathCone D) a ha j j' e)
    (fun j j' e => reducedShift D a ha j j' e)
    (fun j j' e => reducedShift K (-a) hb j' j (by omega))
    (fun j j' e => reducedShift D (-a) hb j' j (by omega))
    (fun j l j' l' e e' => reducedShift_d K a ha j l j' l' e e')
    (fun j l j' l' e e' => reducedShift_d (PathCone D) a ha j l j' l' e e')
    (fun j l j' l' e e' => reducedShift_d D a ha j l j' l' e e')
    (fun j l j' l' e e' => reducedShift_d K (-a) hb j' l' j l (by omega) (by omega))
    (fun j l j' l' e e' => reducedShift_d D (-a) hb j' l' j l (by omega) (by omega))
    (fun j j' e => reducedShift_natural K (nonUnitalKernelInclusion (coneEnd D)) a ha j j' e)
    (fun j j' e => reducedShift_natural (PathCone D) (coneEnd D) a ha j j' e)
    (fun j j' e => reducedShift_cancel K (-a) a (by omega) hb ha j' j (by omega) e)
    (fun j j' e => reducedShift_cancel D (-a) a (by omega) hb ha j' j (by omega) e)
    (fun j j' e => reducedShift_cancel D a (-a) (by omega) ha hb j j' e (by omega))
    base

theorem coneCofiber_bijective_odd
    (base : Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) 1)) (m : ℤ) :
    Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) (2*m+1)) := by
  have degree (n n' : ℤ) (e : n=n')
      (s : Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) n)) :
      Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) n') := by
    subst e
    exact s
  induction m using Int.induction_on with
  | zero => exact degree 1 (2*0+1) (by omega) base
  | succ i ih =>
    exact degree _ (2*((i:ℤ)+1)+1) (by omega) (coneCofiber_bijective_shift D 1 odd_one _ ih)
  | pred i ih =>
    exact degree _ (2*(-(i:ℤ)-1)+1) (by omega) (coneCofiber_bijective_shift D (-1) odd_neg_one _ ih)

end Banach

end Novikov.Banach
