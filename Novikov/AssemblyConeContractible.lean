module

public import Novikov.AssemblyConeNatural

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open Novikov.LTheory
open scoped ComplexOrder CStarAlgebra unitInterval

namespace Novikov.Banach

variable {K E D : Type}
  [NonUnitalRing K] [StarRing K] [Module ℂ K] [StarModule ℂ K]
  [IsScalarTower ℂ K K] [SMulCommClass ℂ K K]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E] [StarRing E] [StarModule ℂ E] [ContinuousStar E] [CompleteSpace E]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
  [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]

variable {A : Type}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]

theorem reducedLConnecting_bijective_of_acyclic_middle (q : E →⋆ₙₐ[ℂ] D) (hqc : Continuous q)
    (hqs : Function.Surjective q) (hE : ∀ n, Subsingleton (ReducedProjectiveRationalL E n)) (m : ℤ) :
    Function.Bijective (reducedLConnecting q hqc hqs m) := by
  have h := reducedLConnecting_exact q hqc hqs m
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z, hz⟩ := (h.1 x).mp hx
    have := hE m
    rw [← hz, Subsingleton.elim z 0, map_zero]
  · intro y
    have := hE (m-1)
    exact (h.2 y).mp (Subsingleton.elim _ _)

theorem kernelMap_bijective_of_acyclic_middle (q : E →⋆ₙₐ[ℂ] D) (g : A →⋆ₙₐ[ℂ] D)
    (hqc : Continuous q) (hqs : Function.Surjective q) (hgc : Continuous g)
    (hgs : Function.Surjective g) (v : E →⋆ₙₐ[ℂ] A) (hv : Continuous v)
    (hsq : g.comp v=(NonUnitalStarAlgHom.id ℂ D).comp q)
    (hE : ∀ n, Subsingleton (ReducedProjectiveRationalL E n))
    (hA : ∀ n, Subsingleton (ReducedProjectiveRationalL A n)) (m : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap
      (extensionKernelMap q g v (NonUnitalStarAlgHom.id ℂ D) hsq) (m-1)) := by
  have hδ := reducedLConnecting_bijective_of_acyclic_middle q hqc hqs hE m
  have hγ := reducedLConnecting_bijective_of_acyclic_middle g hgc hgs hA m
  have hnat (x : ReducedProjectiveRationalL D m) :
      reducedProjectiveRationalLMap (extensionKernelMap q g v (NonUnitalStarAlgHom.id ℂ D) hsq) (m-1)
          (reducedLConnecting q hqc hqs m x)=
        reducedLConnecting g hgc hgs m x := by
    have h := reducedLConnecting_natural q g v (NonUnitalStarAlgHom.id ℂ D) hsq hv
      continuous_id hqc hgc hqs hgs m x
    have hid : reducedProjectiveRationalLMap (NonUnitalStarAlgHom.id ℂ D) m x=x :=
      DFunLike.congr_fun (reducedProjectiveRationalLMap_id (X:=D) m) x
    exact h.trans (congrArg (reducedLConnecting g hgc hgs m) hid)
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := hδ.surjective a
    obtain ⟨y, rfl⟩ := hδ.surjective b
    rw [hγ.injective ((hnat x).symm.trans (h.trans (hnat y)))]
  · intro y
    obtain ⟨x, hx⟩ := hγ.surjective y
    exact ⟨reducedLConnecting q hqc hqs m x, (hnat x).trans hx⟩

theorem cofiberSquareMap_bijective.{u} {X Y X' Y' : ChainComplex (ModuleCat.{u} ℚ) ℤ}
    (i : X ⟶ Y) (i' : X' ⟶ Y') (s : X ⟶ X') (v : Y ⟶ Y') (h : s ≫ i'=i ≫ v)
    (hs : ∀ m, Function.Bijective (homologyMap s m))
    (hv : ∀ m, Function.Bijective (homologyMap v m)) (n : ℤ) :
    Function.Bijective (homologyMap (extensionChainCofiberSquareMap i i' s v h) n) := by
  let q := extensionChainCofiberSquareMap i i' s v h
  have hnat (x : (homotopyCofiber i).homology n) :
      cofiberHomologyBoundary i' n (homologyMap q n x)=
        homologyMap s (n-1) (cofiberHomologyBoundary i n x) :=
    cofiberHomologyBoundary_natural _ _ _ _ h n x
  have hinr (y : Y.homology n) : homologyMap q n (homologyMap (homotopyCofiber.inr i) n y)=
      homologyMap (homotopyCofiber.inr i') n (homologyMap v n y) := by
    have e := congrArg (fun m => homologyMap m n) (extensionChainCofiberSquareMap_inr i i' s v h)
    simp only [homologyMap_comp] at e
    exact ConcreteCategory.congr_hom e y
  have hsq (m : ℤ) (x : X.homology m) :
      homologyMap i' m (homologyMap s m x)=homologyMap v m (homologyMap i m x) := by
    have e := congrArg (fun k => homologyMap k m) h
    simp only [homologyMap_comp] at e
    exact ConcreteCategory.congr_hom e x
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h₁ : cofiberHomologyBoundary i n x=0 := by
      apply (hs (n-1)).injective
      rw [← hnat,map_zero]
      exact (congrArg (cofiberHomologyBoundary i' n) hx).trans (map_zero _)
    obtain ⟨y,rfl⟩ := (cofiberHomology_exact_at_cofiber_boundary i n x).mp h₁
    have h₂ : homologyMap (homotopyCofiber.inr i') n (homologyMap v n y)=0 := (hinr y).symm.trans hx
    obtain ⟨z,hz⟩ := (cofiberHomology_exact_at_middle i' n _).mp h₂
    obtain ⟨w,rfl⟩ := (hs n).surjective z
    have h₃ : homologyMap i n w=y := (hv n).injective ((hsq n w).symm.trans hz)
    exact (cofiberHomology_exact_at_middle i n y).mpr ⟨w,h₃⟩
  · intro z
    obtain ⟨a,ha⟩ := (hs (n-1)).surjective (cofiberHomologyBoundary i' n z)
    have h₁ : homologyMap i (n-1) a=0 := by
      apply (hv (n-1)).injective
      rw [← hsq,ha,map_zero]
      exact (cofiberHomology_exact_at_shifted_source i' n _).mpr ⟨z,rfl⟩
    obtain ⟨x,hx⟩ := (cofiberHomology_exact_at_shifted_source i n a).mp h₁
    have h₂ : cofiberHomologyBoundary i' n (z-homologyMap q n x)=0 := by
      rw [map_sub,hnat,hx,ha,sub_self]
    obtain ⟨y',hy⟩ := (cofiberHomology_exact_at_cofiber_boundary i' n _).mp h₂
    obtain ⟨y,rfl⟩ := (hv n).surjective y'
    refine ⟨x+homologyMap (homotopyCofiber.inr i) n y,?_⟩
    rw [map_add,hinr]
    change homologyMap q n x+homologyMap (homotopyCofiber.inr i') n (homologyMap v n y)=z
    change homologyMap (homotopyCofiber.inr i') n (homologyMap v n y)=z-homologyMap q n x at hy
    rw [hy,add_sub_cancel]

theorem stableReducedRingMap_homology_bijective {K L : Type}
    [NonUnitalRing K] [StarRing K] [Module ℂ K] [StarModule ℂ K]
    [IsScalarTower ℂ K K] [SMulCommClass ℂ K K]
    [NonUnitalRing L] [StarRing L] [Module ℂ L] [StarModule ℂ L]
    [IsScalarTower ℂ L L] [SMulCommClass ℂ L L] (W : K →⋆ₙₐ[ℂ] L) (m : ℤ)
    (hL : Function.Bijective (reducedProjectiveRationalLMap W m)) :
    Function.Bijective (homologyMap (stableReducedRingMap W) m) := by
  have he : ⇑(homologyMap (stableReducedRingMap W) m)=
      coneHurewicz L m ∘ reducedProjectiveRationalLMap W m ∘ (coneHurewicz K m).symm := by
    funext x
    obtain ⟨y, rfl⟩ := (coneHurewicz K m).surjective x
    rw [Function.comp_apply, Function.comp_apply, AddEquiv.symm_apply_apply]
    exact coneHurewicz_natural W m y
  rw [he]
  exact (coneHurewicz L m).bijective.comp (hL.comp (coneHurewicz K m).symm.bijective)

variable {K : Type}
  [NonUnitalRing K] [StarRing K] [Module ℂ K] [StarModule ℂ K]
  [IsScalarTower ℂ K K] [SMulCommClass ℂ K K]

theorem contractibleExtension_cofiberMap_bijective
    (i : K →⋆ₙₐ[ℂ] E) (q : E →⋆ₙₐ[ℂ] D) (hqc : Continuous q) (hqs : Function.Surjective q)
    (hi : Function.Injective i) (hiq : q.comp i=0) (hker : ∀ e, q e=0 → ∃ x, i x=e)
    (v : E →⋆ₙₐ[ℂ] PathCone D) (hv : Continuous v) (hvq : (coneEnd D).comp v=q)
    (hE : ∀ n, Subsingleton (ReducedProjectiveRationalL E n)) (n : ℤ)
    (hθ : Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) n)) :
    Function.Bijective (homologyMap (extensionChainCofiberMap (stableReducedRingMap i)
      (stableReducedRingMap q) (stableReducedRingMap_comp_zero i q hiq)) n) := by
  let : CompleteSpace (nonUnitalKernel q) := nonUnitalKernel_complete q hqc
  have hiq' (x : K) : q (i x)=0 := DFunLike.congr_fun hiq x
  let u₀ : K →⋆ₙₐ[ℂ] nonUnitalKernel q :=
    { toFun x := ⟨i x, hiq' x⟩
      map_smul' c x := Subtype.ext (map_smul i c x)
      map_zero' := Subtype.ext (map_zero i)
      map_add' x y := Subtype.ext (map_add i x y)
      map_mul' x y := Subtype.ext (map_mul i x y)
      map_star' x := Subtype.ext (map_star i x) }
  have hu₀ : Function.Bijective u₀ := by
    constructor
    · intro x y h
      exact hi (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ := hker y.val y.property
      exact ⟨x, Subtype.ext hx⟩
  let u := StarAlgEquiv.ofBijective u₀ hu₀
  have hsq : (coneEnd D).comp v=(NonUnitalStarAlgHom.id ℂ D).comp q := by
    rw [hvq]
    apply NonUnitalStarAlgHom.ext
    intro a
    rfl
  let w := extensionKernelMap q (coneEnd D) v (NonUnitalStarAlgHom.id ℂ D) hsq
  have hsquare : (nonUnitalKernelInclusion (coneEnd D)).comp (w.comp u₀)=v.comp i := by
    apply NonUnitalStarAlgHom.ext
    intro a
    rfl
  have hw (m : ℤ) : Function.Bijective (homologyMap (stableReducedRingMap w) m) := by
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, m=k-1 := ⟨m+1, by omega⟩
    exact stableReducedRingMap_homology_bijective w (k-1)
      (kernelMap_bijective_of_acyclic_middle q (coneEnd D) hqc hqs (coneEnd_continuous D)
        (coneEnd_surjective D) v hv hsq hE
        (fun j => pathConeProjectiveL_subsingleton (A := D) j) k)
  have hu (m : ℤ) : Function.Bijective (homologyMap (stableReducedRingMap u₀) m) :=
    stableReducedRingMap_homology_bijective u₀ m (InducedTransportProjective.mapEquiv u m).bijective
  have hW (m : ℤ) : Function.Bijective (homologyMap (stableReducedRingMap (w.comp u₀)) m) := by
    rw [← stableReducedRingMap_comp, homologyMap_comp]
    exact (hw m).comp (hu m)
  have hc₁ : stableReducedRingMap (w.comp u₀) ≫
        stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D))=
      stableReducedRingMap i ≫ stableReducedRingMap v := by
    rw [stableReducedRingMap_comp, stableReducedRingMap_comp, hsquare]
  have hc₂ : stableReducedRingMap q ≫ stableReducedRingMap (NonUnitalStarAlgHom.id ℂ D)=
      stableReducedRingMap v ≫ stableReducedRingMap (coneEnd D) := by
    rw [stableReducedRingMap_comp, stableReducedRingMap_comp, hsq]
  have hv (m : ℤ) : Function.Bijective (homologyMap (stableReducedRingMap v) m) := by
    have := hE m
    have := coneChains_subsingleton D m
    have : Subsingleton ((stableReducedRingChains E).homology m) :=
      (coneHurewicz E m).symm.toEquiv.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun y => ⟨0,Subsingleton.elim _ _⟩⟩
  have hs := cofiberSquareMap_bijective (stableReducedRingMap i)
    (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D))) (stableReducedRingMap (w.comp u₀))
    (stableReducedRingMap v) hc₁ hW hv n
  have hm := extensionChainCofiberMap_natural (stableReducedRingMap i) (stableReducedRingMap q)
    (stableReducedRingMap_comp_zero i q hiq)
    (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D))) (stableReducedRingMap (coneEnd D))
    (stableReducedKernel_comp_zero (coneEnd D)) (stableReducedRingMap (w.comp u₀))
    (stableReducedRingMap v) (stableReducedRingMap (NonUnitalStarAlgHom.id ℂ D)) hc₁ hc₂
  rw [stableReducedRingMap_id, Category.comp_id] at hm
  have h := congrArg (fun g => homologyMap g n) hm
  simp only [homologyMap_comp] at h
  rw [h]
  exact hθ.comp hs

end Novikov.Banach
