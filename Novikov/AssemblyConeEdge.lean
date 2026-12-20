module

public import Novikov.BanachStableFibre
public import Novikov.ProjectiveStableHurewicz

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex Opposite
open scoped Simplicial

namespace Novikov.Banach

universe u

theorem extensionCofiber_edge_lift {X Y Z : ChainComplex (ModuleCat.{u} ℚ) ℤ}
    (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0) (n : ℤ) {A : ModuleCat.{u} ℚ}
    (x : A ⟶ X.X (n-1)) (hx : x ≫ X.d (n-1) (n-1-1)=0)
    (y : A ⟶ Y.X n) (hy : y ≫ Y.d n (n-1)=x ≫ i.f (n-1))
    (hz : (y ≫ q.f n) ≫ Z.d n (n-1)=0) :
    ∃ γ : A ⟶ (homotopyCofiber i).homology n,
      γ ≫ homologyMap (extensionChainCofiberMap i q h) n =
        Z.liftCycles (y ≫ q.f n) (n-1) ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) hz ≫
          Z.homologyπ n ∧
      γ ≫ homologyMap (cofiberShiftedProjection i) n ≫ (cofiberShiftedHomologyIso X n).hom =
        -(X.liftCycles x (n-1-1) ((ComplexShape.down ℤ).next_eq' (previousChainDegree (n-1))) hx ≫
          X.homologyπ (n-1)) := by
  let c : A ⟶ (homotopyCofiber i).X n :=
    y ≫ homotopyCofiber.inrX i n - x ≫ homotopyCofiber.inlX i (n-1) n (previousChainDegree n)
  have hc : c ≫ (homotopyCofiber i).d n (n-1)=0 := by
    change (y ≫ homotopyCofiber.inrX i n - x ≫ homotopyCofiber.inlX i (n-1) n (previousChainDegree n)) ≫
      homotopyCofiber.d i n (n-1)=0
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,homotopyCofiber.inrX_d,
      homotopyCofiber.inlX_d i n (n-1) (n-1-1) (previousChainDegree n) (previousChainDegree (n-1)),
      Preadditive.comp_add,Preadditive.comp_neg,← Category.assoc x (X.d (n-1) (n-1-1)),hx,zero_comp,
      neg_zero,zero_add,← Category.assoc,← Category.assoc,hy,sub_self]
  refine ⟨(homotopyCofiber i).liftCycles c (n-1)
    ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) hc ≫ (homotopyCofiber i).homologyπ n,?_,?_⟩
  · rw [Category.assoc,homologyπ_naturality,← Category.assoc,liftCycles_comp_cyclesMap]
    congr 1
    apply (cancel_mono (Z.iCycles n)).mp
    rw [liftCycles_i,liftCycles_i]
    change (y ≫ homotopyCofiber.inrX i n - x ≫ homotopyCofiber.inlX i (n-1) n (previousChainDegree n)) ≫
      (extensionChainCofiberMap i q h).f n=y ≫ q.f n
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,
      extensionChainCofiberMap_inlX i q h n (n-1) (previousChainDegree n),comp_zero,sub_zero]
    change y ≫ homotopyCofiber.inrX i n ≫ (homotopyCofiber.desc i q (Homotopy.ofEq h)).f n=y ≫ q.f n
    rw [homotopyCofiber.inrX_desc_f]
  · rw [Category.assoc,homologyπ_naturality_assoc,liftCycles_comp_cyclesMap_assoc,
      cofiberShiftedHomologyIso_π,← Category.assoc,← Preadditive.neg_comp]
    congr 1
    apply (cancel_mono (X.iCycles (n-1))).mp
    rw [Category.assoc,cofiberShiftedCyclesIso_i,liftCycles_i,Preadditive.neg_comp,liftCycles_i]
    change (y ≫ homotopyCofiber.inrX i n - x ≫ homotopyCofiber.inlX i (n-1) n (previousChainDegree n)) ≫
      homotopyCofiber.fstX i n (n-1) (previousChainDegree n)= -x
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,homotopyCofiber.inrX_fstX,comp_zero,zero_sub,
      homotopyCofiber.inlX_fstX,Category.comp_id]

theorem reducedExtensionCofiber_edge_lift {U V W S : ChainComplex (ModuleCat.{u} ℚ) ℤ}
    (a : U ⟶ S) (b : V ⟶ S) (c : W ⟶ S) (i : U ⟶ V) (q : V ⟶ W) (s : S ⟶ U)
    (hi : i ≫ b=a) (hq : q ≫ c=b) (hs : s ≫ a=𝟙 S)
    (h : reducedStableChainMap a b i hi ≫ reducedStableChainMap b c q hq=0)
    (n : ℤ) {A : ModuleCat.{u} ℚ}
    (x : A ⟶ U.X (n-1)) (hx : x ≫ U.d (n-1) (n-1-1)=0)
    (y : A ⟶ V.X n)
    (hy : y ≫ V.d n (n-1)=x ≫ i.f (n-1)-x ≫ a.f (n-1) ≫ s.f (n-1) ≫ i.f (n-1)) :
    ∃ γ : A ⟶ (homotopyCofiber (reducedStableChainMap a b i hi)).homology n,
      ∃ hz : (y ≫ q.f n ≫ (stableAugmentationRetraction c (s ≫ i ≫ q)
            (by rw [Category.assoc,Category.assoc,hq,hi,hs])).f n) ≫ (kernel c).d n (n-1)=0,
        γ ≫ homologyMap (extensionChainCofiberMap (reducedStableChainMap a b i hi)
            (reducedStableChainMap b c q hq) h) n =
          (kernel c).liftCycles (y ≫ q.f n ≫ (stableAugmentationRetraction c (s ≫ i ≫ q)
              (by rw [Category.assoc,Category.assoc,hq,hi,hs])).f n) (n-1)
            ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) hz ≫ (kernel c).homologyπ n ∧
        γ ≫ homologyMap (cofiberShiftedProjection (reducedStableChainMap a b i hi)) n ≫
            (cofiberShiftedHomologyIso (kernel a) n).hom =
          -(U.liftCycles x (n-1-1) ((ComplexShape.down ℤ).next_eq' (previousChainDegree (n-1))) hx ≫
            U.homologyπ (n-1) ≫ homologyMap (stableAugmentationRetraction a s hs) (n-1)) := by
  have hsb : (s ≫ i) ≫ b=𝟙 S := by rw [Category.assoc,hi,hs]
  have hsc : (s ≫ i ≫ q) ≫ c=𝟙 S := by rw [Category.assoc,Category.assoc,hq,hi,hs]
  let rA := stableAugmentationRetraction a s hs
  let rB := stableAugmentationRetraction b (s ≫ i) hsb
  let rC := stableAugmentationRetraction c (s ≫ i ≫ q) hsc
  have hrA : rA ≫ kernel.ι a=𝟙 U-a ≫ s := kernel.lift_ι _ _ _
  have hrB : rB ≫ kernel.ι b=𝟙 V-b ≫ s ≫ i := kernel.lift_ι _ _ _
  have hrC : rC ≫ kernel.ι c=𝟙 W-c ≫ s ≫ i ≫ q := kernel.lift_ι _ _ _
  have h₁ : rA ≫ reducedStableChainMap a b i hi=i ≫ rB := by
    apply (cancel_mono (kernel.ι b)).mp
    rw [Category.assoc,reducedStableChainMap_ι,← Category.assoc,hrA,Category.assoc,hrB]
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,
      Category.assoc,reassoc_of% hi]
  have h₂ : rB ≫ reducedStableChainMap b c q hq=q ≫ rC := by
    apply (cancel_mono (kernel.ι c)).mp
    rw [Category.assoc,reducedStableChainMap_ι,← Category.assoc,hrB,Category.assoc,hrC]
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,
      Category.assoc,reassoc_of% hq]
  have h₃ : s ≫ rA=0 := by
    apply (cancel_mono (kernel.ι a)).mp
    rw [Category.assoc,hrA,zero_comp,Preadditive.comp_sub,Category.comp_id,← Category.assoc,hs,
      Category.id_comp,sub_self]
  have h₁n : i.f (n-1) ≫ rB.f (n-1)=rA.f (n-1) ≫ (reducedStableChainMap a b i hi).f (n-1) :=
    (congrArg (fun t => t.f (n-1)) h₁).symm
  have h₃n : s.f (n-1) ≫ rA.f (n-1)=0 := congrArg (fun t => t.f (n-1)) h₃
  have h₂n : rB.f n ≫ (reducedStableChainMap b c q hq).f n=q.f n ≫ rC.f n :=
    congrArg (fun t => t.f n) h₂
  have hx' : (x ≫ rA.f (n-1)) ≫ (kernel a).d (n-1) (n-1-1)=0 := by
    rw [Category.assoc,rA.comm,← Category.assoc,hx,zero_comp]
  have hy' : (y ≫ rB.f n) ≫ (kernel b).d n (n-1)=
      (x ≫ rA.f (n-1)) ≫ (reducedStableChainMap a b i hi).f (n-1) := by
    rw [Category.assoc,rB.comm,← Category.assoc,hy,Preadditive.sub_comp]
    simp only [Category.assoc,h₁n,reassoc_of% h₃n,zero_comp,comp_zero,sub_zero]
  have hz' : ((y ≫ rB.f n) ≫ (reducedStableChainMap b c q hq).f n) ≫ (kernel c).d n (n-1)=0 := by
    rw [Category.assoc,(reducedStableChainMap b c q hq).comm,← Category.assoc,hy',Category.assoc,
      ← HomologicalComplex.comp_f,h,HomologicalComplex.zero_f,comp_zero]
  have he : (y ≫ rB.f n) ≫ (reducedStableChainMap b c q hq).f n=y ≫ q.f n ≫ rC.f n := by
    rw [Category.assoc,h₂n]
  obtain ⟨γ,g₁,g₂⟩ := extensionCofiber_edge_lift (reducedStableChainMap a b i hi)
    (reducedStableChainMap b c q hq) h n (x ≫ rA.f (n-1)) hx' (y ≫ rB.f n) hy' hz'
  have hz : (y ≫ q.f n ≫ rC.f n) ≫ (kernel c).d n (n-1)=0 := by rw [← he]; exact hz'
  refine ⟨γ,hz,?_,?_⟩
  · refine g₁.trans ?_
    congr 1
    apply (cancel_mono ((kernel c).iCycles n)).mp
    rw [liftCycles_i,liftCycles_i]
    exact he
  · refine g₂.trans ?_
    congr 1
    rw [homologyπ_naturality,← Category.assoc,liftCycles_comp_cyclesMap]

end Novikov.Banach

namespace Novikov

universe u

namespace RationalStableSemiSimplicialData

variable (P : RationalStableSemiSimplicialData.{u})

def stableGeneratorHom (k : ℤ) (m : ℕ) (j : ℤ) (h : (m:ℤ)-k=j)
    (x : (P.level k).obj (op ⦋m⦌ₛ)) : ModuleCat.of ℚ (ULift.{u} ℚ) ⟶ P.stableChains.X j :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℚ (P.stableChains.X j) (P.stableGenerator k m j h x)).comp
    ULift.moduleEquiv.toLinearMap)

theorem stableGeneratorHom_one (k : ℤ) (m : ℕ) (j : ℤ) (h : (m:ℤ)-k=j)
    (x : (P.level k).obj (op ⦋m⦌ₛ)) :
    P.stableGeneratorHom k m j h x (ULift.up 1)=P.stableGenerator k m j h x := by
  change (1:ℚ) • P.stableGenerator k m j h x=_
  rw [one_smul]

theorem rationalSource_hom_ext {M : ModuleCat.{u} ℚ} (f g : ModuleCat.of ℚ (ULift.{u} ℚ) ⟶ M)
    (h : f (ULift.up 1)=g (ULift.up 1)) : f=g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  have hr : r=r.down • (ULift.up 1 : ULift.{u} ℚ) := by
    apply ULift.down_injective
    simp
  rw [hr,map_smul,map_smul]
  exact congrArg (fun t => r.down • t) h

theorem stableGeneratorHom_vertex_cycle (k j : ℤ) (h : ((0:ℕ):ℤ)-k=j)
    (x : (P.level k).obj (op ⦋0⦌ₛ)) :
    P.stableGeneratorHom k 0 j h x ≫ P.stableChains.d j (j-1)=0 := by
  apply rationalSource_hom_ext
  change P.stableChains.d j (j-1) (P.stableGeneratorHom k 0 j h x (ULift.up 1))=0
  rw [stableGeneratorHom_one]
  exact P.stableGenerator_boundary_vertex k j h x

theorem stableGeneratorHom_edge_boundary (k n : ℤ) (hk : ((0:ℕ):ℤ)-k=n-1)
    (e : (P.level k).obj (op ⦋1⦌ₛ)) :
    P.stableGeneratorHom k 1 n (by omega) e ≫ P.stableChains.d n (n-1)=
      P.stableGeneratorHom k 0 (n-1) hk ((P.level k).map (semiSimplexFace (0 : Fin 2)).op e)-
      P.stableGeneratorHom k 0 (n-1) hk ((P.level k).map (semiSimplexFace (1 : Fin 2)).op e) := by
  apply rationalSource_hom_ext
  change P.stableChains.d n (n-1) (P.stableGeneratorHom k 1 n (by omega) e (ULift.up 1))=
    P.stableGeneratorHom k 0 (n-1) hk ((P.level k).map (semiSimplexFace (0 : Fin 2)).op e) (ULift.up 1)-
    P.stableGeneratorHom k 0 (n-1) hk ((P.level k).map (semiSimplexFace (1 : Fin 2)).op e) (ULift.up 1)
  rw [stableGeneratorHom_one,stableGeneratorHom_one,stableGeneratorHom_one,
    P.stableGenerator_boundary_succ k 0 n (n-1) (by omega) hk e,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_one_zsmul,sub_eq_add_neg]

end RationalStableSemiSimplicialData

end Novikov
