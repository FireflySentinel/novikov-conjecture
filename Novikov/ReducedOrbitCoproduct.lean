module

public import Novikov.OrbitTransportCoproduct

@[expose] public section

noncomputable section

open CategoryTheory Bost
open scoped Classical TensorProduct DirectSum

namespace Novikov

variable {G A S : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar]

abbrev OrbitReducedL (n : ℤ) (q : TransportOrbit (G:=G) (S:=S)) :=
  ReducedTransportRationalL (S:=transportOrbitQuotient q) α n

def reducedOrbitCoproductMap (n : ℤ) :
    (⨁ q : TransportOrbit (G:=G) (S:=S), OrbitReducedL α n q) →ₗ[ℤ]
      ReducedTransportRationalL (S:=S) α n :=
  DirectSum.toModule ℤ _ _ (fun q => reducedTransportLMap α (transportOrbitInclusion q) n)

theorem reducedOrbitCoproductMap_lof (n : ℤ) (q : TransportOrbit (G:=G) (S:=S))
    (a : OrbitReducedL α n q) :
    reducedOrbitCoproductMap α n (DirectSum.lof ℤ _ _ q a)=
      reducedTransportLMap α (transportOrbitInclusion q) n a := by
  exact DirectSum.toModule_lof ℤ
    (M:=fun r : TransportOrbit (G:=G) (S:=S) => ↥(OrbitReducedL α n r))
    (φ:=fun r => reducedTransportLMap α (transportOrbitInclusion r) n) q a

theorem transportOrbitRationalEquiv_augmentation (n : ℤ) :
    (transportAugmentationLMap (S:=S) α n).comp
      (transportOrbitRationalEquiv (S:=S) (cstarUnitizationAction α) n).toLinearMap =
    (transportOrbitRationalEquiv (S:=S) (AlgebraicTransport.trivialAction (G:=G)) n).toLinearMap.comp
      (DirectSum.lmap (fun q : TransportOrbit (G:=G) (S:=S) =>
        transportAugmentationLMap (S:=transportOrbitQuotient q) α n)) := by
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro a
  let E := transportOrbitRationalEquiv (S:=S) (cstarUnitizationAction α) n
  let F := transportOrbitRationalEquiv (S:=S) (AlgebraicTransport.trivialAction (G:=G)) n
  change transportAugmentationLMap (S:=S) α n (E (DirectSum.lof ℤ _ _ q a))=
    F (DirectSum.lmap (fun r : TransportOrbit (G:=G) (S:=S) =>
      transportAugmentationLMap (S:=transportOrbitQuotient r) α n) (DirectSum.lof ℤ _ _ q a))
  rw [DirectSum.lmap_lof]
  exact (congrArg (transportAugmentationLMap (S:=S) α n)
    (transportOrbitRationalEquiv_lof (cstarUnitizationAction α) n q a)).trans
      ((DFunLike.congr_fun (transportAugmentationLMap_natural α (transportOrbitInclusion q) n) a).symm.trans
        (transportOrbitRationalEquiv_lof (AlgebraicTransport.trivialAction (G:=G)) n q
          (transportAugmentationLMap (S:=transportOrbitQuotient q) α n a)).symm)

theorem reducedOrbitCoproductMap_val (n : ℤ) :
    ((transportAugmentationLMap (S:=S) α n).ker.subtype).comp (reducedOrbitCoproductMap α n) =
    (transportOrbitRationalEquiv (S:=S) (cstarUnitizationAction α) n).toLinearMap.comp
      (DirectSum.lmap (fun q : TransportOrbit (G:=G) (S:=S) =>
        (transportAugmentationLMap (S:=transportOrbitQuotient q) α n).ker.subtype)) := by
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro a
  let E := transportOrbitRationalEquiv (S:=S) (cstarUnitizationAction α) n
  change (reducedOrbitCoproductMap (S:=S) α n (DirectSum.lof ℤ _ _ q a)).val=
    E (DirectSum.lmap (fun r : TransportOrbit (G:=G) (S:=S) =>
      (transportAugmentationLMap (S:=transportOrbitQuotient r) α n).ker.subtype)
        (DirectSum.lof ℤ _ _ q a))
  rw [reducedOrbitCoproductMap_lof,DirectSum.lmap_lof]
  exact (transportOrbitRationalEquiv_lof (cstarUnitizationAction α) n q a.val).symm

theorem reducedOrbitCoproductMap_bijective (n : ℤ) :
    Function.Bijective (reducedOrbitCoproductMap (S:=S) α n) := by
  let E := transportOrbitRationalEquiv (S:=S) (cstarUnitizationAction α) n
  let F := transportOrbitRationalEquiv (S:=S) (AlgebraicTransport.trivialAction (G:=G)) n
  let f := DirectSum.lmap (fun q : TransportOrbit (G:=G) (S:=S) =>
    (transportAugmentationLMap (S:=transportOrbitQuotient q) α n).ker.subtype)
  have hf : Function.Injective f := (DirectSum.lmap_injective (fun r : TransportOrbit (G:=G) (S:=S) =>
    (transportAugmentationLMap (S:=transportOrbitQuotient r) α n).ker.subtype)).mpr
    (fun q => (transportAugmentationLMap (S:=transportOrbitQuotient q) α n).ker.injective_subtype)
  have hval (z) : (reducedOrbitCoproductMap (S:=S) α n z).val=E (f z) :=
    DFunLike.congr_fun (reducedOrbitCoproductMap_val (S:=S) α n) z
  refine ⟨fun a b h => hf (E.injective ((hval a).symm.trans ((congrArg Subtype.val h).trans (hval b)))),?_⟩
  intro x
  let z := E.symm x.val
  have hz : ∀ q : TransportOrbit (G:=G) (S:=S),
      (transportAugmentationLMap (S:=transportOrbitQuotient q) α n) (z q)=0 := by
    have h := DFunLike.congr_fun (transportOrbitRationalEquiv_augmentation (S:=S) α n) z
    change transportAugmentationLMap (S:=S) α n (E z)=
      F (DirectSum.lmap (fun q : TransportOrbit (G:=G) (S:=S) =>
        transportAugmentationLMap (S:=transportOrbitQuotient q) α n) z) at h
    have hx : transportAugmentationLMap (S:=S) α n x.val=0 := x.property
    rw [E.apply_symm_apply,hx] at h
    have h' : DirectSum.lmap (fun q : TransportOrbit (G:=G) (S:=S) =>
        transportAugmentationLMap (S:=transportOrbitQuotient q) α n) z=0 :=
      F.injective (h.symm.trans (map_zero F).symm)
    intro q
    exact congrArg (fun w : ⨁ r : TransportOrbit (G:=G) (S:=S),
      ℚ ⊗[ℤ] TransportProjectiveL (S:=transportOrbitQuotient r)
        (AlgebraicTransport.trivialAction (G:=G)) n => w q) h'
  let y : ⨁ q : TransportOrbit (G:=G) (S:=S), OrbitReducedL α n q :=
    DFinsupp.mk z.support (fun q => ⟨z q.val,hz q.val⟩)
  have hy : f y=z := by
    ext q
    change (y q).val=z q
    dsimp only [y]
    rw [DFinsupp.mk_apply]
    split_ifs with hq
    · rfl
    · exact (DFinsupp.notMem_support_iff.mp hq).symm
  refine ⟨y,Subtype.ext ?_⟩
  rw [hval,hy,E.apply_symm_apply]

end Novikov
