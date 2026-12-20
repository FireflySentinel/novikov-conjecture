module

public import Novikov.OrbitSpectrumAugmentation
public import Novikov.RationalSpectrumBarExact

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace Novikov

variable (valid : StrictProjectiveAdTransport) (G : Type) [Group G]

theorem assemblyGeometricLHomologyClass_of_orbit_squares
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup) valid))
    (e : ∀ q : ℤ, (algebraicTransportProjectiveChains G G).homology q ≅ augmentationModule G q)
    {d : ℕ} (M : ClosedOrientedManifold d) (L : ∀ i : ℕ, rationalCohomology M.space (4*i))
    (f : M.space ⟶ classifyingSpace G)
    (F : (Orbit.TrivialOrbits G).FullSubcategory ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ)
    {Ftot Fpt : ChainComplex (ModuleCat.{1} ℚ) ℤ}
    (α : F ⟶ (Functor.const _).obj Ftot) (β : F ⟶ (Functor.const _).obj Fpt)
    (Φ : F ⟶ (Orbit.TrivialOrbits G).ι ⋙ algebraicOrbitProjectiveSpectrum valid G)
    (Φtot : Ftot ⟶ (algebraicOrbitProjectiveSpectrum valid G).obj (Orbit.terminal G))
    (Φpt : Fpt ⟶ algebraicTransportProjectiveChains G G)
    (htot : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      α.app K ≫ Φtot =
        Φ.app K ≫ (algebraicOrbitProjectiveSpectrum valid G).map (Orbit.terminalIsTerminal.from K.obj))
    (hpt : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      Φ.app K ≫ algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup) valid =
        β.app K ≫ Φpt)
    (w : (rationalSpectrumBarTotal F).homology (d:ℤ))
    (hclass : homologyMap (rationalSpectrumBarNatMap
          ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map Φpt)) (d:ℤ)
          (homologyMap (rationalSpectrumBarNatMap β) (d:ℤ) w) =
        homologyMap (spectrumFamilyAugmentation (algebraicOrbitProjectiveSpectrum valid G)
            (algebraicOrbitRegularAugmentation valid G) (Orbit.TrivialOrbits G)) (d:ℤ)
          ((trivialOrbitSpectrumHomologyEquiv valid G h e d).symm
            (fourToTwoPeriodicHomology (classifyingSpace G) d
              (rationalPeriodicHomologyMap f 4 (d:ℤ) (geometricLHomologyClass M L))))) :
    homologyMap (Φtot ≫ (terminalAlgebraicTransportSpectrumIso valid G).hom) (d:ℤ)
        (homologyMap (rationalSpectrumBarAugmentation F α) (d:ℤ) w) =
      assemblyGeometricLHomologyClass valid G h e M L f := by
  let a := spectrumFamilyAugmentation (algebraicOrbitProjectiveSpectrum valid G)
    (algebraicOrbitRegularAugmentation valid G) (Orbit.TrivialOrbits G)
  have ha : QuasiIso a := trivialOrbitSpectrumAugmentation_quasiIso valid G h
  have hsq : rationalSpectrumBarNatMap Φ ≫ a =
      rationalSpectrumBarNatMap β ≫ rationalSpectrumBarNatMap
        ((Functor.const (Orbit.TrivialOrbits G).FullSubcategory).map Φpt) := by
    change rationalSpectrumBarNatMap Φ ≫ rationalSpectrumBarNatMap
      (Functor.whiskerLeft (Orbit.TrivialOrbits G).ι (algebraicOrbitRegularAugmentation valid G)) = _
    rw [rationalSpectrumBarNatMap_comp, rationalSpectrumBarNatMap_comp]
    exact congrArg rationalSpectrumBarNatMap (NatTrans.ext (funext fun K => hpt K))
  have htotal : rationalSpectrumBarAugmentation F α ≫ Φtot =
      rationalSpectrumBarNatMap Φ ≫ trivialOrbitAlgebraicAssembly valid G := by
    unfold trivialOrbitAlgebraicAssembly
    rw [rationalSpectrumBarAugmentation_postcomp]
    refine Eq.trans ?_ (rationalSpectrumBarAugmentation_natural Φ _).symm
    exact congrArg (rationalSpectrumBarAugmentation F) (NatTrans.ext (funext fun K => htot K))
  have hw : homologyMap (rationalSpectrumBarNatMap Φ) (d:ℤ) w =
      (trivialOrbitSpectrumHomologyEquiv valid G h e d).symm
        (fourToTwoPeriodicHomology (classifyingSpace G) d
          (rationalPeriodicHomologyMap f 4 (d:ℤ) (geometricLHomologyClass M L))) := by
    have : IsIso (homologyMap a (d:ℤ)) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).mp (ha.quasiIsoAt _)
    refine (ConcreteCategory.bijective_of_isIso (homologyMap a (d:ℤ))).1 ?_
    refine Eq.trans ?_ hclass
    have hh := congrArg (fun t => homologyMap t (d:ℤ)) hsq
    rw [homologyMap_comp, homologyMap_comp] at hh
    exact ConcreteCategory.congr_hom hh w
  have hh := congrArg (fun t => homologyMap (t ≫ (terminalAlgebraicTransportSpectrumIso valid G).hom)
    (d:ℤ)) htotal
  simp only [Category.assoc, homologyMap_comp] at hh
  rw [assemblyGeometricLHomologyClass, ← hw, trivialOrbitGroupRingAssembly]
  simp only [homologyMap_comp]
  exact ConcreteCategory.congr_hom hh w

end Novikov
