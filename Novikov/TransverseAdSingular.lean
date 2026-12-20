module

public import Novikov.TransverseAdBorel
public import Novikov.DeltaSingularComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

namespace Novikov

open DeltaComparison RationalStableSemiSimplicialData
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup

universe v

theorem quasiIsoAt_of_elements {K L : ChainComplex (ModuleCat.{v} ℚ) ℕ} (f : K ⟶ L)
    (i j k : ℕ) (hi : (ComplexShape.down ℕ).prev j = i) (hk : (ComplexShape.down ℕ).next j = k)
    (surj : ∀ z : L.X j, L.d j k z = 0 → ∃ w : K.X j, K.d j k w = 0 ∧
      ∃ c : L.X i, f.f j w - z = L.d i j c)
    (inj : ∀ w : K.X j, K.d j k w = 0 → ∀ c : L.X i, f.f j w = L.d i j c →
      ∃ c' : K.X i, w = K.d i j c') : QuasiIsoAt f j := by
  have exact_cycles (M : ChainComplex (ModuleCat.{v} ℚ) ℕ) (x : M.X j) (hx : M.d j k x = 0) :
      ∃ y : M.cycles j, M.iCycles j y = x := by
    have h := ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (M.iCycles j) (M.d j k) (M.iCycles_d j k)) (M.cyclesIsKernel j k hk)
    exact (ShortComplex.moduleCat_exact_iff _).mp h x hx
  have exact_boundary (M : ChainComplex (ModuleCat.{v} ℚ) ℕ) (y : M.cycles j)
      (hy : M.homologyπ j y = 0) : ∃ c : M.X i, M.toCycles i j c = y := by
    have h := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (M.toCycles i j) (M.homologyπ j) (M.toCycles_comp_homologyπ i j))
      (M.homologyIsCokernel i j hi)
    exact (ShortComplex.moduleCat_exact_iff _).mp h y hy
  have inj_cycles (M : ChainComplex (ModuleCat.{v} ℚ) ℕ) : Function.Injective (M.iCycles j) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have surj_pi (M : ChainComplex (ModuleCat.{v} ℚ) ℕ) : Function.Surjective (M.homologyπ j) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have icyc (M : ChainComplex (ModuleCat.{v} ℚ) ℕ) (c : M.X i) :
      M.iCycles j (M.toCycles i j c) = M.d i j c :=
    ConcreteCategory.congr_hom (M.toCycles_i i j) c
  have dcyc (M : ChainComplex (ModuleCat.{v} ℚ) ℕ) (y : M.cycles j) :
      M.d j k (M.iCycles j y) = 0 :=
    ConcreteCategory.congr_hom (M.iCycles_d j k) y
  have hmap (y : K.cycles j) : homologyMap f j (K.homologyπ j y) =
      L.homologyπ j (cyclesMap f j y) :=
    ConcreteCategory.congr_hom (homologyπ_naturality f j) y
  have imap (y : K.cycles j) : L.iCycles j (cyclesMap f j y) = f.f j (K.iCycles j y) :=
    ConcreteCategory.congr_hom (cyclesMap_i f j) y
  rw [quasiIsoAt_iff_isIso_homologyMap,ConcreteCategory.isIso_iff_bijective]
  constructor
  · refine (injective_iff_map_eq_zero (homologyMap f j).hom).mpr fun x hx => ?_
    obtain ⟨y,rfl⟩ := surj_pi K x
    have h1 : L.homologyπ j (cyclesMap f j y) = 0 := (hmap y).symm.trans hx
    obtain ⟨c,hc⟩ := exact_boundary L _ h1
    have h2 : f.f j (K.iCycles j y) = L.d i j c := by
      rw [← imap,← hc,icyc]
    obtain ⟨c',hc'⟩ := inj _ (dcyc K y) c h2
    have h3 : y = K.toCycles i j c' := inj_cycles K (hc'.trans (icyc K c').symm)
    rw [h3]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i j) c'
  · intro x
    obtain ⟨z,rfl⟩ := surj_pi L x
    obtain ⟨w,hw,c,hc⟩ := surj (L.iCycles j z) (dcyc L z)
    obtain ⟨y,hy⟩ := exact_cycles K w hw
    refine ⟨K.homologyπ j y,?_⟩
    have h1 : cyclesMap f j y = z + L.toCycles i j c := by
      apply inj_cycles L
      rw [imap,hy,map_add,icyc,← hc]
      abel
    refine (hmap y).trans ?_
    rw [h1,map_add,show L.homologyπ j (L.toCycles i j c) = 0 from
      ConcreteCategory.congr_hom (L.toCycles_comp_homologyπ i j) c,add_zero]

section Generic

variable {E : SemiSimplexCategoryᵒᵖ ⥤ Type v} {X : Type} [TopologicalSpace X]

theorem quasiIso_of_boundaryExtensions (π : E ⟶ singularDelta X ⋙ uliftFunctor.{v})
    (hE : BoundaryExtensions E fun n y => (π.app (op ⦋n⦌ₛ) y).down) :
    QuasiIso (semiSimplicialModuleChainMap
      (Functor.whiskerRight π stableRationalFree.{v})) := by
  let B := singularDelta X ⋙ uliftFunctor.{v}
  let p : ∀ n, E.obj (op ⦋n⦌ₛ) → C(Simplex n, X) := fun n y => (π.app (op ⦋n⦌ₛ) y).down
  have hp : ∀ (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (y : E.obj (op ⦋n⦌ₛ)),
      p m (sface E e y) = (p n y).comp (orderSimplexMap e) := by
    intro n m e y
    have h := ConcreteCategory.congr_hom (π.naturality
      (SemiSimplexCategory.homEquiv.symm e : (⦋m⦌ₛ : SemiSimplexCategory) ⟶ ⦋n⦌ₛ).op) y
    exact (congrArg ULift.down h).trans (sface_singularDelta e (π.app (op ⦋n⦌ₛ) y).down)
  let up : ∀ n, (singularDelta X).obj (op ⦋n⦌ₛ) → B.obj (op ⦋n⦌ₛ) := fun _ x => ULift.up x
  let down : ∀ n, B.obj (op ⦋n⦌ₛ) → (singularDelta X).obj (op ⦋n⦌ₛ) := fun _ x => x.down
  have hup (n : ℕ) (z : Chains ℚ X (n+1)) :
      chainBd B n (Finsupp.lmapDomain ℚ ℚ (up (n+1)) z) =
        Finsupp.lmapDomain ℚ ℚ (up n) (Chains.boundary ℚ n z) :=
    (mapDomain_chainBd (A := singularDelta X) (B := B) up (fun _ _ _ _ => rfl) n z).trans
      (congrArg _ (chainBd_singularDelta n z))
  have hdown (n : ℕ) (z : B.obj (op ⦋n+1⦌ₛ) →₀ ℚ) :
      Chains.boundary ℚ n (Finsupp.lmapDomain ℚ ℚ (down (n+1)) z) =
        Finsupp.lmapDomain ℚ ℚ (down n) (chainBd B n z) :=
    (chainBd_singularDelta n _).symm.trans
      (mapDomain_chainBd (A := B) (B := singularDelta X) down (fun _ _ _ _ => rfl) n z)
  have updown (n : ℕ) (z : B.obj (op ⦋n⦌ₛ) →₀ ℚ) :
      Finsupp.lmapDomain ℚ ℚ (up n) (Finsupp.lmapDomain ℚ ℚ (down n) z) = z := by
    simp only [Finsupp.lmapDomain_apply,← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_id
  have upinj (n : ℕ) : Function.Injective (Finsupp.lmapDomain ℚ ℚ (up n)) :=
    Finsupp.mapDomain_injective ULift.up_injective
  have split (n : ℕ) (w : E.obj (op ⦋n⦌ₛ) →₀ ℚ) :
      Finsupp.lmapDomain ℚ ℚ (π.app (op ⦋n⦌ₛ)) w =
        Finsupp.lmapDomain ℚ ℚ (up n) (Finsupp.lmapDomain ℚ ℚ (p n) w) := by
    change Finsupp.mapDomain (π.app (op ⦋n⦌ₛ)) w =
      Finsupp.mapDomain (up n) (Finsupp.mapDomain (p n) w)
    rw [← Finsupp.mapDomain_comp]
    rfl
  refine (quasiIso_iff _).mpr fun j => ?_
  cases j with
  | zero =>
    refine quasiIsoAt_of_elements _ 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero
      (fun (z : B.obj (op ⦋0⦌ₛ) →₀ ℚ) _ => ?_)
      (fun (w : E.obj (op ⦋0⦌ₛ) →₀ ℚ) _ (c : B.obj (op ⦋1⦌ₛ) →₀ ℚ) hc => ?_)
    · obtain ⟨w,c,h⟩ := surjective_zero hp hE (Finsupp.lmapDomain ℚ ℚ (down 0) z)
      refine ⟨w,?_,Finsupp.lmapDomain ℚ ℚ (up 1) c,?_⟩
      · rw [HomologicalComplex.shape _ _ _ (by simp)]
        rfl
      · change Finsupp.lmapDomain ℚ ℚ (π.app (op ⦋0⦌ₛ)) w - z = chainBd B 0 (Finsupp.lmapDomain ℚ ℚ (up 1) c)
        rw [hup,← h]
        refine Eq.trans ?_ (map_sub (Finsupp.lmapDomain ℚ ℚ (up 0)) _ _).symm
        rw [← split,updown]
    · have h : Finsupp.lmapDomain ℚ ℚ (p 0) w =
          Chains.boundary ℚ 0 (Finsupp.lmapDomain ℚ ℚ (down 1) c) :=
        upinj 0 ((split 0 w).symm.trans (hc.trans
          ((congrArg (chainBd B 0) (updown 1 c).symm).trans (hup 0 _))))
      exact injective_zero hp hE w _ h
  | succ n =>
    refine quasiIsoAt_of_elements _ (n+2) (n+1) n (ChainComplex.prev ℕ (n+1))
      (ChainComplex.next_nat_succ n) (fun (z : B.obj (op ⦋n+1⦌ₛ) →₀ ℚ) hz => ?_)
      (fun (w : E.obj (op ⦋n+1⦌ₛ) →₀ ℚ) hw (c : B.obj (op ⦋n+2⦌ₛ) →₀ ℚ) hc => ?_)
    · have hz' : Chains.boundary ℚ n (Finsupp.lmapDomain ℚ ℚ (down (n+1)) z) = 0 := by
        rw [hdown]
        change Finsupp.lmapDomain ℚ ℚ (down n) (chainBd B n z) = 0
        rw [show chainBd B n z = 0 from hz,map_zero]
      obtain ⟨w,hw,c,h⟩ := surjective_succ hp hE n _ hz'
      refine ⟨w,hw,Finsupp.lmapDomain ℚ ℚ (up (n+2)) c,?_⟩
      change Finsupp.lmapDomain ℚ ℚ (π.app (op ⦋n+1⦌ₛ)) w - z = chainBd B (n+1) (Finsupp.lmapDomain ℚ ℚ (up (n+2)) c)
      rw [hup,← h]
      refine Eq.trans ?_ (map_sub (Finsupp.lmapDomain ℚ ℚ (up (n+1))) _ _).symm
      rw [← split,updown]
    · have h : Finsupp.lmapDomain ℚ ℚ (p (n+1)) w =
          Chains.boundary ℚ (n+1) (Finsupp.lmapDomain ℚ ℚ (down (n+2)) c) :=
        upinj (n+1) ((split (n+1) w).symm.trans (hc.trans
          ((congrArg (chainBd B (n+1)) (updown (n+2) c).symm).trans (hup (n+1) _))))
      exact injective_succ hp hE n w hw _ h

end Generic

variable (q k : ℕ) (Y : Type) [TopologicalSpace Y]

abbrev thomSingularData : SemiSimplexCategoryᵒᵖ ⥤ Type 1 :=
  singularDelta (ThomSpace q k Y) ⋙ uliftFunctor.{1}

abbrev thomSingularChains : ChainComplex (ModuleCat.{1} ℚ) ℤ :=
  shiftedSetChains (k:ℤ) (thomSingularData q k Y)

def transverseSingularData : TransverseAdSimplex.level q k Y ⟶ thomSingularData q k Y where
  app _ := TypeCat.ofHom fun X => ULift.up X.simplex
  naturality _ _ _ := rfl

def transverseAdSingularMap : transverseAdChains q k Y ⟶ thomSingularChains q k Y :=
  shiftedSetChainMap (transverseSingularData q k Y) (k:ℤ)

variable {Y} {Y' : Type} [TopologicalSpace Y'] (g : C(Y, Y'))

def thomSingularDataMap : thomSingularData q k Y ⟶ thomSingularData q k Y' where
  app _ := TypeCat.ofHom fun x => ULift.up ((ThomSpace.map g).comp x.down)
  naturality _ _ _ := rfl

theorem transverseAdSingularMap_natural :
    shiftedSetChainMap (TransverseAdSimplex.levelMap q k g) (k:ℤ) ≫
        transverseAdSingularMap q k Y' =
      transverseAdSingularMap q k Y ≫ shiftedSetChainMap (thomSingularDataMap q k g) (k:ℤ) := by
  unfold transverseAdSingularMap
  rw [← shiftedSetChainMap_comp,← shiftedSetChainMap_comp]
  rfl

theorem quasiIso_transverseAdSingularMap_of_boundaryExtensions
    (hE : BoundaryExtensions (TransverseAdSimplex.level q k Y)
      fun n (X : TransverseAdSimplex q k Y n) => X.simplex) :
    QuasiIso (transverseAdSingularMap q k Y) := by
  have h := quasiIso_of_boundaryExtensions (transverseSingularData q k Y) hE
  exact (quasiIso_extendMap_iff _ (stableLevelEmbedding (k:ℤ))).mpr h

end Novikov
