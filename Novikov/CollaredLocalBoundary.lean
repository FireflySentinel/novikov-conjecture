module

public import Novikov.CollaredFundamentalClass
public import Novikov.CollaredBoundaryClass
public import Novikov.LefschetzDuality.Statements

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval

namespace Novikov.WallSurgery.Tori

open Novikov.LefschetzDuality

theorem mem_boundary_sup_of_forall_local {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] {A : Set W} {m : ℕ} (hW : IsCollaredManifold m A)
    (c : Chains ℤ W (m + 1)) (hc : boundary ℤ m c ∈ supportedIn ℤ A m)
    (h : ∀ x ∉ A, c ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      supportedIn ℤ ({x}ᶜ : Set W) (m + 1)) :
    c ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ A (m + 1) := by
  have hA : IsClosed A := hW.exists_collar.2
  obtain ⟨κ, hκ, h0, ho⟩ := hW.collar
  obtain ⟨_⟩ := hW.interiorCharts
  let K : ManifoldCollar (TopCat.of W) A :=
    { carrier := range κ
      closed_carrier := hκ.isClosed_range
      chart := hκ.isEmbedding.toHomeomorph
      zero_apply := h0
      open_initial := ho }
  have hb : (supportedComplex ℤ A).projection.f (m + 1) c ∈
      (Relative.complex ℤ A).cycles (m + 1) := (Subcomplex.projection_mem_cycles _).2 hc
  set β := (Relative.complex ℤ A).cycleClass _ hb with hβ
  have hres : ∀ (x : W) (hx : x ∉ A),
      (Relative.inducedMap ℤ A ({x}ᶜ : Set W) (ContinuousMap.id W)
        (fun y hy (e : y = x) => hx (e ▸ hy))).homologyMap (m + 1) β = 0 := by
    intro x hx
    obtain ⟨a, ⟨w, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.1 (h x hx)
    have hx' : (supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (m + 1) c ∈
        (Relative.complex ℤ ({x}ᶜ : Set W)).cycles (m + 1) :=
      (Subcomplex.projection_mem_cycles _).2
        ((mem_supportedIn _).2 (((mem_supportedIn _).1 hc).trans
          (subset_compl_singleton_iff.2 hx)))
    refine Eq.trans ?_ (relative_cycleClass_eq_zero_of_decomposition _ _ c hx' w s hs he.symm)
    rw [hβ, ChainMap.homologyMap_cycleClass]
    have e : push ℤ (ContinuousMap.id W) (m + 1) c = c := push_id ℤ _ _
    exact (Relative.complex ℤ ({x}ᶜ : Set W)).cycleClass_eq_iff _ _ |>.2
      (by
        rw [show (Relative.inducedMap ℤ A ({x}ᶜ : Set W) (ContinuousMap.id W)
            (fun y hy (e : y = x) => hx (e ▸ hy))).f (m + 1)
              ((supportedComplex ℤ A).projection.f (m + 1) c) =
            (supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (m + 1) c from
          congrArg ((supportedComplex ℤ ({x}ᶜ : Set W)).projection.f (m + 1)) e, sub_self]
        exact zero_mem _)
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  let f : C((Aᶜ : Set W), W) := Chains.inclusion Aᶜ
  let L : Set (Aᶜ : Set W) := f ⁻¹' K.lowSet (1 / 2)
  have hσ : (Relative.inducedMap ℤ L (K.lowSet (1 / 2)) f (fun _ hy => hy)).QuasiIso := by
    refine relativeExcision_of_preimage f rfl _ (K.isOpen_lowSet _)
      hA.isOpen_compl.isOpenEmbedding_subtypeVal (eq_univ_of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · exact Or.inr (K.subset_lowSet h2 hx)
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨b, hbβ⟩ := (hσ (m + 1)).2
    ((Relative.inducedMap ℤ A (K.lowSet (1 / 2)) (ContinuousMap.id W)
      (K.subset_lowSet h2)).homologyMap (m + 1) β)
  have hL : IsCompact Lᶜ := by
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    have e : Subtype.val '' Lᶜ = (K.lowSet (1 / 2))ᶜ := by
      ext x
      refine ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ?_⟩
      exact ⟨⟨x, fun hA' => hx (K.subset_lowSet h2 hA')⟩, hx, rfl⟩
    rw [e]
    exact (K.isOpen_lowSet _).isClosed_compl.isCompact
  have hb0 : b = 0 := by
    have key : ∀ x (hx : x ∉ L), (Relative.inducedMap ℤ L ({x}ᶜ : Set (Aᶜ : Set W))
        (ContinuousMap.id _) (fun y hy (e : y = x) => hx (e ▸ hy))).homologyMap (m + 1) b = 0 := by
      intro x hx
      have hm : MapsTo f ({x}ᶜ : Set (Aᶜ : Set W)) ({x.1}ᶜ : Set W) :=
        fun _ hy e => hy (Subtype.ext e)
      have hq : (Relative.inducedMap ℤ ({x}ᶜ : Set (Aᶜ : Set W)) ({x.1}ᶜ : Set W) f hm).QuasiIso := by
        refine relativeExcision_of_preimage f ?_ hm isOpen_compl_singleton
          hA.isOpen_compl.isOpenEmbedding_subtypeVal (eq_univ_of_forall fun z => ?_)
        · ext y
          exact ⟨fun hy e => hy (Subtype.ext e), fun hy e => hy (congrArg Subtype.val e)⟩
        · by_cases hz : z = x.1
          · exact Or.inl ⟨x, hz.symm⟩
          · exact Or.inr hz
      refine (hq (m + 1)).1 (Eq.trans ?_ (map_zero _).symm)
      have hxW : x.1 ∉ K.lowSet (1 / 2) := hx
      have hmW : MapsTo (ContinuousMap.id W) (K.lowSet (1 / 2)) ({x.1}ᶜ : Set W) :=
        fun y hy (e : y = x.1) => hxW (e ▸ hy)
      refine (relativeInducedMap_comp _ _ _ _ _ _).trans ?_
      have e₁ := relativeInducedMap_comp f (ContinuousMap.id W) (fun _ hy => hy : MapsTo f L _)
        hmW (m + 1) b
      have e₂ := relativeInducedMap_comp (ContinuousMap.id W) (ContinuousMap.id W)
        (K.subset_lowSet h2) hmW (m + 1) β
      rw [hbβ] at e₁
      exact e₁.symm.trans (e₂.trans (hres x.1 x.2))
    have hz : CompatibleLocalClasses (m + 1) (M := (Aᶜ : Set W)) fun _ => 0 :=
      fun _ => ⟨univ, univ_mem, fun _ _ _ => ⟨0, fun _ _ => map_zero _⟩⟩
    obtain ⟨V, hV⟩ : ∃ V : Set (Aᶜ : Set W), L = Vᶜ := ⟨Lᶜ, (compl_compl _).symm⟩
    have hVc : IsCompact V := by rwa [hV, compl_compl] at hL
    have hu := existsUnique_chainClass_of_compatible (m + 1) _ hz V hVc
    clear hbβ
    revert b
    rw [hV]
    intro b key
    exact hu.unique (fun x hx => key x (not_not.2 hx)) (fun _ _ => map_zero _)
  have hβ0 : β = 0 := by
    refine (K.quasiIso_lowSet h2 (by norm_num) (m + 1)).1 ?_
    rw [← hbβ, hb0, map_zero, map_zero]
  obtain ⟨w, hw⟩ := (Subcomplex.projection_mem_boundaries _).1
    ((Complex.cycleClass_eq_zero_iff _ _).1 hβ0)
  exact Submodule.mem_sup.2 ⟨_, ⟨w, rfl⟩, _, hw, add_sub_cancel _ _⟩

end Novikov.WallSurgery.Tori
