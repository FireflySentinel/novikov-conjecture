module

public import Novikov.WallSurgery.Even.Kernel51
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Even

universe u v

theorem Cover.isQuotientCoveringMap_base {π : Type} [Group π] {M : Type u} {Y : Type v}
    [TopologicalSpace M] [TopologicalSpace Y] (U : UniversalCover π Y) (φ : C(M, Y)) :
    IsQuotientCoveringMap (Cover.base U φ) π := by
  have hcov := U.isQuotientCoveringMap.isCoveringMap
  have hsurj : Surjective (Cover.base U φ) := fun m => by
    obtain ⟨e, he⟩ := U.isQuotientCoveringMap.surjective (φ m)
    exact ⟨⟨(m, e), he.symm⟩, rfl⟩
  have hopen : IsOpenMap (Cover.base U φ) := by
    intro W hW
    obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 hW
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro m ⟨x, hx, rfl⟩
    have hxV : x.1 ∈ V := by
      rw [← hVW] at hx
      exact hx
    obtain ⟨V₁, V₂, h₁, h₂, hm, he, hsub⟩ := isOpen_prod_iff.1 hV x.1.1 x.1.2 hxV
    refine ⟨V₁ ∩ φ ⁻¹' (U.proj '' V₂), ?_,
      h₁.inter ((hcov.isLocalHomeomorph.isOpenMap V₂ h₂).preimage φ.continuous),
      hm, x.1.2, he, x.2.symm⟩
    rintro m' ⟨hm', e', he', hpe⟩
    refine ⟨⟨(m', e'), hpe.symm⟩, ?_, rfl⟩
    rw [← hVW]
    exact hsub ⟨hm', he'⟩
  exact
    { toIsQuotientMap := hopen.isQuotientMap (Cover.base U φ).continuous hsurj
      continuous_const_smul := fun g => continuous_const_smul g
      apply_eq_iff_mem_orbit := fun {a b} => by
        constructor
        · intro h
          change a.1.1 = b.1.1 at h
          obtain ⟨g, hg⟩ := U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
            (show U.proj a.1.2 = U.proj b.1.2 by rw [← a.2, ← b.2, h])
          exact ⟨g, Subtype.ext (Prod.ext h.symm hg)⟩
        · rintro ⟨g, rfl⟩
          rfl
      disjoint := fun x => by
        obtain ⟨V, hV, hd⟩ := U.isQuotientCoveringMap.disjoint x.1.2
        refine ⟨Cover.map U φ ⁻¹' V, (Cover.map U φ).continuous.continuousAt hV, fun g hg => ?_⟩
        obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := hg
        exact hd g ⟨_, ⟨z.1.2, hz, rfl⟩, hy⟩ }

section Pullback

variable {X Y E : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

theorem quasiIso_pullback_snd (q : C(E, Y)) (hq : IsCoveringMap q)
    (e : ContinuousMap.HomotopyEquiv X Y) :
    (inducedMap ℤ (⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩ :
      C({x : X × E // e x.1 = q x.2}, E))).QuasiIso := by
  set F : C({x : X × E // e x.1 = q x.2}, E) :=
    ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩ with hF
  obtain ⟨H⟩ := e.right_inv
  obtain ⟨L⟩ := e.left_inv
  have hH0 : ∀ y, H (0, y) = e (e.invFun y) := fun y => H.apply_zero y
  have hH1 : ∀ y, H (1, y) = y := fun y => H.apply_one y
  have hL0 : ∀ x, L (0, x) = e.invFun (e x) := fun x => L.apply_zero x
  have hL1 : ∀ x, L (1, x) = x := fun x => L.apply_one x
  set HK : C(I × E, Y) := ⟨fun p => H (σ p.1, q p.2), by fun_prop⟩ with hHK
  have hK0 : ∀ a, HK (0, a) = q (ContinuousMap.id E a) := fun a => by
    change H (σ 0, q a) = q a
    rw [symm_zero, hH1]
  set K := hq.liftHomotopy HK (ContinuousMap.id E) hK0 with hK
  have hKl : ∀ t a, q (K (t, a)) = H (σ t, q a) := fun t a =>
    congrFun (hq.liftHomotopy_lifts HK (ContinuousMap.id E) hK0) (t, a)
  have hKz : ∀ a, K (0, a) = a := fun a => hq.liftHomotopy_zero HK (ContinuousMap.id E) hK0 a
  have hGmem : ∀ a, e (e.invFun (q a)) = q (K (1, a)) := fun a => by
    rw [hKl, symm_one, hH0]
  set G : C(E, {x : X × E // e x.1 = q x.2}) :=
    ⟨fun a => ⟨(e.invFun (q a), K (1, a)), hGmem a⟩, by fun_prop⟩ with hG
  have hFG : (F.comp G).Homotopic (ContinuousMap.id E) := by
    refine ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := K
      map_zero_left := hKz
      map_one_left := fun _ => rfl }⟩
  set M₁ : C(I × {x : X × E // e x.1 = q x.2}, Y) :=
    ⟨fun p => e (L (σ p.1, p.2.1.1)), e.toFun.continuous.comp
      (L.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))⟩ with hM₁
  have hN₁0 : ∀ a, M₁ (0, a) = q (F a) := fun a => by
    change e (L (σ 0, a.1.1)) = q a.1.2
    rw [symm_zero, hL1]
    exact a.2
  set N₁ := hq.liftHomotopy M₁ F hN₁0 with hN₁
  have hN₁l : ∀ t a, q (N₁ (t, a)) = e (L (σ t, a.1.1)) := fun t a =>
    congrFun (hq.liftHomotopy_lifts M₁ F hN₁0) (t, a)
  have hN₁z : ∀ a, N₁ (0, a) = F a := fun a => hq.liftHomotopy_zero M₁ F hN₁0 a
  set N₁e : C({x : X × E // e x.1 = q x.2}, E) := ⟨fun a => N₁ (1, a), by fun_prop⟩ with hN₁e
  set M₂ : C(I × {x : X × E // e x.1 = q x.2}, Y) :=
    ⟨fun p => H (p.1, e p.2.1.1), H.continuous.comp (continuous_fst.prodMk
      (e.toFun.continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))⟩ with hM₂
  have hN₂0 : ∀ a, M₂ (0, a) = q (N₁e a) := fun a => by
    change H (0, e a.1.1) = q (N₁ (1, a))
    rw [hH0, hN₁l, symm_one, hL0]
  set N₂ := hq.liftHomotopy M₂ N₁e hN₂0 with hN₂
  have hN₂l : ∀ t a, q (N₂ (t, a)) = H (t, e a.1.1) := fun t a =>
    congrFun (hq.liftHomotopy_lifts M₂ N₁e hN₂0) (t, a)
  have hN₂z : ∀ a, N₂ (0, a) = N₁ (1, a) := fun a => hq.liftHomotopy_zero M₂ N₁e hN₂0 a
  set G' : C({x : X × E // e x.1 = q x.2}, E) := ⟨fun a => N₂ (1, a), by fun_prop⟩ with hG'
  have hqG' : ∀ a, q (G' a) = e a.1.1 := fun a => by
    change q (N₂ (1, a)) = _
    rw [hN₂l, hH1]
  have hKG' : ∀ a, K (1, G' a) = N₁ (1, a) := by
    intro a
    have h := hq.eq_of_comp_eq (A := I) (g₁ := fun t => K (t, G' a)) (g₂ := fun t => N₂ (σ t, a))
      (by fun_prop) (by fun_prop) (funext fun t => by
        change q (K (t, G' a)) = q (N₂ (σ t, a))
        rw [hKl, hN₂l, hqG']) 0 (by
        rw [hKz, symm_zero]
        rfl)
    have h1 := congrFun h 1
    change K (1, G' a) = N₂ (σ 1, a) at h1
    rw [h1, symm_one, hN₂z]
  have hGG' : (G.comp G').Homotopic (ContinuousMap.id _) := by
    refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => ⟨(L (σ p.1, p.2.1.1), N₁ (p.1, p.2)), (hN₁l p.1 p.2).symm⟩
      continuous_toFun := Continuous.subtype_mk ((L.continuous.comp
        ((continuous_symm.comp continuous_fst).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        N₁.continuous) _
      map_zero_left := fun a => Subtype.ext (Prod.ext (by
        change L (σ 0, a.1.1) = a.1.1
        rw [symm_zero, hL1]) (hN₁z a))
      map_one_left := fun a => Subtype.ext (Prod.ext (by
        change L (σ 1, a.1.1) = e.invFun (q (G' a))
        rw [symm_one, hL0, hqG']) (hKG' a).symm) }⟩
  intro n
  have h1 : (Homology.map ℤ F n).comp (Homology.map ℤ G n) = LinearMap.id := by
    rw [← Homology.map_comp, Homology.map_eq_of_homotopic ℤ hFG, Homology.map_id]
  have h2 : (Homology.map ℤ G n).comp (Homology.map ℤ G' n) = LinearMap.id := by
    rw [← Homology.map_comp, Homology.map_eq_of_homotopic ℤ hGG', Homology.map_id]
  have hGb : Bijective (Homology.map ℤ G n) :=
    ⟨LeftInverse.injective (g := Homology.map ℤ F n) fun x => LinearMap.congr_fun h1 x,
      RightInverse.surjective (g := Homology.map ℤ G' n) fun x => LinearMap.congr_fun h2 x⟩
  change Bijective (Homology.map ℤ F n)
  refine ⟨fun x y hxy => ?_, fun y => ⟨Homology.map ℤ G n y, LinearMap.congr_fun h1 y⟩⟩
  obtain ⟨x', rfl⟩ := hGb.2 x
  obtain ⟨y', rfl⟩ := hGb.2 y
  have hx := LinearMap.congr_fun h1 x'
  have hy := LinearMap.congr_fun h1 y'
  change Homology.map ℤ F n (Homology.map ℤ G n x') = x' at hx
  change Homology.map ℤ F n (Homology.map ℤ G n y') = y' at hy
  rw [hx, hy] at hxy
  rw [hxy]

end Pullback

theorem quasiIso_boundaryMap_of_homotopyEquiv {π : Type} [Group π] {M Y : Type u}
    [TopologicalSpace M] [TopologicalSpace Y] (U : UniversalCover π Y) (φ : C(M, Y))
    (S : Set M) (A : Set Y) (h : ContinuousMap.HomotopyEquiv S A) (hh : ∀ x, (h x : Y) = φ x.1)
    (hfB : MapsTo (Cover.map U φ) (Cover.base U φ ⁻¹' S) (U.proj ⁻¹' A)) :
    (boundaryMap (Cover.map U φ) hfB).QuasiIso := by
  set B : Set (Cover U φ) := Cover.base U φ ⁻¹' S with hB
  set B' : Set U.space := U.proj ⁻¹' A with hB'
  set q : C(B', A) := ⟨A.restrictPreimage U.proj,
    U.proj.continuous.restrictPreimage⟩ with hq
  have hcov : IsCoveringMap q :=
    U.isQuotientCoveringMap.isCoveringMap.restrictPreimage A
  set ρ : C(B, {x : S × B' // h x.1 = q x.2}) :=
    ⟨fun x => ⟨(⟨x.1.1.1, x.2⟩, ⟨x.1.1.2, by
        change U.proj x.1.1.2 ∈ A
        rw [← x.1.2, show φ x.1.1.1 = (h ⟨x.1.1.1, x.2⟩ : Y) from (hh ⟨x.1.1.1, x.2⟩).symm]
        exact (h ⟨x.1.1.1, x.2⟩).2⟩), Subtype.ext ((hh ⟨x.1.1.1, x.2⟩).trans x.1.2)⟩, by
      have h1 : Continuous fun x : B => x.1.1 := continuous_subtype_val.comp continuous_subtype_val
      exact Continuous.subtype_mk (((continuous_fst.comp h1).subtype_mk _).prodMk
        ((continuous_snd.comp h1).subtype_mk _)) _⟩ with hρ
  set ρ' : C({x : S × B' // h x.1 = q x.2}, B) :=
    ⟨fun y => ⟨⟨(y.1.1.1, y.1.2.1), (hh y.1.1).symm.trans (congrArg Subtype.val y.2)⟩, y.1.1.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      · exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)⟩ with hρ'
  have hρρ' : ρ'.comp ρ = ContinuousMap.id _ := ContinuousMap.ext fun x => rfl
  have hρ'ρ : ρ.comp ρ' = ContinuousMap.id _ := ContinuousMap.ext fun x => rfl
  have hρq : (inducedMap ℤ ρ).QuasiIso :=
    Homology.quasiIso_of_homotopy_inverse ℤ ρ ρ' (by rw [hρρ']) (by rw [hρ'ρ])
  have hsnd := quasiIso_pullback_snd q hcov h
  have hres : (inducedMap ℤ (OAI.Topology.SingularHomology.Relative.restrictMap B B'
      (Cover.map U φ) hfB)).QuasiIso := by
    have e : OAI.Topology.SingularHomology.Relative.restrictMap B B' (Cover.map U φ) hfB =
        (⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩ :
          C({x : S × B' // h x.1 = q x.2}, B')).comp ρ := ContinuousMap.ext fun x => rfl
    intro n
    rw [e, inducedMap_comp, ChainMap.homologyMap_comp]
    exact (hsnd n).comp (hρq n)
  intro n
  have H : ((boundaryMap (Cover.map U φ) hfB).homologyMap n).comp
      ((OAI.Topology.SingularHomology.Chains.subspaceMap ℤ B).homologyMap n) =
        ((OAI.Topology.SingularHomology.Chains.subspaceMap ℤ B').homologyMap n).comp
          ((inducedMap ℤ (OAI.Topology.SingularHomology.Relative.restrictMap B B'
            (Cover.map U φ) hfB)).homologyMap n) :=
    ChainMap.homologyMap_comm
      (OAI.Topology.SingularHomology.Relative.restrictMap_comm ℤ B B' (Cover.map U φ) hfB) n
  have hb : Bijective (((boundaryMap (Cover.map U φ) hfB).homologyMap n).comp
      ((OAI.Topology.SingularHomology.Chains.subspaceMap ℤ B).homologyMap n)) := by
    rw [H]
    exact (OAI.Topology.SingularHomology.Chains.quasiIso_subspaceMap ℤ B' n).comp (hres n)
  have hs := OAI.Topology.SingularHomology.Chains.quasiIso_subspaceMap ℤ B n
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hs.2 x
    obtain ⟨y, rfl⟩ := hs.2 y
    exact congrArg _ (hb.1 hxy)
  · obtain ⟨y, rfl⟩ := hb.2 x
    exact ⟨(OAI.Topology.SingularHomology.Chains.subspaceMap ℤ B).homologyMap n y, rfl⟩

end Novikov.WallSurgery.Even
