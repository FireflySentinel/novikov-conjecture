module

public import Novikov.WallSurgery.Odd.FingerStraightSetup
public import Novikov.WallSurgery.Odd.PointDrag

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology MulOpposite
open Novikov.SmoothCobordism (HandleSphere CompactManifold)
open Novikov.SmoothCobordism.Slide
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation)
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "w" => (1 : π →* ℤˣ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

def fingerAvoid {P : DegreeOneNormalMap.{u} w U A ξ k z} (f : ι → FramedTube U P.map k)
    (i j : ι) : Set P.manifold :=
  (⋃ l ∈ {l | l ≠ j}, range fun s => (f l (s,0)).1.1) ∪
    (fun x : F₂ => (f i (capSphere' false x,0)).1.1) '' closedBall 0 1

theorem isCompact_fingerAvoid [Finite ι] {P : DegreeOneNormalMap.{u} w U A ξ k z}
    {f : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f) (i j : ι) :
    IsCompact (fingerAvoid f i j) := by
  have hcore (l : ι) : Continuous fun s => (f l (s,0)).1.1 :=
    (hf.framed l).isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact ((Set.toFinite {l | l ≠ j}).isCompact_biUnion fun l _ => isCompact_range (hcore l)).union
    ((isCompact_closedBall _ _).image
      ((hcore i).comp (contMDiff_capSphere' (d := k) false).continuous))

theorem notMem_fingerAvoid {P : DegreeOneNormalMap.{u} w U A ξ k z}
    {f : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f) (i j : ι) {t₀ : F₁} (ht₀ : t₀ ≠ 0) :
    (f i (capSphere' false 0,t₀)).1.1 ∉ fingerAvoid f i j := by
  have hinj (l : ι) : Injective fun p => (f l p).1.1 :=
    (hf.framed l).isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hne (c : HandleSphere (k+1)) :
      (f i (c,0)).1.1 ≠ (f i (capSphere' false 0,t₀)).1.1 := fun h =>
    ht₀ (congrArg Prod.snd (hinj i h)).symm
  rintro (h | ⟨x,-,hx⟩)
  · obtain ⟨l,-,c,hc⟩ := mem_iUnion₂.mp h
    by_cases hl : l = i
    · subst hl
      exact hne c hc
    · exact Set.disjoint_left.mp (hf.disjoint hl) (mem_range_self (c,0)) ⟨_,hc.symm⟩
  · exact hne _ hx

theorem exists_finger_drag [Finite ι] (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U A ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (i j : ι) (a : π)
    {t₀ : F₁} (ht₀ : t₀ ≠ 0) :
    ∃ (H : Isotopy P.manifold P.manifold) (Γ : C(I × Cover U P.map, Cover U P.map)),
      (∀ t, ContMDiff (manifoldModel (2*k+1)) (manifoldModel (2*k+1)) ∞ (H.slice t) ∧
        ContMDiff (manifoldModel (2*k+1)) (manifoldModel (2*k+1)) ∞ (H.slice t).symm) ∧
      ContMDiff ((𝓡∂ 1).prod (manifoldModel (2*k+1))) (manifoldModel (2*k+1)) ∞
        (fun q : I × P.manifold => H.slice q.1 q.2) ∧
      (∀ x, H.slice 0 x = x) ∧
      (∃ O : Set P.manifold, IsOpen O ∧ fingerAvoid f i j ⊆ O ∧ ∀ t, ∀ x ∈ O, H.slice t x = x) ∧
      (∀ t x, (manifoldModel (2*k+1)).IsInteriorPoint x →
        (manifoldModel (2*k+1)).IsInteriorPoint (H.slice t x)) ∧
      (∀ t y, (Γ (t,y)).1.1 = H.slice t y.1.1) ∧ (∀ y, Γ (0,y) = y) ∧
      (∀ t (g : π) y, Γ (t,g • y) = g • Γ (t,y)) ∧
      Γ (1,f j (capSphere' true 0,0)) = a⁻¹ • f i (capSphere' false 0,t₀) := by
  have hk0 : 0 < k := lt_of_lt_of_le two_pos hk
  have := pathConnectedSpace_cover_of_isConnectedMap U P.map
    (fun n hn => hP n (hn.trans (le_trans one_le_two hk)))
  have : Finite {x : ι × Bool // x.1 ≠ j ∨ x = (i,false)} := Subtype.finite
  let y₀ : Cover U P.map := f j (capSphere' true 0,0)
  let y₁ : Cover U P.map := a⁻¹ • f i (capSphere' false 0,t₀)
  have hsm (l : ι) : ContMDiff (tubeModel (k+1) k) (manifoldModel (2*k+1)) ∞
      fun p => (f l p).1.1 := (hf.framed l).isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have hint (l : ι) (p) : (f l p).1.1 ∈ (manifoldModel (2*k+1)).interior P.manifold :=
    (hf.framed l).isInteriorPoint p
  have hinj (l : ι) : Injective fun p => (f l p).1.1 :=
    (hf.framed l).isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hdisj {l l' : ι} (h : l ≠ l') (p q) : (f l p).1.1 ≠ (f l' q).1.1 := fun e =>
    Set.disjoint_left.mp (hf.disjoint h) (mem_range_self p) ⟨q,e.symm⟩
  let g (x : {x : ι × Bool // x.1 ≠ j ∨ x = (i,false)}) (z : F₂) :
      ManifoldInterior (manifoldModel (2*k+1)) P.manifold :=
    ManifoldInterior.mk (f x.1.1 (capSphere' x.1.2 z,0)).1.1 (hint _ _)
  have hg (x) : ContMDiff 𝓘(ℝ, F₂) 𝓘(ℝ, Fin (2*k+1) → ℝ) ∞ (g x) := fun z => by
    refine ManifoldInterior.contMDiffAt_iff_val.mpr ?_
    exact ((hsm x.1.1).comp ((contMDiff_capSphere' (d := k) x.1.2).prodMk
      (contMDiff_const (c := (0 : F₁))))).contMDiffAt
  have hg₀ (x) (z : F₂) : g x z ≠ ManifoldInterior.mk y₀.1.1 (hint _ _) := fun h => by
    have h' : (f x.1.1 (capSphere' x.1.2 z,0)).1.1 = (f j (capSphere' true 0,0)).1.1 :=
      congrArg ManifoldInterior.val h
    by_cases hx : x.1.1 = j
    · have hx' : x.1 = (i,false) := x.2.resolve_left fun h => h hx
      rw [hx] at h'
      have h2 := congrArg Prod.fst (hinj j h')
      rw [hx'] at h2
      exact capSphere_false_ne_true z h2
    · exact hdisj hx _ _ h'
  have hg₁ (x) (z : F₂) : g x z ≠ ManifoldInterior.mk y₁.1.1 (hint i (capSphere' false 0,t₀)) :=
    fun h => by
      have h' : (f x.1.1 (capSphere' x.1.2 z,0)).1.1 = (f i (capSphere' false 0,t₀)).1.1 :=
        congrArg ManifoldInterior.val h
      by_cases hx : x.1.1 = i
      · rw [hx] at h'
        exact ht₀ (congrArg Prod.snd (hinj i h')).symm
      · exact hdisj hx _ _ h'
  obtain ⟨γ,hγ,hγl⟩ := exists_avoiding_path hk0 P.manifold P.map y₀ y₁
    (hint j (capSphere' true 0,0)) (hint i (capSphere' false 0,t₀)) g hg hg₀ hg₁
  let V : Set (ManifoldInterior (manifoldModel (2*k+1)) P.manifold) :=
    ManifoldInterior.val ⁻¹' (fingerAvoid f i j)ᶜ
  have hV : IsOpen V := (isCompact_fingerAvoid hf i j).isClosed.isOpen_compl.preimage
    ManifoldInterior.continuous_val
  have hγV : range γ ⊆ V := by
    rintro _ ⟨s,rfl⟩ (h | h)
    · obtain ⟨l,hl,c,hc⟩ := mem_iUnion₂.mp h
      obtain ⟨b,z,hz⟩ := exists_capSphere_eq c
      refine hγ s ⟨(l,b),Or.inl hl⟩ z (ManifoldInterior.val_injective ?_)
      change (γ s).val = (f l (capSphere' b z,0)).1.1
      rw [hz]
      exact hc.symm
    · obtain ⟨z,-,hz⟩ := h
      exact hγ s ⟨(i,false),Or.inr rfl⟩ z (ManifoldInterior.val_injective hz.symm)
  obtain ⟨F,hFs,hF0,hFc,hFV,τ,hτ,hτγ⟩ :=
    exists_isotopy_drag (EN := Fin (2*k+1) → ℝ) hV γ hγV
  obtain ⟨H,Γ,hHs,hJ,hH0,hHv,hfix,hi,hΓb,hΓ0,hΓg⟩ :=
    exists_coverIsotopy (U := U) (m := 2*k) P.map F hFs hF0 hFc
  have hO : fingerAvoid f i j ⊆ (ManifoldInterior.val '' F.support)ᶜ := by
    rintro x hx ⟨y,hy,rfl⟩
    exact hFV hy hx
  refine ⟨H,Γ,hHs,hJ,hH0,⟨_,(hFc.image ManifoldInterior.continuous_val).isClosed.isOpen_compl,
    hO,fun t x hx => hfix t x hx⟩,hi,hΓb,hΓ0,hΓg,?_⟩
  have cov : IsCoveringMap (Cover.base U P.map) :=
    (Even.Cover.isQuotientCoveringMap_base U P.map).isCoveringMap
  let cγ : C(I,P.manifold) := ⟨fun s => (γ s).val,
    ManifoldInterior.continuous_val.comp γ.continuous⟩
  let cτ : C(I,P.manifold) := ⟨fun s => (τ s).val,
    ManifoldInterior.continuous_val.comp τ.continuous⟩
  have h0 : cγ 0 = Cover.base U P.map y₀ := congrArg ManifoldInterior.val γ.source
  let β' : C(I, Cover U P.map) := cov.liftPath cγ y₀ h0
  have hβ' (s : I) : Cover.base U P.map (β' s) = cγ s :=
    congrFun (cov.liftPath_lifts cγ y₀ h0) s
  have h1 : β' 1 = y₁ := hγl β' (cov.liftPath_zero cγ y₀ h0) hβ'
  let β : C(I, Cover U P.map) := ⟨fun s => Γ (s,y₀),
    Γ.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hhom : cτ.HomotopicRel cγ {0,1} :=
    Path.Homotopic.map hτγ ⟨ManifoldInterior.val,ManifoldInterior.continuous_val⟩
  have h := lift_apply_one_eq cov β β' (by
    change Γ (0,y₀) = β' 0
    rw [hΓ0]
    exact (cov.liftPath_zero cγ y₀ h0).symm) cτ cγ (fun s => by
      change (Γ (s,y₀)).1.1 = (τ s).val
      rw [hΓb,hτ]
      exact hHv s (ManifoldInterior.mk y₀.1.1 (hint _ _))) hβ' hhom
  exact h.trans h1


end Novikov.WallSurgery.Odd
