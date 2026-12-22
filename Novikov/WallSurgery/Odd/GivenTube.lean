module

public import Novikov.WallSurgery.Odd.Relations
public import Novikov.WallSurgery.Odd.RepresentingTubes

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair baseDatum)
open Novikov.SmoothCobordism (HandleSphere CompactManifold IsSmoothOpenEmbedding SurgeryTube)
open Novikov.HomotopySphere.OddSurgery
open Novikov.HomotopySphere.OddSurgery.Representation (norm_fibreScale_lt
  fibreScale_injective isLocalDiffeomorph_fibreScale isLocalDiffeomorphAt_prodMap_id
  exists_surgeryTube_regularHomotopic_disjoint)

universe u v

theorem exists_coverDatum {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u}
    [TopologicalSpace M] (U : UniversalCover π Y) (φ : C(M, Y)) {k : ℕ}
    (β : SphereDatum φ (k + 1)) :
    ∃ α : SphereDatum (Cover.map U φ) (k + 1), baseDatum α = β := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).locallyPathConnectedSpace
  have hcov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  set x₀ : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨e₀, he₀⟩ := U.isQuotientCoveringMap.surjective (β.disc x₀)
  obtain ⟨D, ⟨-, hD⟩, -⟩ := hcov.existsUnique_continuousMap_lifts β.disc x₀ e₀ he₀
  have hDp (x) : U.proj (D x) = β.disc x := congrFun hD x
  let st : C(HandleSphere (k + 1), closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩
  have hm (a) : φ (β.sphere a) = U.proj (D (st a)) := by
    rw [hDp]
    exact (β.disc_sphere a).symm
  let γ : C(HandleSphere (k + 1), Cover U φ) :=
    { toFun := fun a => ⟨(β.sphere a, D (st a)), hm a⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact β.sphere.continuous.prodMk (D.continuous.comp st.continuous) }
  have hds (a : HandleSphere (k + 1)) : D (sphereToBall a) = Cover.map U φ (γ a) := rfl
  refine ⟨⟨γ, D, hds⟩, ?_⟩
  obtain ⟨s, d, h⟩ := β
  unfold baseDatum
  congr 1
  exact ContinuousMap.ext hDp

theorem coreClass_mem_surgeryKernel {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v}
    [TopologicalSpace Y] {A : Set Y} {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
    {z : Chains ℤ U.space (2 * k + 1)} {ι : Type*} (hk : 1 ≤ k)
    {P : DegreeOneNormalMap.{u} w U A ξ k z} {f : ι → FramedTube U P.map k}
    (hf : P.IsTubeSystem f) (i : ι) : coreClass f i ∈ surgeryKernel w U P.map k := by
  obtain ⟨β, hβ, -⟩ := (hf.framed i).framed
  obtain ⟨α, hα⟩ := exists_coverDatum U P.map β
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : PreconnectedSpace (HandleSphere (k + 1)) := by
    refine Subtype.preconnectedSpace (isPreconnected_sphere ?_ _ _)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < k + 1 by omega)
  let g : C(HandleSphere (k + 1), Cover U P.map) := (f i).comp (coreSphere k)
  have hcov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have hbase (a) : Cover.base U P.map (g a) = Cover.base U P.map (α.sphere a) := by
    refine (hβ a).symm.trans ?_
    rw [← hα]
    rfl
  obtain ⟨c, hc⟩ := (Even.Cover.isQuotientCoveringMap_base U P.map).apply_eq_iff_mem_orbit.1
    (hbase (basePoint k))
  have hg : (fun a => g a) = fun a => c • α.sphere a := by
    refine (Even.Cover.isQuotientCoveringMap_base U P.map).isCoveringMap.eq_of_comp_eq
      g.continuous (α.sphere.continuous.const_smul c) (funext fun a => ?_) (basePoint k)
      hc.symm
    exact hbase a
  have hnull : (Cover.map U P.map).comp g =
      (⟨fun x => c • α.disc x, α.disc.continuous.const_smul c⟩ :
        C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, U.space)).comp
        ⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩ := by
    refine ContinuousMap.ext fun a => ?_
    change (g a).1.2 = c • α.disc (sphereToBall a)
    rw [α.disc_sphere, show g a = c • α.sphere a from congrFun hg a]
    rfl
  change (inducedMap ℤ (Cover.map U P.map)).homologyMap k (sphereImage g) = 0
  unfold sphereImage
  change ((inducedMap ℤ (Cover.map U P.map)).homologyMap k).comp
    ((inducedMap ℤ g).homologyMap k) (Novikov.WallSurgery.Even.sphereClass k) = 0
  rw [← ChainMap.homologyMap_comp, ← inducedMap_comp, hnull, inducedMap_comp,
    ChainMap.homologyMap_comp, LinearMap.comp_apply]
  obtain ⟨i', rfl⟩ : ∃ i', k = i' + 1 := ⟨k - 1, by omega⟩
  have := subsingleton_of_contractible ℤ
    (X := closedBall (0 : EuclideanSpace ℝ (Fin (i' + 1 + 1))) 1) i'
  rw [Subsingleton.elim ((inducedMap ℤ _).homologyMap (i' + 1)
    (Novikov.WallSurgery.Even.sphereClass (i' + 1))) 0, map_zero]
theorem exists_tubeSystem_of_surgeryTube {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
    [T2Space Y] [Small.{0} Y] {A : Set Y} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
    {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z)
    (hP : IsConnectedMap k P.map) (T : SurgeryTube P.manifold (k + 1) k)
    (β : SphereDatum P.map (k + 1)) (hβ : ∀ a, β.sphere a = T.toFun (a, 0))
    (hT : InImmersionClass P.framing β T.toFun)
    [Module.Finite (OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))ᵐᵒᵖ
      (surgeryKernel (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U P.map k)] :
    ∃ (r : ℕ) (f : Fin (r + 1) → FramedTube U P.map k) (_ : P.IsTubeSystem f),
      surgeryKernel (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U P.map k =
          Submodule.span (OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))ᵐᵒᵖ
            (range (coreClass f)) ∧
        ∃ (c : ℝ) (_ : 0 < c) (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ]
            EuclideanSpace ℝ (Fin (k + 1))),
          ∀ p, (f 0 p).1.1 = T.toFun (p.1, R (Representation.fibreScale c p.2)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : Small.{0} P.manifold := by
    rcases isEmpty_or_nonempty P.manifold with h | h
    · exact Countable.toSmall _
    · exact Novikov.HomotopySphere.EvenSurgery.small_of_secondCountable _
  obtain ⟨r, w, hw⟩ := Module.Finite.exists_fin
    (R := (OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))ᵐᵒᵖ)
    (M := surgeryKernel (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U P.map (j + 1))
  choose α hα using fun i : Fin r => exists_sphereDatum_of_homologyMap_eq_zero U P.map
    (by omega : 1 ≤ j) hP (w i).1 (w i).2
  have imm := fun i => exists_immersionClass P.toNormalMap (q := j + 1 + 1) (m := j + 1)
    (by omega) (by omega) (baseDatum (α i))
  choose g₀ hg₀ hiff using imm
  have hTl := T.isSmoothOpenEmbedding.isLocalDiffeomorph
  have disj : ∀ s : Finset (Fin r), ∃ Tn : Fin r → HandleSphere (j + 1 + 1) ×
        EuclideanSpace ℝ (Fin (j + 1 + 1)) → P.manifold,
      (∀ i ∈ s, IsOpenEmbedding (Tn i) ∧
        InImmersionClass P.framing (baseDatum (α i)) (Tn i)) ∧
      (∀ i ∈ s, ∀ x y, T.toFun (x, 0) ≠ Tn i (y, 0)) ∧
      ∀ i ∈ s, ∀ l ∈ s, i ≠ l → ∀ x y, Tn i (x, 0) ≠ Tn l (y, 0) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨g₀, by simp, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨Tn, hTn, h0, hd⟩ := ih
      have hloc (i : s) : IsLocalDiffeomorph (tubeModel (j + 1 + 1) (j + 1))
          (manifoldModel (2 * (j + 1) + 1)) ∞ (Tn i.1) := (hTn i.1 i.2).2.1
      let c : Option s → HandleSphere (j + 1 + 1) → P.manifold := fun o x =>
        o.elim (T.toFun (x, 0)) fun i => Tn i.1 (x, 0)
      have hc (o : Option s) : ContMDiff (𝓡 (j + 1 + 1 - 1))
          (manifoldModel (2 * (j + 1) + 1)) ∞ (c o) := by
        rcases o with _ | i
        · exact hTl.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
        · exact (hloc i).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
      have hci (o : Option s) (x) :
          c o x ∈ (manifoldModel (2 * (j + 1) + 1)).interior P.manifold := by
        rcases o with _ | i
        · exact ((hTl (x, 0)).isInteriorPoint_iff (by simp)).1
            BoundarylessManifold.isInteriorPoint
        · exact ((hloc i (x, 0)).isInteriorPoint_iff (by simp)).1
            BoundarylessManifold.isInteriorPoint
      obtain ⟨S, hS, hoff⟩ := exists_surgeryTube_regularHomotopic_disjoint (g₀ a) (hg₀ a).1
        c hc hci
      have hS' : InImmersionClass P.framing (baseDatum (α a)) S.toFun :=
        (hiff a S.toFun).2 ⟨S.isSmoothOpenEmbedding.isLocalDiffeomorph, Or.inl hS⟩
      refine ⟨Function.update Tn a S.toFun, fun i hi => ?_, fun i hi x y => ?_,
        fun i hi l hl hil x y => ?_⟩
      · by_cases h : i = a
        · subst h
          rw [Function.update_self]
          exact ⟨S.isSmoothOpenEmbedding.isOpenEmbedding, hS'⟩
        · rw [Function.update_of_ne h]
          exact hTn i ((Finset.mem_insert.1 hi).resolve_left h)
      · by_cases h : i = a
        · rw [h, Function.update_self]
          exact (hoff none y x).symm
        · rw [Function.update_of_ne h]
          exact h0 i ((Finset.mem_insert.1 hi).resolve_left h) x y
      · by_cases h : i = a
        · have hl' : l ≠ a := fun e => hil (h.trans e.symm)
          rw [h, Function.update_self, Function.update_of_ne hl']
          exact hoff (some ⟨l, (Finset.mem_insert.1 hl).resolve_left hl'⟩) x y
        · have hi' := (Finset.mem_insert.1 hi).resolve_left h
          by_cases h' : l = a
          · rw [h', Function.update_self, Function.update_of_ne h]
            exact (hoff (some ⟨i, hi'⟩) y x).symm
          · rw [Function.update_of_ne h, Function.update_of_ne h']
            exact hd i hi' l ((Finset.mem_insert.1 hl).resolve_left h') hil x y
  obtain ⟨Tn, hTn, h0, hd⟩ := disj Finset.univ
  obtain ⟨α₀, hα₀⟩ := exists_coverDatum U P.map β
  let αf : Fin (r + 1) → SphereDatum (Cover.map U P.map) (j + 1 + 1) := Fin.cons α₀ α
  let Tf : Fin (r + 1) → HandleSphere (j + 1 + 1) × EuclideanSpace ℝ (Fin (j + 1 + 1)) →
      P.manifold := Fin.cons T.toFun Tn
  have hTo : ∀ i, IsOpenEmbedding (Tf i) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact T.isSmoothOpenEmbedding.isOpenEmbedding
    · exact (hTn i (Finset.mem_univ i)).1
  have hTc : ∀ i, InImmersionClass P.framing (baseDatum (αf i)) (Tf i) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · change InImmersionClass P.framing (baseDatum α₀) T.toFun
      rw [hα₀]
      exact hT
    · exact (hTn i (Finset.mem_univ i)).2
  have hTd : ∀ i l, i ≠ l → ∀ x y, Tf i (x, 0) ≠ Tf l (y, 0) := by
    intro i l
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) l
    · exact fun h => (h rfl).elim
    · exact fun _ x y => h0 l (Finset.mem_univ l) x y
    · exact fun _ x y => (h0 i (Finset.mem_univ i) y x).symm
    · exact fun h x y => hd i (Finset.mem_univ i) l (Finset.mem_univ l)
        (fun e => h (congrArg Fin.succ e)) x y
  obtain ⟨f, hf, hcore, ε, hε, hR⟩ := exists_tubeSystem_of_immersed hk P αf Tf hTo hTc hTd
  obtain ⟨R, hR0⟩ := hR 0
  refine ⟨r, f, hf, le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_), ε⁻¹, inv_pos.2 hε, R,
    hR0⟩
  · have hsub : Submodule.span (OrientedGroupRing
        (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))ᵐᵒᵖ (range fun i => (w i).1) ≤
        Submodule.span (OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))ᵐᵒᵖ
          (range (coreClass f)) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, (hcore i.succ).trans (hα i)⟩
    refine hsub ?_
    have h1 := congrArg (Submodule.map (surgeryKernel
      (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U P.map (j + 1)).subtype) hw
    rw [Submodule.map_span, Submodule.map_subtype_top, ← range_comp] at h1
    change Submodule.span _ (range fun i => (w i).1) = _ at h1
    rw [h1]
    exact hx
  · rintro _ ⟨i, rfl⟩
    exact coreClass_mem_surgeryKernel (by omega) hf i

end Novikov.WallSurgery.Odd
