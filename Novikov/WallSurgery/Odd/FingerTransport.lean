module

public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Odd.TubeSheets
public import Novikov.WallSurgery.Even.CoverEquivalence

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)} {k : ℕ}

theorem isLocalHomeomorph_coverBase : IsLocalHomeomorph (Cover.base U φ) :=
  (Even.Cover.isQuotientCoveringMap_base U φ).isCoveringMap.isLocalHomeomorph

def coverHomeomorph [CompactSpace M] [T2Space M] (e : C(Cover U φ, Cover U φ)) (b : C(M, M))
    (hb : Bijective b) (hbase : ∀ y, (e y).1.1 = b y.1.1) (heq : ∀ (g : π) y, e (g • y) = g • e y) :
    Cover U φ ≃ₜ Cover U φ := by
  have hfree : ∀ (g : π) (y : Cover U φ), g • y = y → g = 1 := fun g y h => by
    have hq := Even.Cover.isQuotientCoveringMap_base U φ
    let := hq.isCancelSMul
    exact IsCancelSMul.right_cancel g 1 y (by rw [h, one_smul])
  have horbit : ∀ y y' : Cover U φ, y.1.1 = y'.1.1 → ∃ g : π, g • y' = y := fun y y' h =>
    (Even.Cover.isQuotientCoveringMap_base U φ).apply_eq_iff_mem_orbit.1 h
  have hinj : Injective e := by
    intro y y' h
    have h1 : y.1.1 = y'.1.1 := hb.1 (by rw [← hbase, ← hbase, h])
    obtain ⟨g, hg⟩ := horbit y y' h1
    have h2 : g • e y' = e y' := by rw [← heq, hg, h]
    rw [← hg, hfree g _ h2, one_smul]
  have hsurj : Surjective e := by
    intro z
    obtain ⟨m, hm⟩ := hb.2 z.1.1
    obtain ⟨y, hy⟩ := (Even.Cover.isQuotientCoveringMap_base U φ).surjective m
    have h1 : z.1.1 = (e y).1.1 := by
      rw [hbase]
      exact (hm.symm.trans (congrArg b hy.symm))
    obtain ⟨g, hg⟩ := horbit z (e y) h1
    exact ⟨g • y, (heq g y).trans hg⟩
  have hloc : IsLocalHomeomorph e := by
    have h1 : IsLocalHomeomorph (Cover.base U φ ∘ e) := by
      have h2 : (Cover.base U φ ∘ e) = (b.continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective b hb)) ∘ Cover.base U φ := funext fun y => hbase y
      rw [h2]
      exact (Homeomorph.isLocalHomeomorph _).comp isLocalHomeomorph_coverBase
    exact IsLocalHomeomorph.of_comp h1 isLocalHomeomorph_coverBase e.continuous
  exact (Equiv.ofBijective e ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen e.continuous
    hloc.isOpenMap

theorem coverHomeomorph_apply [CompactSpace M] [T2Space M] (e : C(Cover U φ, Cover U φ))
    (b : C(M, M)) (hb : Bijective b) (hbase : ∀ y, (e y).1.1 = b y.1.1)
    (heq : ∀ (g : π) y, e (g • y) = g • e y) (y : Cover U φ) :
    coverHomeomorph e b hb hbase heq y = e y := rfl

def coverForget (C : Set M) : C(Cover U (offMap φ C), Cover U φ) :=
  ⟨fun x => ⟨(x.1.1.1, x.1.2), x.2⟩,
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

def coverAvoid {Z : Type*} [TopologicalSpace Z] (C : Set M) (g : C(Z, Cover U φ))
    (h : ∀ z, (g z).1.1 ∈ Cᶜ) : C(Z, Cover U (offMap φ C)) :=
  ⟨fun z => ⟨(⟨(g z).1.1, h z⟩, (g z).1.2), (g z).2⟩,
    (((continuous_fst.comp (continuous_subtype_val.comp g.continuous)).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp g.continuous))).subtype_mk _⟩

theorem coverForget_coverAvoid {Z : Type*} [TopologicalSpace Z] (C : Set M) (g : C(Z, Cover U φ))
    (h : ∀ z, (g z).1.1 ∈ Cᶜ) (z : Z) : coverForget C (coverAvoid C g h z) = g z := rfl

theorem relationsOff_equivariant {τ : Type*} [Fintype τ] (e : Cover U φ ≃ₜ Cover U φ)
    (b : M → M) (hb : Injective b) (hbase : ∀ y, (e y).1.1 = b y.1.1)
    (heq : ∀ (g : π) y, e (g • y) = g • e y) (C : Set M)
    (g g' : τ → C(HandleSphere (k + 1), Cover U φ)) (hg : ∀ t a, g' t a = e (g t a))
    (h : ∀ t a, (g t a).1.1 ∈ Cᶜ) (h' : ∀ t a, (g' t a).1.1 ∈ (b '' C)ᶜ) :
    relationsOff w (b '' C) g' h' = relationsOff w C g h := by
  have hmem : ∀ m : M, m ∉ C ↔ b m ∉ b '' C := fun m => by rw [hb.mem_set_image]
  have hf : ∀ x : Cover U (offMap φ C), (e (coverForget C x)).1.1 ∈ (b '' C)ᶜ := by
    intro x
    rw [hbase]
    exact (hmem _).1 x.1.1.2
  have hf' : ∀ x : Cover U (offMap φ (b '' C)), (e.symm (coverForget (b '' C) x)).1.1 ∈ Cᶜ := by
    intro x
    refine (hmem _).2 ?_
    rw [← hbase, e.apply_symm_apply]
    exact x.1.1.2
  set F : C(Cover U (offMap φ C), Cover U (offMap φ (b '' C))) :=
    coverAvoid (b '' C) ((e : C(Cover U φ, Cover U φ)).comp (coverForget C)) hf with hF
  set G : C(Cover U (offMap φ (b '' C)), Cover U (offMap φ C)) :=
    coverAvoid C ((e.symm : C(Cover U φ, Cover U φ)).comp (coverForget (b '' C))) hf' with hG
  have hinjf : ∀ (C' : Set M) (x y : Cover U (offMap φ C')),
      coverForget C' x = coverForget C' y → x = y := by
    intro C' x y h
    have h1 := congrArg (fun q : Cover U φ => q.1.1) h
    have h2 := congrArg (fun q : Cover U φ => q.1.2) h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  have hFi : ∀ x, coverForget (b '' C) (F x) = e (coverForget C x) := fun x => rfl
  have hGi : ∀ x, coverForget C (G x) = e.symm (coverForget (b '' C) x) := fun x => rfl
  have hGF : G.comp F = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun x => hinjf _ _ _ ?_
    rw [ContinuousMap.comp_apply, hGi, hFi, e.symm_apply_apply]
    rfl
  have hFG : F.comp G = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun x => hinjf _ _ _ ?_
    rw [ContinuousMap.comp_apply, hFi, hGi, e.apply_symm_apply]
    rfl
  have hinj : Injective (Homology.map ℤ F k) :=
    (Homology.quasiIso_of_homotopy_inverse ℤ F G (by rw [hGF]) (by rw [hFG]) k).injective
  have hsmulf : ∀ (C' : Set M) (p : π) (x : Cover U (offMap φ C')),
      coverForget C' (p • x) = p • coverForget C' x := fun _ _ _ => rfl
  have hFeq : ∀ (p : π) x, F (p • x) = p • F x := by
    intro p x
    refine hinjf _ _ _ ?_
    rw [hFi, hsmulf, hsmulf, hFi, heq]
  have hlift : ∀ t, liftOff (b '' C) (g' t) (h' t) = F.comp (liftOff C (g t) (h t)) := by
    intro t
    refine ContinuousMap.ext fun a => hinjf _ _ _ ?_
    change g' t a = e (g t a)
    exact hg t a
  ext x
  rw [mem_relationsOff, mem_relationsOff]
  have key : Homology.map ℤ F k (∑ t, op (x t) • (sphereImage (liftOff C (g t) (h t)) :
      Homology ℤ (Cover U (offMap φ C)) k)) = ∑ t, op (x t) •
      (sphereImage (liftOff (b '' C) (g' t) (h' t)) :
        Homology ℤ (Cover U (offMap φ (b '' C))) k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_op_smul_of_equivariant F hFeq, map_sphereImage, hlift]
  constructor
  · intro h0
    exact hinj (by rw [key, h0, map_zero])
  · intro h0
    rw [← key, h0, map_zero]

section Transport

variable {A : Set Y} {ξ : ProjectionBundle Y} {z : Chains ℤ U.space (2 * k + 1)} {ι : Type*}
  [Fintype ι]

theorem exists_transportedTubes (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (h : I → P.manifold → P.manifold)
    (Γ : C(I × Cover U P.map, Cover U P.map))
    (hs : ∀ t, ContMDiff (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞ (h t))
    (hb : ∀ t x, Bijective (mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1))
      (h t) x))
    (hc : Continuous fun q : I × TangentBundle (manifoldModel (2 * k + 1)) P.manifold =>
      tangentMap (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) (h q.1) q.2)
    (hbij : ∀ t, Bijective (h t))
    (hi : ∀ t x, (manifoldModel (2 * k + 1)).IsInteriorPoint x →
      (manifoldModel (2 * k + 1)).IsInteriorPoint (h t x))
    (hΓ : ∀ t y, (Γ (t, y)).1.1 = h t y.1.1) (hΓ0 : ∀ y, Γ (0, y) = y)
    (heq : ∀ t (g : π) y, Γ (t, g • y) = g • Γ (t, y)) :
    ∃ (H : ι → FramedTube U P.map k) (hH : P.IsTubeSystem H), (∀ i p, H i p = Γ (1, f i p)) ∧
      coreClass H = coreClass f ∧ hH.relations = hf.relations := by
  set e : C(Cover U P.map, Cover U P.map) :=
    Γ.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)) with he
  set H : ι → FramedTube U P.map k := fun i => e.comp (f i) with hHd
  have hb1 : Continuous (h 1) := (hs 1).continuous
  have hHb : ∀ i p, (H i p).1.1 = h 1 (f i p).1.1 := fun i p => hΓ 1 _
  have framed : ∀ i, IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) (H i) := by
    intro i
    have hfm := hf.framed i
    have hfs : ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        fun p => (f i p).1.1 :=
      hfm.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
    have hfd : ∀ p, Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
        (fun p => (f i p).1.1) p) := fun p => by
      let h1 := (hfm.isSmoothOpenEmbedding.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have h2 := (hfm.isSmoothOpenEmbedding.isLocalDiffeomorph
        p).mfderivToContinuousLinearEquiv_coe (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have h3 : ∀ v, h1 v = mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
          (fun p => (f i p).1.1) p v := fun v => DFunLike.congr_fun h2 v
      refine ⟨fun a b hab => h1.injective ((h3 a).trans (hab.trans (h3 b).symm)), fun y =>
        ⟨h1.symm y, (h3 _).symm.trans (h1.apply_symm_apply y)⟩⟩
    refine isFramedTube_of_regularHomotopy P.framing P.degreeOne.orientation (oddCoordinates k)
      (f i) (H i) hfm (fun t p => h t (f i p).1.1) (fun t => (hs t).comp hfs) (fun t p => ?_) ?_
      (Γ.comp ((ContinuousMap.fst).prodMk ((f i).comp ContinuousMap.snd)))
      (fun t p => hΓ t _) (fun p => hΓ0 _) (fun p => rfl) ?_ fun t p => hi t _ (hfm.isInteriorPoint p)
    · change Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
        (h t ∘ fun p => (f i p).1.1) p)
      rw [mfderiv_comp p ((hs t _).mdifferentiableAt (by simp))
        ((hfs p).mdifferentiableAt (by simp))]
      exact (hb t _).comp (hfd p)
    · have h1 : (fun q : I × TangentBundle (tubeModel (k + 1) k)
            (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
          tangentMap (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
            (fun p => h q.1 (f i p).1.1) q.2) = fun q =>
          tangentMap (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) (h q.1)
            (tangentMap (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
              (fun p => (f i p).1.1) q.2) := by
        funext q
        exact tangentMap_comp_at q.2 ((hs q.1 _).mdifferentiableAt (by simp))
          ((hfs _).mdifferentiableAt (by simp))
      rw [h1]
      exact hc.comp (continuous_fst.prodMk
        ((hfs.continuous_tangentMap (by simp)).comp continuous_snd))
    · have h1 : (fun p => (H i p).1.1) = (hb1.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (h 1) (hbij 1))) ∘ fun p => (f i p).1.1 := funext (hHb i)
      rw [h1]
      exact (Homeomorph.isOpenEmbedding _).comp hfm.isSmoothOpenEmbedding.isOpenEmbedding
  have hH : P.IsTubeSystem H := by
    refine ⟨framed, fun i j hij => ?_⟩
    change Disjoint (range fun p => (H i p).1.1) (range fun p => (H j p).1.1)
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hx'
    have h1 : h 1 (f j q).1.1 = h 1 (f i p).1.1 := by
      rw [← hHb, ← hHb]
      exact hq.trans hp.symm
    exact disjoint_left.1 (hf.disjoint hij) (mem_range_self p) ⟨q, (hbij 1).1 h1⟩
  refine ⟨H, hH, fun _ _ => rfl, funext fun i => ?_, ?_⟩
  · change (sphereImage ((H i).comp (coreSphere k)) : Homology ℤ (Cover U P.map) k) =
      sphereImage ((f i).comp (coreSphere k))
    have h1 : ((f i).comp (coreSphere k)).Homotopic ((H i).comp (coreSphere k)) :=
      ⟨⟨Γ.comp ((ContinuousMap.fst).prodMk
        (((f i).comp (coreSphere k)).comp ContinuousMap.snd)), fun a => hΓ0 _, fun a => rfl⟩⟩
    exact (DFunLike.congr_fun (Homology.map_eq_of_homotopic ℤ h1 k) _).symm
  · set E := coverHomeomorph e ⟨h 1, hb1⟩ (hbij 1) (fun y => hΓ 1 y) (heq 1) with hE
    have hC : coreUnion H = h 1 '' coreUnion f := by
      unfold coreUnion
      rw [image_iUnion]
      refine iUnion_congr fun i => ?_
      rw [← range_comp]
      exact congrArg range (funext fun a => hHb i (a, 0))
    have h' : ∀ t a, (boundarySpheres H t a).1.1 ∈ (h 1 '' coreUnion f)ᶜ := fun t a =>
      hC ▸ hH.boundary_notMem t a
    change relationsOff w (coreUnion H) (boundarySpheres H) hH.boundary_notMem =
      relationsOff w (coreUnion f) (boundarySpheres f) hf.boundary_notMem
    rw [relationsOff_congr hC hH.boundary_notMem h']
    refine relationsOff_equivariant E (h 1) (hbij 1).1 (fun y => hΓ 1 y) (heq 1) _ _ _
      (fun t a => ?_) hf.boundary_notMem h'
    rcases t with t | t <;> rfl

end Transport

end Novikov.WallSurgery.Odd
