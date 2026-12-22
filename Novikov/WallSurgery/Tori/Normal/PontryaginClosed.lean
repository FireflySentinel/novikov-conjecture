module

public import Novikov.WallSurgery.Tori.Normal.NovikovTorus
public import Novikov.WallSurgery.Tori.Normal.SphereTorsion
public import Novikov.WallSurgery.Tori.Normal.DoubleChart
public import Novikov.WallSurgery.Tori.Normal.Orientation

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace unitInterval Matrix CategoryTheory
open Novikov.PontryaginDef
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold)
open SmoothCobordism.Slide (ManifoldInterior)

variable {k n K m r : ℕ} (y : StructureRep k n) (hr : 2 ≤ r) (hm : m = n + k + r + K)
  (hK : n + k + 2 ≤ K)
  (D : (x : y.manifold) →
    (TangentSpace (manifoldModel (k + n)) x × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ))
  (hDc : Continuous fun p : TangentBundle (manifoldModel (k + n)) y.manifold × (Fin r → ℝ) =>
    D p.1.proj (p.1.2, p.2))
  (hDi : ∀ x, Injective (D x))
  (J : (((Fin k → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ))
  (hD : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) < 1 / 2 → ∀ v w,
    D (y.collar.toFun a)
        (mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun a v, w) =
      J (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarCoord a v, w))
  (P : C(y.manifold, NormalGrass m K)) (hP : ∀ x v, (P x).1.mulVec (D x v) = 0)
  (P₀ : NormalGrass m K)
  (hP₀ : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) < 1 / 2 → P (y.collar.toFun a) = P₀)
  (χ : Disc k ≃ₜ (Fin k → unitInterval))
  (hχ : ∀ u : Disc k, ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 ↔ χ u ∈ Cube.boundary (Fin k))
  (f : C(Torus n, Ω^ (Fin k) (NormalGrass m K) P₀))
  (F : C(y.manifold, NormalGrass m K)) (hF : ∀ x, F x = f (y.map x).2 (χ (y.map x).1))
  (H : ContinuousMap.HomotopicRel P F
    {x | ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1})

include hr hm hK hDc hDi hD hP hP₀ hχ hF H

theorem isOfFinOrder_gaussCell_closed (hk : k = 0) :
    ∀ (s : ℕ) (e : Fin (s + 1) ↪ Fin n) (l : ℕ), l ≠ 0 →
      ∀ g : C(Torus n, Ω^ (Fin k) (NormalGrass m K) P₀),
      g.Homotopic (f.comp (torusNsmul n l)) → (∀ z ∈ torusSkeleton n s, g z = f 0) →
      ∀ a : Ω^ (Fin (s + 1)) (Ω^ (Fin k) (NormalGrass m K) P₀) (f 0),
        (∀ t, a t = g (torusExtend e (cubeTorus (s + 1) t))) → IsOfFinOrder (loopClass a) := by
  subst hk
  have interior (x : y.manifold) : x ∈ (manifoldModel (0 + n)).interior y.manifold := by
    refine mem_interior_of_norm_lt y ?_
    have : discVec y x = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    exact one_pos
  let ev : CoreInterior y ≃ₜ y.manifold :=
    ManifoldInterior.isOpenEmbedding_val.isEmbedding.toHomeomorphOfSurjective
      fun x => ⟨ManifoldInterior.mk x (interior x), rfl⟩
  have : CompactSpace (CoreInterior y) := ev.symm.compactSpace
  obtain ⟨hy, hyf⟩ := y.isHomotopyEquiv
  have : Unique (Disc 0) :=
    ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  let τ : Torus n ≃ₜ Torus (0 + n) :=
    Homeomorph.piCongrLeft (Y := fun _ : Fin (0 + n) => AddCircle (1 : ℝ))
      (finCongr (zero_add n).symm)
  let h : ContinuousMap.HomotopyEquiv (CoreInterior y) (Torus (0 + n)) :=
    ev.toHomotopyEquiv.trans (hy.trans
      (((Homeomorph.uniqueProd (Disc 0) (Torus n)).trans τ).toHomotopyEquiv))
  have hval (x : CoreInterior y) : h x = τ (y.map x.val).2 := by
    change τ ((hy.toFun x.val).2) = _
    rw [hyf]
  have : PathConnectedSpace (CoreInterior y) := by
    obtain ⟨E⟩ := h.left_inv
    have back (x : CoreInterior y) : Joined (h.invFun (h.toFun x)) x :=
      ⟨{ toFun := fun t => E (t, x)
         continuous_toFun := E.continuous.comp (continuous_id.prodMk continuous_const)
         source' := E.apply_zero x
         target' := E.apply_one x }⟩
    refine ⟨⟨h.invFun 0⟩, fun a b => ?_⟩
    exact (back a).symm.trans
      (((PathConnectedSpace.joined (h.toFun a) (h.toFun b)).map h.invFun.continuous).trans (back b))
  obtain ⟨z, hz, hzpush⟩ := exists_integralFundamentalClass_of_homotopyEquiv
    (torusManifold (0 + n)) (TopCat.of (CoreInterior y)) h
  let M : ClosedOrientedManifold.{0} (0 + n) :=
    { space := TopCat.of (CoreInterior y)
      hausdorff := inferInstanceAs (T2Space (CoreInterior y))
      compact := inferInstanceAs (CompactSpace (CoreInterior y))
      secondCountable := inferInstanceAs (SecondCountableTopology (CoreInterior y))
      charts := inferInstanceAs (ChartedSpace (Fin (0 + n) → ℝ) (CoreInterior y))
      fundamentalClass := z
      localOrientation := hz }
  have hM : IsSmoothAtlas M :=
    inferInstanceAs (IsManifold 𝓘(ℝ, Fin (0 + n) → ℝ) ∞ (CoreInterior y))
  let hh : ContinuousMap.HomotopyEquiv M.space (torusManifold (0 + n)).space := h
  have ho : OrientationPreserving (torusManifold (0 + n)) M hh := hzpush
  let Q : C(CoreInterior y, NormalGrass m K) := P.comp ⟨ev, ev.continuous⟩
  have hd : m = K + (0 + n + r) := by omega
  let D' : (x : CoreInterior y) →
      ((Fin (0 + n) → ℝ) × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ) :=
    fun x => (show ((Fin (0 + n) → ℝ) × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ) from D x.val).comp
      ((coreVal x).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ)))
  have hD'i (x) : Injective (D' x) := fun u v huv => by
    have e : (coreVal x u.1, u.2) = (coreVal x v.1, v.2) := hDi x.val huv
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (injective_coreVal x e1) e2
  have hD'c : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (0 + n) → ℝ) ∞ (CoreInterior y),
      ∀ (v : Fin (0 + n) → ℝ) (w : Fin r → ℝ), ContinuousOn (fun x => D' x
        (mfderiv 𝓘(ℝ, Fin (0 + n) → ℝ) 𝓘(ℝ, Fin (0 + n) → ℝ) φ.symm (φ x) v, w)) φ.source := by
    intro φ hφ v w
    set G : (Fin (0 + n) → ℝ) → y.manifold := fun u => (φ.symm u).val with hG
    have Gs : ContMDiffOn 𝓘(ℝ, Fin (0 + n) → ℝ) (manifoldModel (0 + n)) ∞ G φ.target :=
      ManifoldInterior.contMDiff_val.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ)
    have T := Gs.continuousOn_tangentMapWithin (mod_cast le_top) φ.open_target.uniqueMDiffOn
    let lift : CoreInterior y → TangentBundle 𝓘(ℝ, Fin (0 + n) → ℝ) (Fin (0 + n) → ℝ) :=
      fun x => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin (0 + n) → ℝ)).symm (φ x, v)
    have cl : ContinuousOn lift φ.source :=
      (tangentBundleModelSpaceHomeomorph _).symm.continuous.comp_continuousOn
        (φ.continuousOn.prodMk continuousOn_const)
    have c := T.comp cl fun x hx => φ.map_source hx
    refine (hDc.comp_continuousOn (c.prodMk (continuousOn_const (c := w)))).congr fun x hx => ?_
    have mem := φ.map_source hx
    have e1 : tangentMapWithin 𝓘(ℝ, Fin (0 + n) → ℝ) (manifoldModel (0 + n)) G φ.target (lift x) =
        tangentMap 𝓘(ℝ, Fin (0 + n) → ℝ) (manifoldModel (0 + n)) G (lift x) := by
      unfold tangentMapWithin tangentMap
      rw [mfderivWithin_of_isOpen φ.open_target (show (lift x).proj ∈ φ.target from mem)]
    have e2 : G (φ x) = x.val := by
      change (φ.symm (φ x)).val = x.val
      rw [φ.left_inv hx]
    have chain : mfderiv 𝓘(ℝ, Fin (0 + n) → ℝ) (manifoldModel (0 + n)) G (φ x) v =
        coreVal x (mfderiv 𝓘(ℝ, Fin (0 + n) → ℝ) 𝓘(ℝ, Fin (0 + n) → ℝ) φ.symm (φ x) v) := by
      have ha : MDifferentiableAt 𝓘(ℝ, Fin (0 + n) → ℝ) 𝓘(ℝ, Fin (0 + n) → ℝ) φ.symm (φ x) :=
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
          (φ.open_target.mem_nhds mem)).mdifferentiableAt (by simp)
      have hb := (ManifoldInterior.contMDiff_val (φ.symm (φ x))).mdifferentiableAt (by simp)
      have c := mfderiv_comp (φ x) hb ha
      refine (DFunLike.congr_fun c v).trans ?_
      change coreVal (φ.symm (φ x)) (mfderiv 𝓘(ℝ, Fin (0 + n) → ℝ) 𝓘(ℝ, Fin (0 + n) → ℝ)
        φ.symm (φ x) v) = _
      rw [φ.left_inv hx]
    change D x.val (coreVal x (mfderiv 𝓘(ℝ, Fin (0 + n) → ℝ) 𝓘(ℝ, Fin (0 + n) → ℝ)
        φ.symm (φ x) v), w) =
      (fun p : TangentBundle (manifoldModel (0 + n)) y.manifold × (Fin r → ℝ) =>
        D p.1.proj (p.1.2, p.2))
        (tangentMapWithin 𝓘(ℝ, Fin (0 + n) → ℝ) (manifoldModel (0 + n)) G φ.target (lift x), w)
    rw [e1, ← chain]
    change _ = D (G (φ x)) (mfderiv 𝓘(ℝ, Fin (0 + n) → ℝ) (manifoldModel (0 + n)) G (φ x) v, w)
    rw [e2]
  let π (x : CoreInterior y) : Matrix (Fin m) (Fin m) ℝ := 1 - (Q x).1
  have hπ : IsProjField (0 + n + r) π := isProjField_complement hd Q
  have hπD (x) (u) : π x *ᵥ D' x u = D' x u := by
    change (1 - (P x.val).1) *ᵥ D x.val (coreVal x u.1, u.2) = D x.val (coreVal x u.1, u.2)
    rw [sub_mulVec, one_mulVec, hP, sub_zero]
  have vQ : FrameVanishing (0 + n + r) Q := by
    intro j c hc hn a ha
    choose cs hcs hcn using fun i => exists_linearNormalizedPontryagin i
    have hc' (i) : IsLinearStableCocycle (Function.update cs j c i) := by
      by_cases hi : i = j
      · subst hi
        rwa [Function.update_self]
      · rw [Function.update_of_ne hi]
        exact hcs i
    have hn' (i) : LinearNormalizedPontryagin i (Function.update cs j c i) := by
      by_cases hi : i = j
      · subst hi
        rwa [Function.update_self]
      · rw [Function.update_of_ne hi]
        exact hcn i
    choose b hb using fun i => exists_isFrameClass (X := CoreInterior y) (d := 0 + n + r)
      (c := Function.update cs j c i) hπ
    let α (i : ℕ) : rationalCohomology (TopCat.of (Torus (0 + n))) (4 * (i + 1)) :=
      (rationalCohomologyEquivOfHomotopy (X := M.space) (Y := (torusManifold (0 + n)).space) hh
        (4 * (i + 1))).symm (b i)
    have pull (i) : rationalCohomologyMap (TopCat.ofHom hh.toFun) (4 * (i + 1)) (α i) = b i :=
      (rationalCohomologyEquivOfHomotopy (X := M.space) (Y := (torusManifold (0 + n)).space) hh
        (4 * (i + 1))).apply_symm_apply (b i)
    have zero := eq_zero_of_tangentPullback_torus M hM hh ho α (Function.update cs j c) hc' hn'
      fun i => by
        rw [pull i]
        exact isSmoothTangentPullback_of_isFrameClass (d := 0 + n) (r := r) (j := 4 * i + 3) M hM
          D' hD'c hD'i π hπ hπD (hc' i) (hb i)
    have bj : b j = 0 :=
      (pull j).symm.trans ((congrArg _ (zero j)).trans (map_zero _))
    have hbj := hb j
    rw [Function.update_self] at hbj
    rw [ha.unique hbj, bj]
  obtain ⟨Φ, hΦ, -⟩ := exists_torus_descent (Y := Torus n) (X := NormalGrass m K) (s := 0)
    (x := P₀) ⟨fun p => f p.1 p.2,
      (continuous_subtype_val.comp (f.continuous.comp continuous_fst)).eval continuous_snd⟩
    fun t u hu => (f t).2 u hu
  let q : C(CoreInterior y, Torus n × Torus 0) :=
    ⟨fun x => ((y.map x.val).2, 0), ((continuous_snd.comp (y.map.continuous.comp
      ManifoldInterior.continuous_val)).prodMk continuous_const)⟩
  have QΦ : Q.Homotopic (Φ.comp q) := by
    obtain ⟨E⟩ := H
    have e : F.comp ⟨ev, ev.continuous⟩ = Φ.comp q := by
      refine ContinuousMap.ext fun x => ?_
      change F x.val = Φ ((y.map x.val).2, 0)
      have h0 : (0 : Torus 0) = cubeTorus 0 (χ (y.map x.val).1) := Subsingleton.elim _ _
      rw [h0, hΦ, hF]
      rfl
    rw [← e]
    exact ContinuousMap.Homotopic.comp ⟨E.toHomotopy⟩ (ContinuousMap.Homotopic.refl _)
  have vq : FrameVanishing (0 + n + r) (Φ.comp q) := vQ.homotopic QΦ hd
  let q' : C(Torus n × Torus 0, CoreInterior y) :=
    h.invFun.comp ((⟨τ, τ.continuous⟩ : C(Torus n, Torus (0 + n))).comp ContinuousMap.fst)
  have qq : ((Φ.comp q).comp q').Homotopic Φ := by
    have e : (q.comp q').Homotopic (ContinuousMap.id (Torus n × Torus 0)) := by
      let back : C(Torus (0 + n), Torus n × Torus 0) :=
        ⟨fun w => (τ.symm w, 0), τ.symm.continuous.prodMk continuous_const⟩
      let into : C(Torus n × Torus 0, Torus (0 + n)) :=
        (⟨τ, τ.continuous⟩ : C(Torus n, Torus (0 + n))).comp ContinuousMap.fst
      have e1 : q.comp q' = back.comp ((h.toFun.comp h.invFun).comp into) := by
        refine ContinuousMap.ext fun p => Prod.ext ?_ (Subsingleton.elim _ _)
        change (y.map (h.invFun (τ p.1)).val).2 = τ.symm (h (h.invFun (τ p.1)))
        rw [hval, τ.symm_apply_apply]
      have e2 : back.comp ((ContinuousMap.id (Torus (0 + n))).comp into) =
          ContinuousMap.id (Torus n × Torus 0) := by
        refine ContinuousMap.ext fun p => Prod.ext ?_ (Subsingleton.elim _ _)
        exact τ.symm_apply_apply p.1
      rw [e1]
      refine Eq.subst (motive := fun G : C(Torus n × Torus 0, Torus n × Torus 0) =>
        (back.comp ((h.toFun.comp h.invFun).comp into)).Homotopic G) e2 ?_
      exact (ContinuousMap.Homotopic.refl back).comp
        (h.right_inv.comp (ContinuousMap.Homotopic.refl into))
    exact (ContinuousMap.Homotopic.refl Φ).comp e
  have vΦ : FrameVanishing (n + 0 + r) Φ := by
    have e : n + 0 + r = 0 + n + r := by omega
    rw [e]
    exact (vq.comp hd q').homotopic qq hd
  exact isOfFinOrder_cell_of_vanishing hr hm hK P₀ f Φ hΦ vΦ

end Novikov.WallSurgery.Tori
