module

public import Novikov.HomotopySphere.OddSurgery.Connectivity
public import Novikov.HomotopySphere.OddSurgery.Lemma56
public import Novikov.HomotopySphere.OddSurgery.Representation.Embedding
public import Novikov.HomotopySphere.OddSurgery.Linking.Twist
public import Novikov.HomotopySphere.EvenSurgery.Closing.Surgery
public import Novikov.HomotopySphere.EvenSurgery.SphereMaps
public import Novikov.WallSurgery.Normal.ImmersionClass
public import Novikov.WallSurgery.Normal.CanSurger

@[expose] public section

noncomputable section

open Set Function Metric Topology AddSubgroup OAI.Topology.SingularHomology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

universe u

open SmoothCobordism (closedModel cobordismModel CompactManifold SurgeryTube Surgery
  HandleSphere RelativeCobordism)
open WallSurgery.Normal (NormalMap SphereDatum InImmersionClass SurgeryTrace ProjectionBundle
  StableFraming)

theorem exists_framedSurgery_of_homologyClass {k : ℕ} (hk : 2 ≤ k)
    (M : OrientedHomotopySphere.{u} (2 * k)) (V : Filling k M.toCompactManifold)
    (h : IsConnectedBelow k V.total) (x : V.homology) :
    ∃ (T : SurgeryTube V.total (k + 1) k) (g : Homology ℤ (HandleSphere (k + 1)) k),
      zmultiples g = ⊤ ∧ homologyHom (coreMap T) k g = homologyEquiv V.total k x ∧
      ∀ a b : ℕ, ∃ (W : CompactManifold.{u} (manifoldModel (2 * k + 1)))
        (s : Surgery (twistTube T a b) W), IsParallelizable W ∧
        ∃ (B : CompactManifold.{u} (closedModel (2 * k)))
          (c : RelativeCobordism V.total W B) (_ : SurgeryTrace (twistTube T a b) s c)
          (η : ProjectionBundle c.total) (n : ℕ), η.amb = 0 ∧ η.rank = 0 ∧
            Nonempty (StableFraming (cobordismModel (2 * k + 1)) η n) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := h.1
  have : SimplyConnectedSpace V.total :=
    EvenSurgery.simplyConnectedSpace_of_subsingleton_pi (h.2 1 one_pos (by omega))
  have hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ V.total i) := fun i h0 hi => by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact EvenSurgery.subsingleton_homology_of_homotopyGroup (j + 1) h.2 m hi
  obtain ⟨g, w, hw, hg⟩ := EvenSurgery.exists_sphere_map j (by omega) (X := V.total) hH
    (homologyEquiv V.total (j + 1) x)
  let η := EvenSurgery.Closing.nullBundle PUnit.{u + 1}
  let c : C(V.total, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit
  obtain ⟨F⟩ := EvenSurgery.Closing.exists_stableFraming_of_isParallelizable (n := 2 * (j + 1))
    V.total V.isParallelizable (η.pullback c) rfl rfl
  let P : NormalMap.{u} η (2 * (j + 1) + 1) := ⟨V.total, c, 0, F⟩
  let α : SphereDatum P.map (j + 1 + 1) :=
    ⟨g, ContinuousMap.const _ PUnit.unit, fun _ => rfl⟩
  obtain ⟨f, hf, hclass⟩ := WallSurgery.Normal.exists_immersionClass (k := 2 * (j + 1))
    (q := j + 1 + 1) (m := j + 1) P (by omega) (by omega) α
  obtain ⟨T, hT⟩ := Representation.exists_surgeryTube_regularHomotopic (k := j + 1)
    (V := V.total) f hf.1
  have hTα : InImmersionClass P.framing α T.toFun :=
    (hclass _).2 ⟨T.isSmoothOpenEmbedding.isLocalDiffeomorph, Or.inl hT⟩
  obtain ⟨-, β, hαβ, hβ, hframe⟩ := hTα
  obtain ⟨S, -, h0, h1, -⟩ := id hαβ
  have hcore : g.Homotopic (coreMap T) :=
    ⟨{ toContinuousMap := S, map_zero_left := h0,
       map_one_left := fun z => (h1 z).trans (hβ z) }⟩
  have e : homologyHom g (j + 1) = homologyHom (coreMap T) (j + 1) :=
    Homology.map_eq_of_homotopic ℤ hcore (j + 1)
  refine ⟨T, w, hw, (LinearMap.congr_fun e w).symm.trans hg, fun a b => ?_⟩
  have htw : InImmersionClass P.framing α (twistTube T a b).toFun :=
    ⟨(twistTube T a b).isSmoothOpenEmbedding.isLocalDiffeomorph, β, hαβ,
      fun z => (hβ z).trans (twistTube_zero T a b z).symm,
      framingExtends_twist P.framing T.toFun T.isSmoothOpenEmbedding.isLocalDiffeomorph
        β.disc hframe a b⟩
  obtain ⟨P', B, s, cob, τ, G, -⟩ :=
    (WallSurgery.Normal.canSurger_iff_inImmersionClass P α (twistTube T a b)).2 htw
  refine ⟨P'.manifold, s, ?_, B, cob, τ, η.pullback G.map, G.stab, rfl, rfl, ⟨G.framing⟩⟩
  obtain ⟨β', -⟩ := exists_boundaryParametrization V.boundary s
  have : ConnectedSpace P'.manifold := by
    have := (isConnectedBelow_of_surgery hk h s).1
    infer_instance
  have : Nonempty M.toCompactManifold := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  exact EvenSurgery.Closing.isParallelizable_of_stableFraming (n := 2 * (j + 1)) (by omega) β'
    (η.pullback P'.map) rfl rfl P'.framing

theorem exists_surgery_of_homologyClass {k : ℕ} (hk : 2 ≤ k)
    (M : OrientedHomotopySphere.{u} (2 * k)) (V : Filling k M.toCompactManifold)
    (h : IsConnectedBelow k V.total) (x : V.homology) :
    ∃ (T : SurgeryTube V.total (k + 1) k) (W : CompactManifold.{u} (manifoldModel (2 * k + 1)))
      (_ : Surgery T W), IsParallelizable W ∧ coreClasses T = zmultiples x := by
  obtain ⟨T, g, hg, hx, hs⟩ := exists_framedSurgery_of_homologyClass hk M V h x
  obtain ⟨W, s, hpar, -⟩ := hs 0 0
  refine ⟨twistTube T 0 0, W, s, hpar, ?_⟩
  have e : coreMap (twistTube T 0 0) = coreMap T :=
    ContinuousMap.ext fun z => twistTube_zero T 0 0 z
  have hr : (homologyHom (coreMap T) k).toAddMonoidHom.range =
      (zmultiples x).map (homologyEquiv V.total k).toAddEquiv.toAddMonoidHom := by
    rw [AddMonoidHom.map_zmultiples, AddMonoidHom.range_eq_map, ← hg,
      AddMonoidHom.map_zmultiples]
    exact congrArg zmultiples hx
  change sphereClasses k (coreMap (twistTube T 0 0)) = _
  rw [e]
  exact AddSubgroup.map_injective (homologyEquiv V.total k).injective
    ((sphereClasses_map (coreMap T)).trans hr)

end Novikov.HomotopySphere.OddSurgery
