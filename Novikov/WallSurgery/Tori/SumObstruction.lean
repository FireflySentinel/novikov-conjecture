module

public import Novikov.WallSurgery.Tori.CobordismDegree
public import Novikov.WallSurgery.Tori.Laurent.Transfer
public import Novikov.WallSurgery.Tori.InteriorSurgeryMain
public import Novikov.WallSurgery.Tori.InteriorPasteStep
public import Novikov.WallSurgery.Tori.PastedConnected
public import Novikov.WallSurgery.Tori.PastedMatrix
public import Novikov.WallSurgery.Tori.PastingCompatibleProof
public import Novikov.WallSurgery.Odd.Statements

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall (OddLGroup sumSU)
open _root_.Novikov.WallSurgery.Normal (NormalMap ProjectionBundle NormalBordant IsConnectedMap
  InteriorStep)
open _root_.Novikov.WallSurgery.Even (Cover Orientation IsOrientationChain BundleOrientation
  IsNormalFrame framingAt DegreeOneData)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem normalMap_cast_symm_cast {X : Type*} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {a b : ℕ} (e : a = b) (P : NormalMap.{0} ξ a) :
    (e.symm ▸ (e ▸ P : NormalMap.{0} ξ b) : NormalMap.{0} ξ a) = P := by
  subst e
  rfl

theorem normalMap_cast_cast_symm {X : Type*} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {a b : ℕ} (e : a = b) (P : NormalMap.{0} ξ b) :
    (e ▸ (e.symm ▸ P : NormalMap.{0} ξ a) : NormalMap.{0} ξ b) = P := by
  subst e
  rfl

theorem isConnectedMap_normalMap_cast {X : Type*} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {a b : ℕ} (e : a = b) (P : NormalMap.{0} ξ a) (j : ℕ) :
    IsConnectedMap j (e ▸ P : NormalMap.{0} ξ b).map ↔ IsConnectedMap j P.map := by
  subst e
  rfl

section Steps

variable {ξ ξ' η : ProjectionBundle (Target (k + 1) n)} {P : NormalMap.{0} ξ (k + 1 + n)}
  {P' : NormalMap.{0} ξ' (k + 1 + n)} {R : NormalMap.{0} η (k + 1 + n)}

theorem NormalPasting.exists_of_interiorSteps_left (G : NormalPasting P P' R y') {N : ℕ}
    (h : k + 1 + n = N + 1) {Pn : NormalMap.{0} ξ (N + 1)}
    (S : Relation.ReflTransGen (InteriorStep (N := N)) (h ▸ P : NormalMap.{0} ξ (N + 1)) Pn) :
    ∃ (R₁ : NormalMap.{0} η (k + 1 + n))
      (G₁ : NormalPasting (h.symm ▸ Pn : NormalMap.{0} ξ (k + 1 + n)) P' R₁ y'),
      NormalBordant (h ▸ R : NormalMap.{0} η (N + 1)) (h ▸ R₁ : NormalMap.{0} η (N + 1)) ∧
        G₁.orient = G.orient ∧ G₁.orient' = G.orient' ∧ G₁.orientR = G.orientR := by
  induction S with
  | refl =>
    have key : ∀ X : NormalMap.{0} ξ (k + 1 + n), X = P →
        ∃ (R₁ : NormalMap.{0} η (k + 1 + n)) (G₁ : NormalPasting X P' R₁ y'),
          NormalBordant (h ▸ R : NormalMap.{0} η (N + 1)) (h ▸ R₁ : NormalMap.{0} η (N + 1)) ∧
            G₁.orient = G.orient ∧ G₁.orient' = G.orient' ∧ G₁.orientR = G.orientR := by
      intro X hX
      subst hX
      exact ⟨R, G, _root_.Novikov.WallSurgery.Normal.NormalBordant.self _, rfl, rfl, rfl⟩
    exact key _ (normalMap_cast_symm_cast h P)
  | @tail Pm Pn _ hs ih =>
    obtain ⟨R₁, G₁, hb, ho, ho', hR⟩ := ih
    have S' : InteriorStep (h ▸ (h.symm ▸ Pm : NormalMap.{0} ξ (k + 1 + n)) :
        NormalMap.{0} ξ (N + 1)) Pn := by
      rw [normalMap_cast_cast_symm]
      exact hs
    obtain ⟨R₂, G₂, hb₂, e₁, e₂, e₃⟩ := G₁.exists_of_interiorStep_left h S'
    exact ⟨R₂, G₂, hb.trans hb₂, e₁.trans ho, e₂.trans ho', e₃.trans hR⟩

theorem NormalPasting.exists_of_interiorSteps_right (G : NormalPasting P P' R y') {N : ℕ}
    (h : k + 1 + n = N + 1) {Pn : NormalMap.{0} ξ' (N + 1)}
    (S : Relation.ReflTransGen (InteriorStep (N := N)) (h ▸ P' : NormalMap.{0} ξ' (N + 1)) Pn) :
    ∃ (R₁ : NormalMap.{0} η (k + 1 + n))
      (G₁ : NormalPasting P (h.symm ▸ Pn : NormalMap.{0} ξ' (k + 1 + n)) R₁ y'),
      NormalBordant (h ▸ R : NormalMap.{0} η (N + 1)) (h ▸ R₁ : NormalMap.{0} η (N + 1)) ∧
        G₁.orient = G.orient ∧ G₁.orient' = G.orient' ∧ G₁.orientR = G.orientR := by
  obtain ⟨R₁, G₁, hb, ho, ho', hR⟩ := G.symm.exists_of_interiorSteps_left h S
  exact ⟨R₁, G₁.symm, hb, ho', ho, hR⟩

end Steps

theorem exists_degreeOneData_of_normalBordant_sign {π : Type} [Group π] {Y : Type}
    [TopologicalSpace Y] {U : _root_.Novikov.WallSurgery.Even.UniversalCover π Y} {A : Set Y}
    {ξ : ProjectionBundle Y} {m : ℕ} {z : Chains ℤ U.space (m + 1)}
    (P Q : NormalMap.{0} ξ (m + 1)) (h : NormalBordant P Q)
    (d : DegreeOneData (manifoldModel (m + 1)) 1 U A P.map m (ContinuousLinearEquiv.refl ℝ _) z)
    (ε : BundleOrientation 1 U ξ)
    (hd : ∀ (x : Cover U P.map) β, IsNormalFrame ξ (P.map x.1.1) β →
      (d.orientation.sign x : ℤ) = ε.sign x.1.2 β *
        (SignType.sign (LinearMap.det (framingAt P.framing x.1.1 β)) : ℤ)) :
    ∃ d' : DegreeOneData (manifoldModel (m + 1)) 1 U A Q.map m (ContinuousLinearEquiv.refl ℝ _) z,
      ∀ (x : Cover U Q.map) β, IsNormalFrame ξ (Q.map x.1.1) β →
        (d'.orientation.sign x : ℤ) = ε.sign x.1.2 β *
          (SignType.sign (LinearMap.det (framingAt Q.framing x.1.1 β)) : ℤ) := by
  obtain ⟨c, hc, hcb, hcp⟩ :=
    _root_.Novikov.WallSurgery.Odd.exists_orientationChain_of_normalBordant P Q h d ε hd
  obtain ⟨e, he⟩ :=
    _root_.Novikov.WallSurgery.Odd.exists_boundary_homeomorph_of_normalBordant h
  obtain ⟨k, hk⟩ := d.boundary_equiv
  exact ⟨{ orientation := _root_.Novikov.WallSurgery.Odd.framingOrientation Q.framing ε
           chain := c
           isOrientationChain := hc
           boundary_chain := hcb
           push_chain := hcp
           maps_boundary := fun x hx => by
             have h' := d.maps_boundary (e ⟨x, hx⟩).2
             rwa [← he ⟨x, hx⟩] at h'
           boundary_equiv := ⟨e.toHomotopyEquiv.trans k, fun x => by
             change (k (e x) : Y) = _
             rw [hk, ← he]⟩ },
    fun x β hβ => _root_.Novikov.WallSurgery.Odd.framingSign_eq Q.framing ε x β hβ⟩

theorem Cobordism.fundamentalData_of_degreeData (c : Cobordism y y') {N M : ℕ}
    (hN : k + 1 + n = N) (hM : M = k + n) (E : (Fin (M + 1) → ℝ) ≃L[ℝ] (Fin N → ℝ))
    (hE : ∀ v (i : Fin N) (j : Fin (M + 1)), (j : ℕ) = i → E v i = v j)
    (X : NormalMap.{0} c.data.1.bundle N) (hX : HEq X c.normalMap)
    (d : DegreeOneData (manifoldModel N) (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) X.map M E (targetChain (k + 1) n M))
    (ε : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) c.data.1.bundle)
    (hε : ∀ (x : Cover (targetCover (k + 1) n) X.map) β,
      IsNormalFrame c.data.1.bundle (X.map x.1.1) β → (d.orientation.sign x : ℤ) =
        ε.sign x.1.2 β * (SignType.sign (LinearMap.det (framingAt X.framing x.1.1 β)) : ℤ)) :
    ∃ (o : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
        (targetCover (k + 1) n) c.data.2.map)
      (l : Chains ℤ (Cover (targetCover (k + 1) n) c.data.2.map) (k + n + 1)),
      (∀ (x : Cover (targetCover (k + 1) n) c.data.2.map) β,
        IsNormalFrame c.data.1.bundle (c.data.2.map x.1.1) β → (o.sign x : ℤ) =
          ε.sign x.1.2 β *
            (SignType.sign (LinearMap.det (framingAt c.data.2.framing x.1.1 β)) : ℤ)) ∧
      IsOrientationChain (manifoldModel (k + 1 + n)) o (dimensionCongr k n) l ∧
      c.IsFundamentalChain (push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map)
        (k + n + 1) l) ∧
      boundary ℤ (k + n) (push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map)
        (k + n + 1) l) ∈ supportedIn ℤ c.boundarySet (k + n) := by
  subst hN hM
  obtain rfl := eq_of_heq hX
  obtain ⟨e, he⟩ : ∃ e : DegreeOneData (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) (targetBoundary (k + 1) n : Set (Target (k + 1) n)) c.data.2.map
      (k + n) E (targetChain (k + 1) n (k + n)),
      ∀ (x : Cover (targetCover (k + 1) n) c.data.2.map) β,
        IsNormalFrame c.data.1.bundle (c.data.2.map x.1.1) β → (e.orientation.sign x : ℤ) =
          ε.sign x.1.2 β *
            (SignType.sign (LinearMap.det (framingAt c.data.2.framing x.1.1 β)) : ℤ) :=
    ⟨d, hε⟩
  have hE' : E = dimensionCongr k n :=
    ContinuousLinearEquiv.ext (funext fun v => funext fun i =>
      (hE v i (Fin.cast (Nat.add_right_comm k 1 n) i) rfl).trans rfl)
  set base := Cover.base (targetCover (k + 1) n) c.data.2.map
  have hl : IsOrientationChain (manifoldModel (k + 1 + n)) e.orientation (dimensionCongr k n)
      e.chain := by
    rw [← hE']
    exact e.isOrientationChain
  have hb : boundary ℤ (k + n) (push ℤ base (k + n + 1) e.chain) ∈
      supportedIn ℤ c.boundarySet (k + n) := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 e.boundary_chain
    have hb' := _root_.Novikov.WallSurgery.Odd.push_twistRelations_eq_zero
      (M := c.data.2.manifold) (f := base) (fun _ _ => rfl) (k + n) hb
    rw [← push_boundary]
    change push ℤ base (k + n) (boundary ℤ (k + n) e.chain) ∈ _
    rw [← hab, map_add, hb', add_zero]
    exact push_supportedIn ℤ base (fun _ hx => hx) _ ha
  have hp : push ℤ c.data.2.map (k + n + 1) (push ℤ base (k + n + 1) e.chain) -
      push ℤ (targetCover (k + 1) n).proj (k + n + 1) (targetChain (k + 1) n (k + n)) ∈
      LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (k + n + 1) := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 e.push_chain
    obtain ⟨a₁, ⟨w, rfl⟩, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
    have hb' := _root_.Novikov.WallSurgery.Odd.push_twistRelations_eq_zero
      (E := (targetCover (k + 1) n).space) (f := (targetCover (k + 1) n).proj)
      (fun g x => (targetCover (k + 1) n).proj_smul g x) (k + n + 1) hb
    have hcomm : (targetCover (k + 1) n).proj.comp
        (Cover.map (targetCover (k + 1) n) c.data.2.map) = c.data.2.map.comp base :=
      ContinuousMap.ext fun x => x.2.symm
    have h := congrArg (push ℤ (targetCover (k + 1) n).proj (k + n + 1)) hab
    rw [map_add, map_add, hb', add_zero, map_sub, push_comp, hcomm, ← push_comp,
      push_boundary] at h
    refine Submodule.mem_sup.2 ⟨_, ⟨_, rfl⟩, _, ?_, h⟩
    exact push_supportedIn ℤ (targetCover (k + 1) n).proj (fun _ hx => hx) _ ha₂
  exact ⟨e.orientation, e.chain, he, hl, ⟨e.orientation, e.chain, ⟨ε, he⟩, hl, rfl, hb, hp⟩, hb⟩

theorem Cobordism.Pasting.hasObstruction_add_of_glued (h : 5 ≤ k + n) {c : Cobordism y y'}
    {c' : Cobordism y' y''} {d : Cobordism y y''} {m : c.Marking} {m' : c'.Marking}
    {md : d.Marking} (P : Cobordism.Pasting m m' md)
    {θ θ' : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ)
    (hc' : c'.HasObstruction θ') : d.HasObstruction (θ + θ') := by
  obtain ⟨j, h₁, h₂, a, ⟨P₀, hP₀, Q, hPQ, hQ⟩, rfl⟩ := hc
  obtain ⟨j', h₁', h₂', a', ⟨P₀', hP₀', Q', hPQ', hQ'⟩, rfl⟩ := hc'
  obtain rfl : j = j' := by omega
  have hX := isPoincarePair_targetChain (j := k + 1) (n := n) (N := 2 * j) (by omega) (by omega)
  have hM : 2 * j = k + n := by omega
  have hE : ∀ (v : Fin (2 * j + 1) → ℝ) (i l : Fin (2 * j + 1)), (l : ℕ) = i →
      ContinuousLinearEquiv.refl ℝ (Fin (2 * j + 1) → ℝ) v i = v l :=
    fun v _ _ hij => congrArg v (Fin.ext hij.symm)
  obtain ⟨ec, ε, hε⟩ := c.exists_degreeOneData h h₁
  obtain ⟨ec', ε', hε'⟩ := c'.exists_degreeOneData h h₁
  obtain ⟨ed, εd, hεd⟩ := d.exists_degreeOneData h h₁
  obtain ⟨o, l, ho, hl, hz, hb⟩ := c.fundamentalData_of_degreeData h₁ hM _ hE _ (eqRec_heq _ _)
    ec ε hε
  obtain ⟨o', l', ho', hl', hz', hb'⟩ := c'.fundamentalData_of_degreeData h₁ hM _ hE _
    (eqRec_heq _ _) ec' ε' hε'
  obtain ⟨od, ld, hod, hld, hzd, hbd⟩ := d.fundamentalData_of_degreeData h₁ hM _ hE _
    (eqRec_heq _ _) ed εd hεd
  obtain ⟨hcomp, hcomp'⟩ := P.isShiftCompatible_of_fundamentalData h ho ho' hod hl hl' hld hz hz'
    hzd hb hb' hbd
  obtain ⟨G, hGε, hGε', hGεd⟩ := P.exists_normalPasting hcomp hcomp'
  obtain ⟨P₁, hchain, hconn⟩ := c.exists_interiorSteps_isConnectedMap h₁
  obtain ⟨P₁', hchain', hconn'⟩ := c'.exists_interiorSteps_isConnectedMap h₁
  obtain ⟨R₁, G₁, hbR₁, e₁, e₁', e₁d⟩ := G.exists_of_interiorSteps_left h₁ hchain
  obtain ⟨R₂, G₂, hbR₂, e₂, e₂', e₂d⟩ := G₁.exists_of_interiorSteps_right h₁ hchain'
  have hbc := _root_.Novikov.WallSurgery.Normal.normalBordant_of_interiorSteps hchain
  have hbc' := _root_.Novikov.WallSurgery.Normal.normalBordant_of_interiorSteps hchain'
  have hbd₂ := hbR₁.trans hbR₂
  obtain ⟨d₁, hd₁⟩ := exists_degreeOneData_of_normalBordant_sign _ _ hbc ec ε hε
  obtain ⟨d₁', hd₁'⟩ := exists_degreeOneData_of_normalBordant_sign _ _ hbc' ec' ε' hε'
  obtain ⟨dR, hdR⟩ := exists_degreeOneData_of_normalBordant_sign _ _ hbd₂ ed εd hεd
  let Q₁ : Odd.DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) c.data.1.bundle j
      (targetChain (k + 1) n (2 * j)) :=
    { toNormalMap := P₁, degreeOne := d₁, isFramingOrientation := ⟨ε, hd₁⟩ }
  let Q₁' : Odd.DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) c'.data.1.bundle j
      (targetChain (k + 1) n (2 * j)) :=
    { toNormalMap := P₁', degreeOne := d₁', isFramingOrientation := ⟨ε', hd₁'⟩ }
  let Qd : Odd.DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) d.data.1.bundle j
      (targetChain (k + 1) n (2 * j)) :=
    { toNormalMap := h₁ ▸ R₂, degreeOne := dR, isFramingOrientation := ⟨εd, hdR⟩ }
  obtain ⟨b, hb₁⟩ := Odd.exists_hasInvariant (k := j) (by omega) hX Q₁ hconn
  obtain ⟨b', hb₁'⟩ := Odd.exists_hasInvariant (k := j) (by omega) hX Q₁' hconn'
  have eb : a = b := Odd.hasInvariant_eq_of_normalBordant (k := j) (by omega) hX Q Q₁
    ((_root_.Novikov.WallSurgery.Normal.NormalBordant.symm (hP₀ ▸ hPQ)).trans hbc) hQ hb₁
  have eb' : a' = b' := Odd.hasInvariant_eq_of_normalBordant (k := j) (by omega) hX Q' Q₁'
    ((_root_.Novikov.WallSurgery.Normal.NormalBordant.symm (hP₀' ▸ hPQ')).trans hbc') hQ' hb₁'
  obtain ⟨-, r, s, hs, hbs⟩ := hb₁
  obtain ⟨-, r', s', hs', hbs'⟩ := hb₁'
  have hm : Qd.HasMatrix (sumSU s s') := by
    refine NormalPasting.hasMatrix_sum h h₁ G₂ Q₁ Q₁' Qd
      (normalMap_cast_cast_symm h₁ P₁).symm (normalMap_cast_cast_symm h₁ P₁').symm rfl
      ?_ ?_ ?_ s s' hs hs'
    · rw [e₂, e₁, hGε]
      exact hd₁
    · rw [e₂', e₁', hGε']
      exact hd₁'
    · rw [e₂d, e₁d, hGεd]
      exact hdR
  have hcd : IsConnectedMap j Qd.map :=
    (isConnectedMap_normalMap_cast h₁ R₂ j).2 (G₂.isConnectedMap
      ((isConnectedMap_normalMap_cast h₁.symm P₁ j).2 hconn)
      ((isConnectedMap_normalMap_cast h₁.symm P₁' j).2 hconn'))
  refine ⟨j, h₁, h₂, a + a',
    ⟨{ toNormalMap := h₁ ▸ d.normalMap, degreeOne := ed, isFramingOrientation := ⟨εd, hεd⟩ }, rfl,
      Qd, hbd₂, hcd, r + r', sumSU s s', hm, ?_⟩, (map_add _ _ _).symm⟩
  rw [eb, eb', hbs, hbs', OddLGroup.mk_sumSU]

end Novikov.WallSurgery.Tori
