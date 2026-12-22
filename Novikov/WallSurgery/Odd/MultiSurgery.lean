module

public import Novikov.WallSurgery.Normal.Complete
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Realization.Reverse

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere openUnitBall)

universe u v

section Block

def snocBlock (s j : ℕ) : ((Fin (s + 1) → ℝ) × (Fin j → ℝ)) ≃L[ℝ] (Fin (s + j + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.snoc (α := fun _ => ℝ) (appendStab s j (Fin.init p.1, p.2))
        (p.1 (Fin.last s))
      map_add' := fun p p' => by
        funext i
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
          have h : Fin.init (p + p').1 = Fin.init p.1 + Fin.init p'.1 := rfl
          simp only [Fin.snoc_castSucc, Pi.add_apply, h, Prod.snd_add]
          rw [show (Fin.init p.1 + Fin.init p'.1, p.2 + p'.2) =
            (Fin.init p.1, p.2) + (Fin.init p'.1, p'.2) from rfl, map_add, Pi.add_apply]
      map_smul' := fun c p => by
        funext i
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
          have h : Fin.init (c • p).1 = c • Fin.init p.1 := rfl
          simp only [Fin.snoc_castSucc, Pi.smul_apply, h, Prod.smul_snd, RingHom.id_apply]
          rw [show (c • Fin.init p.1, c • p.2) = c • (Fin.init p.1, p.2) from rfl, map_smul,
            Pi.smul_apply]
      invFun := fun d =>
        (Fin.snoc (α := fun _ => ℝ) ((appendStab s j).symm (Fin.init d)).1 (d (Fin.last _)),
          ((appendStab s j).symm (Fin.init d)).2)
      left_inv := fun p => by
        refine Prod.ext ?_ ?_
        · simp only [Fin.init_snoc, ContinuousLinearEquiv.symm_apply_apply, Fin.snoc_last]
          exact Fin.snoc_init_self p.1
        · simp only [Fin.init_snoc, ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun d => by
        simp only [Fin.init_snoc, Fin.snoc_last, Prod.mk.eta,
          ContinuousLinearEquiv.apply_symm_apply]
        exact Fin.snoc_init_self d }

theorem snocBlock_snoc (s j : ℕ) (a : Fin s → ℝ) (r : ℝ) (b : Fin j → ℝ) :
    snocBlock s j (Fin.snoc (α := fun _ => ℝ) a r, b) =
      Fin.snoc (α := fun _ => ℝ) (appendStab s j (a, b)) r := by
  change Fin.snoc (α := fun _ => ℝ) (appendStab s j (Fin.init (Fin.snoc (α := fun _ => ℝ) a r), b))
    (Fin.snoc (α := fun _ => ℝ) a r (Fin.last s)) = _
  rw [Fin.init_snoc, Fin.snoc_last]

def regroupStab (s j i : ℕ) (A : Type*) [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A] [FiniteDimensional ℝ A]
    (B : Type*) [AddCommGroup B] [Module ℝ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [ContinuousSMul ℝ B] [T2Space B] [FiniteDimensional ℝ B] :
    (A × B × (Fin (s + j + i) → ℝ)) ≃L[ℝ] ((A × B × (Fin (s + i) → ℝ)) × (Fin j → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p =>
        ((p.1, p.2.1, appendStab s i
          (((appendStab s j).symm ((appendStab (s + j) i).symm p.2.2).1).1,
            ((appendStab (s + j) i).symm p.2.2).2)),
          ((appendStab s j).symm ((appendStab (s + j) i).symm p.2.2).1).2)
      map_add' := fun p p' => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
        exact Prod.ext (Prod.ext rfl (Prod.ext rfl (map_add (appendStab s i) (_, _) (_, _)))) rfl
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk, RingHom.id_apply]
        exact Prod.ext (Prod.ext rfl (Prod.ext rfl (map_smul (appendStab s i) c (_, _)))) rfl
      invFun := fun p => (p.1.1, p.1.2.1, appendStab (s + j) i
        (appendStab s j (((appendStab s i).symm p.1.2.2).1, p.2),
          ((appendStab s i).symm p.1.2.2).2))
      left_inv := fun p => by
        simp only [ContinuousLinearEquiv.symm_apply_apply, Prod.mk.eta,
          ContinuousLinearEquiv.apply_symm_apply]
      right_inv := fun p => by
        simp only [ContinuousLinearEquiv.symm_apply_apply, Prod.mk.eta,
          ContinuousLinearEquiv.apply_symm_apply] }

def insertStabBlock (s j i : ℕ) (A : Type*) [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] [T2Space A] [FiniteDimensional ℝ A]
    (B : Type*) [AddCommGroup B] [Module ℝ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [ContinuousSMul ℝ B] [T2Space B] [FiniteDimensional ℝ B] :
    ((A × B × (Fin (s + 1 + i) → ℝ)) × (Fin j → ℝ)) ≃L[ℝ] (A × B × (Fin (s + j + 1 + i) → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1.1, p.1.2.1, appendStab (s + j + 1) i
        (snocBlock s j (((appendStab (s + 1) i).symm p.1.2.2).1, p.2),
          ((appendStab (s + 1) i).symm p.1.2.2).2))
      map_add' := fun p p' => by
        have h : (((appendStab (s + 1) i).symm (p.1.2.2 + p'.1.2.2)).1, p.2 + p'.2) =
            (((appendStab (s + 1) i).symm p.1.2.2).1, p.2) +
              (((appendStab (s + 1) i).symm p'.1.2.2).1, p'.2) := by
          rw [map_add]
          rfl
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change appendStab (s + j + 1) i (snocBlock s j
          (((appendStab (s + 1) i).symm (p.1.2.2 + p'.1.2.2)).1, p.2 + p'.2),
          ((appendStab (s + 1) i).symm (p.1.2.2 + p'.1.2.2)).2) =
          appendStab (s + j + 1) i _ + appendStab (s + j + 1) i _
        rw [h, map_add, ← map_add (appendStab (s + j + 1) i), Prod.mk_add_mk, map_add]
        rfl
      map_smul' := fun c p => by
        have h : (((appendStab (s + 1) i).symm (c • p.1.2.2)).1, c • p.2) =
            c • (((appendStab (s + 1) i).symm p.1.2.2).1, p.2) := by
          rw [map_smul]
          rfl
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change appendStab (s + j + 1) i (snocBlock s j
          (((appendStab (s + 1) i).symm (c • p.1.2.2)).1, c • p.2),
          ((appendStab (s + 1) i).symm (c • p.1.2.2)).2) = c • appendStab (s + j + 1) i _
        rw [h, map_smul, ← map_smul (appendStab (s + j + 1) i), Prod.smul_mk, map_smul]
        rfl
      invFun := fun p => ((p.1, p.2.1, appendStab (s + 1) i
        (((snocBlock s j).symm ((appendStab (s + j + 1) i).symm p.2.2).1).1,
          ((appendStab (s + j + 1) i).symm p.2.2).2)),
        ((snocBlock s j).symm ((appendStab (s + j + 1) i).symm p.2.2).1).2)
      left_inv := fun p => by
        simp only [ContinuousLinearEquiv.symm_apply_apply, Prod.mk.eta,
          ContinuousLinearEquiv.apply_symm_apply]
      right_inv := fun p => by
        simp only [ContinuousLinearEquiv.symm_apply_apply, Prod.mk.eta,
          ContinuousLinearEquiv.apply_symm_apply] }

end Block

section Transfer

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {n q m s j : ℕ}
  {V V' : CompactManifold.{u} (manifoldModel n)} {φ : C(V, X)} {φ' : C(V', X)}

theorem FramingExtends.transfer {F : StableFraming (manifoldModel n) (ξ.pullback φ) s}
    {F' : StableFraming (manifoldModel n) (ξ.pullback φ') (s + j)}
    {f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V}
    {f' : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V'}
    {g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X)}
    (L : (Fin j → ℝ) ≃L[ℝ] (Fin j → ℝ))
    (H : ∀ (z : HandleSphere q)
      (u : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))
      (w : Fin ξ.amb → ℝ) (c₁ : Fin s → ℝ) (c₂ : Fin j → ℝ),
      F'.toFun (f' (z, 0)) (mfderiv (tubeModel q m) (manifoldModel n) f' (z, 0) u, w,
          appendStab s j (c₁, c₂)) =
        ((F.toFun (f (z, 0)) (mfderiv (tubeModel q m) (manifoldModel n) f (z, 0) u, w, c₁)).1,
          (F.toFun (f (z, 0)) (mfderiv (tubeModel q m) (manifoldModel n) f (z, 0) u, w, c₁)).2.1,
          appendStab s j ((F.toFun (f (z, 0))
            (mfderiv (tubeModel q m) (manifoldModel n) f (z, 0) u, w, c₁)).2.2, L c₂)))
    (h : FramingExtends F f g) : FramingExtends F' f' g := by
  obtain ⟨i, Φ, hΦc, hΦp, hΦb, hΦd⟩ := h
  set A := regroupStab s j i (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
    (Fin ξ.amb → ℝ) with hA
  set B := insertStabBlock s j i (Fin n → ℝ) (Fin ξ.rank → ℝ) with hB
  refine ⟨i, fun x => B.toContinuousLinearMap.comp
    (((Φ x).prodMap L.toContinuousLinearMap).comp A.toContinuousLinearMap), ?_, ?_, ?_, ?_⟩
  · refine continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const)
    exact (ContinuousLinearMap.prodMapL ℝ
      ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin (s + i) → ℝ))
      ((Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + i) → ℝ)) (Fin j → ℝ)
      (Fin j → ℝ)).continuous.comp (hΦc.prodMk continuous_const)
  · intro x a w c
    refine congrArg B (Prod.ext ?_ rfl)
    exact hΦp x a w _
  · intro x
    refine ⟨fun _ _ => mem_univ _, fun a ha b hb e => ?_, fun y _ => ?_⟩
    · have e' := B.injective e
      refine A.injective (Prod.ext ((hΦb x).injOn ha hb (congrArg Prod.fst e')) ?_)
      exact L.injective (congrArg Prod.snd e')
    · obtain ⟨a, ha, e⟩ := (hΦb x).surjOn (mem_univ (B.symm y).1)
      refine ⟨A.symm (a, L.symm (B.symm y).2), ?_, ?_⟩
      · have h : A (A.symm (a, L.symm (B.symm y).2)) = (a, L.symm (B.symm y).2) :=
          A.apply_symm_apply _
        have h₁ := congrArg (fun p => p.1.2.1) h
        change (A.symm (a, L.symm (B.symm y).2)).2.1 = a.2.1 at h₁
        change ξ.proj (g x) (A.symm (a, L.symm (B.symm y).2)).2.1 =
          (A.symm (a, L.symm (B.symm y).2)).2.1
        rw [h₁]
        exact ha
      · change B ((Φ x) (A (A.symm (a, L.symm (B.symm y).2))).1,
          L (A (A.symm (a, L.symm (B.symm y).2))).2) = y
        rw [A.apply_symm_apply, e, L.apply_symm_apply, Prod.mk.eta, B.apply_symm_apply]
  · intro z v r e w c y
    set c₀ := ((appendStab (s + j) i).symm c).1 with hc₀
    set c₃ := ((appendStab (s + j) i).symm c).2 with hc₃
    set c₁ := ((appendStab s j).symm c₀).1 with hc₁
    set c₂ := ((appendStab s j).symm c₀).2 with hc₂
    have e₀ : (fun l => c (Fin.castAdd i l)) = appendStab s j (c₁, c₂) := by
      rw [hc₁, hc₂, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply, hc₀,
        appendStab_symm_apply]
      rfl
    have e₃ : (fun l => c (Fin.natAdd (s + j) l)) = c₃ := by
      rw [hc₃, appendStab_symm_apply]
      rfl
    have e₁ : (fun l => appendStab s i (c₁, c₃) (Fin.castAdd i l)) = c₁ := funext fun l => by
      rw [appendStab_apply, Fin.append_left]
    have e₂ : (fun l => appendStab s i (c₁, c₃) (Fin.natAdd s l)) = c₃ := funext fun l => by
      rw [appendStab_apply, Fin.append_right]
    have h₀ := hΦd z v r e w (appendStab s i (c₁, c₃))
    rw [e₁, e₂] at h₀
    have h₁ := H z (v, e) w c₁ c₂
    rw [← e₀] at h₁
    have hy : y = _ := h₁
    change B ((Φ (sphereToBall z)) (_, w, appendStab s i (c₁, c₃)), L c₂) = _
    rw [h₀, hy, e₃]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change appendStab (s + j + 1) i (snocBlock s j
      (((appendStab (s + 1) i).symm (appendStab (s + 1) i (_, c₃))).1, L c₂),
      ((appendStab (s + 1) i).symm (appendStab (s + 1) i (_, c₃))).2) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    dsimp only
    rw [snocBlock_snoc]

end Transfer

section Trace

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {n q m : ℕ}

def surgeryOldMap {V V' : CompactManifold.{u} (manifoldModel n)} {T : SurgeryTube V q m}
    (s : Surgery T V') : C(T.complement, V') :=
  ⟨s.old, s.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩

theorem homotopic_surgeryOldMap {P P' : NormalMap.{u} ξ (n + 1)}
    {B : CompactManifold.{u} (closedModel n)} {c : RelativeCobordism P.manifold P'.manifold B}
    {T : SurgeryTube P.manifold q m} {s : Surgery T P'.manifold} (τ : SurgeryTrace T s c)
    (G : NormalBordism P P' c) :
    (P'.map.comp (surgeryOldMap s)).Homotopic
      (P.map.comp ⟨Subtype.val, continuous_subtype_val⟩) := by
  have hmem : ∀ (a : T.complement) (t : unitInterval),
      (show (cylinder P.manifold).carrier from ((a.1 : P.manifold.carrier), t)) ∈
        τ.tube.complement := by
    intro a t
    rcases lt_or_eq_of_le t.2.2 with ht | ht
    · exact τ.mem_complement _ _ ht
    have h1 : t = 1 := Subtype.ext ht
    subst h1
    rintro ⟨z, hz⟩
    change τ.tube.toFun (z, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) = _ at hz
    rw [τ.tube_apply] at hz
    exact a.2 ⟨z, congrArg Prod.fst hz⟩
  have hold : Continuous τ.handle.old :=
    τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => G.map (τ.handle.old ⟨_, hmem p.2 p.1⟩)
    continuous_toFun := G.map.continuous.comp (hold.comp (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst) _))
    map_zero_left := fun a => ?_
    map_one_left := fun a => ?_ }⟩
  · change G.map (τ.handle.old ⟨_, hmem a 0⟩) = P.map a.1
    rw [← τ.lower_eq a.1 (hmem a 0), G.map_lower]
  · change G.map (τ.handle.old ⟨_, hmem a 1⟩) = P'.map (s.old a)
    rw [← τ.upper_old a (hmem a 1), G.map_upper]

end Trace

section Multi

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {n q m : ℕ}

theorem SphereDatum.homotopic_self {M : Type u} [TopologicalSpace M] {φ : C(M, X)}
    (α : SphereDatum φ q) : α.Homotopic α :=
  ⟨α.sphere.comp ⟨Prod.snd, continuous_snd⟩, α.disc.comp ⟨Prod.snd, continuous_snd⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ z => α.disc_sphere z⟩

theorem isClosed_iUnion_core {ι : Type*} [Finite ι] {V : CompactManifold.{u} (manifoldModel n)}
    (T : ι → SurgeryTube V q m) : IsClosed (⋃ i, (T i).core) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range
    ((T i).isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed

theorem exists_multiSurgery {r : ℕ} (P : NormalMap.{u} ξ (n + 1)) (hrefl : NormalBordant P P)
    (T : Fin r → SurgeryTube P.manifold q m)
    (hd : Pairwise fun i j => Disjoint (range (T i).toFun) (range (T j).toFun))
    (hF : ∀ i, ∃ β : SphereDatum P.map q, (∀ z, β.sphere z = (T i).toFun (z, 0)) ∧
      FramingExtends P.framing (T i).toFun β.disc) :
    ∃ P' : NormalMap.{u} ξ (n + 1), NormalBordant P P' ∧
      ∃ (old : C(↥(⋃ i, (T i).core)ᶜ, P'.manifold))
        (new : Fin r → openUnitBall q × HandleSphere (m + 1) → P'.manifold),
        IsOpenEmbedding old ∧ (∀ i, IsOpenEmbedding (new i)) ∧
        (Pairwise fun i j => Disjoint (range (new i)) (range (new j))) ∧
        range old ∪ ⋃ i, range (new i) = univ ∧
        (∀ a i x (y : HandleSphere (m + 1)), old a = new i (x, y) ↔
          (x : EuclideanSpace ℝ (Fin q)) ≠ 0 ∧ ∃ s : HandleSphere q,
            (x : EuclideanSpace ℝ (Fin q)) =
                ‖(x : EuclideanSpace ℝ (Fin q))‖ • (s : EuclideanSpace ℝ (Fin q)) ∧
              a.1 = (T i).toFun (s, ‖(x : EuclideanSpace ℝ (Fin q))‖ •
                (y : EuclideanSpace ℝ (Fin (m + 1))))) ∧
        (P'.map.comp old).Homotopic (P.map.comp ⟨Subtype.val, continuous_subtype_val⟩) := by
  induction r generalizing P with
  | zero =>
    refine ⟨P, hrefl, ⟨Subtype.val, continuous_subtype_val⟩, fun i => i.elim0,
      (isClosed_iUnion_core T).isOpen_compl.isOpenEmbedding_subtypeVal, fun i => i.elim0,
      fun i => i.elim0, ?_, fun _ i => i.elim0, ContinuousMap.Homotopic.refl _⟩
    refine eq_univ_of_forall fun a => Or.inl ⟨⟨a, fun h => ?_⟩, rfl⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 h
    exact i.elim0
  | succ r ih =>
    obtain ⟨β₀, hβ₀, hF₀⟩ := hF 0
    have hI : InImmersionClass P.framing β₀ (T 0).toFun :=
      ⟨(T 0).isSmoothOpenEmbedding.isLocalDiffeomorph, β₀, β₀.homotopic_self, hβ₀, hF₀⟩
    obtain ⟨j, V', φ', F', B, s, c, τ, G, -, L, -, -, -, hfar⟩ :=
      exists_surgery_of_inImmersionClass (k := n) P β₀ (T 0) hI
    set P₁ : NormalMap.{u} ξ (n + 1) := ⟨V', φ', P.stab + j, F'⟩ with hP₁
    have hb₁ : NormalBordant P P₁ := ⟨B, c, ⟨G⟩⟩
    have hdis : ∀ (i : Fin r) (p p'), (T i.succ).toFun p ≠ (T 0).toFun p' := fun i p p' e =>
      disjoint_left.1 (hd (Fin.succ_ne_zero i)) (mem_range_self p) ⟨p', e.symm⟩
    have hmem : ∀ (i : Fin r) p, (T i.succ).toFun p ∈ (T 0).complement := fun i p ⟨z, e⟩ =>
      hdis i p _ e.symm
    have hfar' : ∀ (i : Fin r) p, (T i.succ).toFun p ∉ range (T 0).toFun := fun i p ⟨p', e⟩ =>
      hdis i p p' e.symm
    have hcod : ∀ (i : Fin r), IsLocalDiffeomorph (tubeModel q m) (manifoldModel (n + 1)) ∞
        (fun p => (⟨(T i.succ).toFun p, hmem i p⟩ : (T 0).complement)) := fun i p =>
      isLocalDiffeomorphAt_codRestrict ((T i.succ).isSmoothOpenEmbedding.isLocalDiffeomorph p) _ _
    have hcodo : ∀ (i : Fin r), IsOpenEmbedding
        (fun p => (⟨(T i.succ).toFun p, hmem i p⟩ : (T 0).complement)) := fun i =>
      ((T 0).complement.isOpen.isOpenEmbedding_subtypeVal.of_comp_iff _).1
        (T i.succ).isSmoothOpenEmbedding.isOpenEmbedding
    let T₁ : Fin r → SurgeryTube P₁.manifold q m := fun i =>
      { dim_eq := (T 0).dim_eq
        toFun := fun p => s.old ⟨(T i.succ).toFun p, hmem i p⟩
        isSmoothOpenEmbedding :=
          ⟨s.old_isSmoothOpenEmbedding.isOpenEmbedding.comp (hcodo i), fun p =>
            IsLocalDiffeomorphAt.comp (hf := hcod i p)
              (hg := s.old_isSmoothOpenEmbedding.isLocalDiffeomorph _)⟩ }
    have hsinj : Injective s.old := s.old_isSmoothOpenEmbedding.isOpenEmbedding.injective
    have hd₁ : Pairwise fun i j => Disjoint (range (T₁ i).toFun) (range (T₁ j).toFun) := by
      intro i i' hi
      refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨p', e⟩
      have h := congrArg Subtype.val (hsinj e)
      exact disjoint_left.1 (hd (fun h' => hi (Fin.succ_injective _ h'))) (mem_range_self p)
        ⟨p', h⟩
    have hF₁ : ∀ i, ∃ β : SphereDatum P₁.map q, (∀ z, β.sphere z = (T₁ i).toFun (z, 0)) ∧
        FramingExtends P₁.framing (T₁ i).toFun β.disc := by
      intro i
      obtain ⟨β, hβ, hFi⟩ := hF i.succ
      refine ⟨{ sphere := ⟨fun z => (T₁ i).toFun (z, 0),
                  (T₁ i).isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
                    (continuous_id.prodMk continuous_const)⟩
                disc := β.disc
                disc_sphere := fun z => ?_ }, fun _ => rfl, ?_⟩
      · rw [β.disc_sphere z, hβ z]
        exact (hfar ⟨_, hmem i (z, 0)⟩ (hfar' i (z, 0))).1.symm
      refine FramingExtends.transfer (F := P.framing) (f := (T i.succ).toFun) L
        (fun z u w c₁ c₂ => ?_) hFi
      have hval : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (Subtype.val : (T 0).complement → P.manifold.carrier) := contMDiff_subtype_val
      have hc := mfderiv_comp (I := tubeModel q m) (I' := manifoldModel (n + 1))
        (I'' := manifoldModel (n + 1)) (z, (0 : EuclideanSpace ℝ (Fin (m + 1))))
        (g := (Subtype.val : (T 0).complement → P.manifold.carrier))
        (f := fun p => (⟨(T i.succ).toFun p, hmem i p⟩ : (T 0).complement))
        (hval.contMDiffAt.mdifferentiableAt (by simp))
        ((hcod i _).contMDiffAt.mdifferentiableAt (by simp))
      have hc' := mfderiv_comp (I := tubeModel q m) (I' := manifoldModel (n + 1))
        (I'' := manifoldModel (n + 1)) (z, (0 : EuclideanSpace ℝ (Fin (m + 1))))
        (g := s.old) (f := fun p => (⟨(T i.succ).toFun p, hmem i p⟩ : (T 0).complement))
        ((s.old_isSmoothOpenEmbedding.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt
          (by simp))
        ((hcod i _).contMDiffAt.mdifferentiableAt (by simp))
      rw [mfderiv_opens_val] at hc
      have h₁ : mfderiv (tubeModel q m) (manifoldModel (n + 1)) (T₁ i).toFun (z, 0) u =
          mfderiv (manifoldModel (n + 1)) (manifoldModel (n + 1)) s.old
            ⟨_, hmem i (z, 0)⟩
            (mfderiv (tubeModel q m) (manifoldModel (n + 1)) (T i.succ).toFun (z, 0) u) := by
        refine (DFunLike.congr_fun hc' u).trans ?_
        exact congrArg (mfderiv (manifoldModel (n + 1)) (manifoldModel (n + 1)) s.old
          ⟨_, hmem i (z, 0)⟩) (DFunLike.congr_fun hc u).symm
      rw [h₁]
      exact (hfar ⟨_, hmem i (z, 0)⟩ (hfar' i (z, 0))).2 _ w c₁ c₂
    obtain ⟨P₂, hb₂, old₂, new₂, hold₂, hnew₂, hdn₂, hcov₂, hiff₂, hhom₂⟩ :=
      ih P₁ (hb₁.symm.trans hb₁) T₁ hd₁ hF₁
    have h0 : ∀ a : ↥(⋃ i, (T i).core)ᶜ, a.1 ∈ (T 0).complement := fun a h =>
      a.2 (mem_iUnion.2 ⟨0, h⟩)
    have h1 : ∀ a : ↥(⋃ i, (T i).core)ᶜ, s.old ⟨a.1, h0 a⟩ ∈ (⋃ i, (T₁ i).core)ᶜ := by
      intro a h
      obtain ⟨i, z, e⟩ := mem_iUnion.1 h
      exact a.2 (mem_iUnion.2 ⟨i.succ, z, congrArg Subtype.val (hsinj e)⟩)
    let inc : ↥(⋃ i, (T i).core)ᶜ → (T 0).complement := fun a => ⟨a.1, h0 a⟩
    have hinc : IsOpenEmbedding inc :=
      ((T 0).complement.isOpen.isOpenEmbedding_subtypeVal.of_comp_iff _).1
        (isClosed_iUnion_core T).isOpen_compl.isOpenEmbedding_subtypeVal
    have ho₁ : IsOpen ((⋃ i, (T₁ i).core)ᶜ) := (isClosed_iUnion_core T₁).isOpen_compl
    let e : C(↥(⋃ i, (T i).core)ᶜ, ↥(⋃ i, (T₁ i).core)ᶜ) :=
      ⟨fun a => ⟨s.old (inc a), h1 a⟩,
        (s.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
          hinc.continuous).subtype_mk _⟩
    have he : IsOpenEmbedding e := (ho₁.isOpenEmbedding_subtypeVal.of_comp_iff _).1
      (s.old_isSmoothOpenEmbedding.isOpenEmbedding.comp hinc)
    have hn : ∀ p, s.new p ∈ (⋃ i, (T₁ i).core)ᶜ := by
      rintro ⟨x, y⟩ h
      obtain ⟨i, z, e'⟩ := mem_iUnion.1 h
      obtain ⟨-, t, -, ht⟩ := (s.old_eq_new ⟨_, hmem i (z, 0)⟩ x y).1 e'
      exact hdis i _ _ ht
    have hnewo : IsOpenEmbedding (fun p => (⟨s.new p, hn p⟩ : ↥(⋃ i, (T₁ i).core)ᶜ)) :=
      (ho₁.isOpenEmbedding_subtypeVal.of_comp_iff _).1
        s.new_isSmoothOpenEmbedding.isOpenEmbedding
    let new₀ := fun p => old₂ ⟨s.new p, hn p⟩
    have h0s : ∀ (i : Fin r) p, new₀ p ∉ range (new₂ i) := by
      rintro i ⟨x, y⟩ ⟨⟨x', y'⟩, h⟩
      obtain ⟨-, t, -, ht⟩ := (hiff₂ _ i x' y').1 h.symm
      obtain ⟨-, t', -, ht'⟩ := (s.old_eq_new ⟨_, hmem i _⟩ x y).1 ht.symm
      exact hdis i _ _ ht'
    refine ⟨P₂, hb₁.trans hb₂, old₂.comp e, Fin.cons new₀ new₂, hold₂.comp he, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact hold₂.comp hnewo
      | succ i => exact hnew₂ i
    · intro i i' hi
      induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero => exact absurd rfl hi
        | succ i' =>
          rw [Fin.cons_zero, Fin.cons_succ]
          exact disjoint_left.2 fun w ⟨p, hp⟩ h => h0s i' p (hp ▸ h)
      | succ i =>
        induction i' using Fin.cases with
        | zero =>
          rw [Fin.cons_zero, Fin.cons_succ]
          exact disjoint_left.2 fun w h ⟨p, hp⟩ => h0s i p (hp ▸ h)
        | succ i' =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hdn₂ fun h => hi (congrArg Fin.succ h)
    · refine eq_univ_of_forall fun w => ?_
      have hw : w ∈ range old₂ ∪ ⋃ i, range (new₂ i) := hcov₂ ▸ mem_univ w
      rcases hw with ⟨v, rfl⟩ | hw
      · have hv : v.1 ∈ range s.old ∪ range s.new := s.covers ▸ mem_univ v.1
        rcases hv with ⟨a, ha⟩ | ⟨p, hp⟩
        · have ha' : a.1 ∈ (⋃ i, (T i).core)ᶜ := by
            intro h
            obtain ⟨i, z, ez⟩ := mem_iUnion.1 h
            induction i using Fin.cases with
            | zero => exact a.2 ⟨z, ez⟩
            | succ i =>
              refine v.2 (mem_iUnion.2 ⟨i, z, ?_⟩)
              rw [← ha]
              exact congrArg s.old (Subtype.ext ez)
          refine Or.inl ⟨⟨a.1, ha'⟩, congrArg old₂ (Subtype.ext ?_)⟩
          exact ha
        · refine Or.inr (mem_iUnion.2 ⟨0, p, ?_⟩)
          exact congrArg old₂ (Subtype.ext hp)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
        exact Or.inr (mem_iUnion.2 ⟨i.succ, hi⟩)
    · intro a i x y
      induction i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        refine Iff.trans ?_ (s.old_eq_new (inc a) x y)
        refine ⟨fun h => ?_, fun h => ?_⟩
        · exact congrArg Subtype.val (hold₂.injective h)
        · exact congrArg old₂ (Subtype.ext h)
      | succ i =>
        rw [Fin.cons_succ]
        refine (hiff₂ (e a) i x y).trans (and_congr_right fun _ =>
          exists_congr fun t => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩)
        · exact congrArg Subtype.val (hsinj h)
        · exact congrArg s.old (Subtype.ext h)
    · have h₁ := hhom₂.comp (ContinuousMap.Homotopic.refl e)
      have h₂ := (homotopic_surgeryOldMap (P' := P₁) τ G).comp
        (ContinuousMap.Homotopic.refl ⟨inc, hinc.continuous⟩)
      exact h₁.trans h₂

end Multi

end Novikov.WallSurgery.Normal
