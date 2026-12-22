module

public import Novikov.WallSurgery.Odd.LagrangianEvenTraceBoundary
public import Novikov.WallSurgery.Odd.LagrangianEvenTraceComp
public import Novikov.WallSurgery.Odd.MultiSurgery

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism

universe u v

section Cylinder

variable {k : ℕ} {Y : Type v} [TopologicalSpace Y] {ξ : ProjectionBundle Y}

def cylinderProjection (V : CompactManifold.{u} (manifoldModel (2 * k + 1))) :
    C((cylinder V).carrier, V) :=
  ⟨fun q => (show V × unitInterval from q).1,
    (continuous_fst : Continuous (Prod.fst : V × unitInterval → V))⟩

theorem nonempty_cylinderFraming (P : NormalMap.{u} ξ (2 * k + 1)) :
    Nonempty (StableFraming (cobordismModel (2 * k + 1))
      (ξ.pullback (P.map.comp (cylinderProjection P.manifold))) P.stab) := by
  set I := manifoldModel (2 * k + 1) with hI
  let D (t : unitInterval) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t
  have Dsurj (t : unitInterval) : Surjective (D t) := fun r => by
    have h := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) t
    refine ⟨r • (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) t)), ?_⟩
    have h' : D t (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) t)) = (1 : ℝ) := h
    rw [map_smul, h', smul_eq_mul, mul_one]
  have Dinj (t : unitInterval) : Injective (D t) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D t).toLinearMap)
      (by rw [finrank_euclideanSpace_fin, Module.finrank_self])).2 (Dsurj t)
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)
  have einj : Injective e := smul_left_injective ℝ (by
    intro h
    have h' := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h
    simp at h')
  have esurj : Surjective e := fun x => by
    refine ⟨x 0, PiLp.ext fun i => ?_⟩
    obtain rfl := Subsingleton.elim i 0
    change x 0 * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = x 0
    simp
  let B (t : unitInterval) : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := e.comp (D t)
  have Binj (t : unitInterval) : Injective (B t) := einj.comp (Dinj t)
  have Bsurj (t : unitInterval) : Surjective (B t) := esurj.comp (Dsurj t)
  let G (x : P.manifold) : ((Fin (2 * k + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin P.stab → ℝ)) →L[ℝ]
      (Fin (2 * k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin P.stab → ℝ) := P.framing.toFun x
  let F (x : P.manifold) (t : unitInterval) :
      (((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
        (Fin P.stab → ℝ)) →L[ℝ]
      ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
        (Fin P.stab → ℝ) :=
    let y := (G x).comp (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _))
    (((ContinuousLinearMap.fst ℝ _ _).comp y).prod
      ((B t).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp y)
  have cont : Continuous fun p : TangentBundle (I.prod (𝓡∂ 1)) (P.manifold × unitInterval) ×
      (Fin ξ.amb → ℝ) × (Fin P.stab → ℝ) =>
      F p.1.proj.1 p.1.proj.2 (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from p.1.2,
        p.2) := by
    have h1 : Continuous (tangentMap (I.prod (𝓡∂ 1)) I
        (Prod.fst : P.manifold × unitInterval → P.manifold)) :=
      (contMDiff_fst (I := I) (J := 𝓡∂ 1) (n := ∞)).continuous_tangentMap (by simp)
    have e1 : ∀ q : TangentBundle (I.prod (𝓡∂ 1)) (P.manifold × unitInterval),
        tangentMap (I.prod (𝓡∂ 1)) I Prod.fst q =
          ⟨q.proj.1, (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from q.2).1⟩ := by
      intro q
      rw [tangentMap, mfderiv_fst]
      rfl
    have c1 : Continuous fun p : TangentBundle (I.prod (𝓡∂ 1)) (P.manifold × unitInterval) ×
        (Fin ξ.amb → ℝ) × (Fin P.stab → ℝ) => G p.1.proj.1
          ((show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from p.1.2).1, p.2) := by
      have h := P.framing.continuous.comp
        (((h1.comp continuous_fst).prodMk continuous_snd) : Continuous fun p :
          TangentBundle (I.prod (𝓡∂ 1)) (P.manifold × unitInterval) ×
            (Fin ξ.amb → ℝ) × (Fin P.stab → ℝ) =>
          (tangentMap (I.prod (𝓡∂ 1)) I Prod.fst p.1, p.2))
      refine h.congr fun p => ?_
      change P.framing.toFun (tangentMap (I.prod (𝓡∂ 1)) I Prod.fst p.1).proj
        ((tangentMap (I.prod (𝓡∂ 1)) I Prod.fst p.1).2, p.2) = _
      rw [e1]
      rfl
    have s : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        fun q : P.manifold × unitInterval => (q.2 : ℝ) :=
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp contMDiff_snd
    have h2 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp
      (s.continuous_tangentMap (by simp))
    have c2 : Continuous fun p : TangentBundle (I.prod (𝓡∂ 1)) (P.manifold × unitInterval) ×
        (Fin ξ.amb → ℝ) × (Fin P.stab → ℝ) => D p.1.proj.2
          (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from p.1.2).2 := by
      refine (continuous_snd.comp (h2.comp continuous_fst)).congr fun p => ?_
      change (mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ)
        ((Subtype.val : unitInterval → ℝ) ∘ Prod.snd) p.1.proj) p.1.2 = _
      rw [mfderiv_comp p.1.proj
        ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp))
        mdifferentiableAt_snd, mfderiv_snd]
      rfl
    exact ((continuous_fst.comp c1).prodMk (e.continuous.comp c2)).prodMk
      (continuous_snd.comp c1)
  refine ⟨{
    toFun := fun q => F (show P.manifold × unitInterval from q).1
      (show P.manifold × unitInterval from q).2
    continuous := cont
    apply_proj := fun q v w c => ?_
    bijOn := fun q => ?_ }⟩
  · set x := (show P.manifold × unitInterval from q).1
    have h : G x ((show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from v).1,
        ξ.proj (P.map x) w, c) = G x
        ((show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from v).1, w, c) :=
      P.framing.apply_proj x _ w c
    exact Prod.ext (Prod.ext (congrArg (fun r => r.1) h) rfl) (congrArg (fun r => r.2) h)
  · set x := (show P.manifold × unitInterval from q).1 with hx
    set t := (show P.manifold × unitInterval from q).2 with ht
    have hb : BijOn (G x) {p | ξ.proj (P.map x) p.2.1 = p.2.1} univ := P.framing.bijOn x
    change BijOn (F x t) {p | ξ.proj (P.map x) p.2.1 = p.2.1} univ
    refine ⟨mapsTo_univ _ _, fun a ha b hb' h => ?_, fun y _ => ?_⟩
    · obtain ⟨h12, h3⟩ := Prod.ext_iff.1 h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h12
      have hG : G x (a.1.1, a.2) = G x (b.1.1, b.2) := Prod.ext h1 h3
      have e' := hb.injOn (show (a.1.1, a.2) ∈ {p | ξ.proj (P.map x) p.2.1 = p.2.1} from ha)
        (show (b.1.1, b.2) ∈ {p | ξ.proj (P.map x) p.2.1 = p.2.1} from hb') hG
      obtain ⟨f1, f2⟩ := Prod.ext_iff.1 e'
      exact Prod.ext (Prod.ext f1 (Binj t h2)) f2
    · obtain ⟨p, hp, hpy⟩ := hb.surjOn (mem_univ (y.1.1, y.2))
      obtain ⟨s, hs⟩ := Bsurj t y.1.2
      refine ⟨((p.1, s), p.2), hp, ?_⟩
      change (((G x (p.1, p.2)).1, B t s), (G x (p.1, p.2)).2) = y
      rw [Prod.mk.eta, hpy, hs]

theorem nonempty_handleTrace_of_isEmpty {ι : Type} [IsEmpty ι] (P : NormalMap.{u} ξ (2 * k + 1))
    (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), P.manifold)) :
    Nonempty (HandleTrace.{u} P.map ξ g) := by
  obtain ⟨F⟩ := nonempty_cylinderFraming P
  let H : HandlePresentation (cylinder P.manifold).carrier g :=
    { collar := ContinuousMap.id (P.manifold × unitInterval)
      handle := fun i => isEmptyElim i
      collar_injective := injective_id
      handle_injective := fun i => isEmptyElim i
      handle_disjoint := fun i => isEmptyElim i
      handle_eq_collar := fun i => isEmptyElim i
      covers := by
        refine eq_univ_of_forall fun w => Or.inl ?_
        exact ⟨w, rfl⟩
      collar_mem_boundary := fun x t => by
        have e : openTubes g = ∅ := iUnion_of_empty _
        change (x, t) ∈ ((manifoldModel (2 * k + 1)).prod (𝓡∂ 1)).boundary
          (P.manifold × unitInterval) ↔ _
        rw [e, ModelWithCorners.boundary_prod, boundary_Icc]
        constructor
        · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h, notMem_empty x⟩)
          · exact Or.inr (Or.inl h)
        · rintro (h | h | ⟨h, -⟩)
          · exact Or.inl ⟨mem_univ _, Or.inl h⟩
          · exact Or.inr ⟨h, mem_univ _⟩
          · exact Or.inl ⟨mem_univ _, Or.inr h⟩
      handle_mem_boundary := fun i => isEmptyElim i }
  exact ⟨H.toHandleTrace (total := cylinder P.manifold)
    (P.map.comp (cylinderProjection P.manifold)) P.stab F fun _ => rfl⟩

end Cylinder

section Multi

variable {Y : Type v} [TopologicalSpace Y] {ξ : ProjectionBundle Y} {k : ℕ}

theorem exists_handlePresentation_multiSurgery {r : ℕ} (P : NormalMap.{u} ξ (2 * k + 1))
    (T : Fin (r + 1) → SurgeryTube P.manifold (k + 1) k)
    (hd : Pairwise fun i j => Disjoint (range (T i).toFun) (range (T j).toFun))
    (hF : ∀ i, ∃ β : SphereDatum P.map (k + 1), (∀ z, β.sphere z = (T i).toFun (z, 0)) ∧
      FramingExtends P.framing (T i).toFun β.disc) :
    ∃ (P' : NormalMap.{u} ξ (2 * k + 1)) (B : CompactManifold.{u} (closedModel (2 * k)))
      (c : RelativeCobordism P.manifold P'.manifold B) (_ : NormalBordism P P' c)
      (H : HandlePresentation c.total fun i => tubeMap (T i)),
      ∀ x, H.collar (x, 0) = c.lower x := by
  induction r generalizing P with
  | zero =>
    obtain ⟨β₀, hβ₀, hF₀⟩ := hF 0
    have hI : InImmersionClass P.framing β₀ (T 0).toFun :=
      ⟨(T 0).isSmoothOpenEmbedding.isLocalDiffeomorph, β₀,
        ⟨β₀.sphere.comp ⟨Prod.snd, continuous_snd⟩, β₀.disc.comp ⟨Prod.snd, continuous_snd⟩,
          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          fun _ z => β₀.disc_sphere z⟩, hβ₀, hF₀⟩
    obtain ⟨j, V', φ', F', B, s, c, τ, G, -⟩ :=
      exists_surgery_of_inImmersionClass (k := 2 * k) P β₀ (T 0) hI
    obtain ⟨H, hlow, -⟩ := exists_handlePresentation_of_surgeryTrace τ
    have e : (fun i : Fin 1 => tubeMap (T i)) = fun _ : Fin 1 => tubeMap (T 0) :=
      funext fun i => by rw [Subsingleton.elim i 0]
    rw [e]
    exact ⟨⟨V', φ', P.stab + j, F'⟩, B, c, G, H, hlow⟩
  | succ r ih =>
    obtain ⟨β₀, hβ₀, hF₀⟩ := hF 0
    have hI : InImmersionClass P.framing β₀ (T 0).toFun :=
      ⟨(T 0).isSmoothOpenEmbedding.isLocalDiffeomorph, β₀,
        ⟨β₀.sphere.comp ⟨Prod.snd, continuous_snd⟩, β₀.disc.comp ⟨Prod.snd, continuous_snd⟩,
          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          fun _ z => β₀.disc_sphere z⟩, hβ₀, hF₀⟩
    obtain ⟨j, V', φ', F', B, s, c, τ, G, -, L, -, -, -, hfar⟩ :=
      exists_surgery_of_inImmersionClass (k := 2 * k) P β₀ (T 0) hI
    set P₁ : NormalMap.{u} ξ (2 * k + 1) := ⟨V', φ', P.stab + j, F'⟩ with hP₁
    obtain ⟨H₀, hlow₀, hup⟩ := exists_handlePresentation_of_surgeryTrace τ
    have hdis : ∀ (i : Fin (r + 1)) (p p'), (T i.succ).toFun p ≠ (T 0).toFun p' := fun i p p' e =>
      disjoint_left.1 (hd (Fin.succ_ne_zero i)) (mem_range_self p) ⟨p', e.symm⟩
    have hmem : ∀ (i : Fin (r + 1)) p, (T i.succ).toFun p ∈ (T 0).complement := fun i p ⟨z, e⟩ =>
      hdis i p _ e.symm
    have hfar' : ∀ (i : Fin (r + 1)) p, (T i.succ).toFun p ∉ range (T 0).toFun :=
      fun i p ⟨p', e⟩ => hdis i p p' e.symm
    have hcod : ∀ (i : Fin (r + 1)),
        IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
          (fun p => (⟨(T i.succ).toFun p, hmem i p⟩ : (T 0).complement)) := fun i p =>
      isLocalDiffeomorphAt_codRestrict ((T i.succ).isSmoothOpenEmbedding.isLocalDiffeomorph p) _ _
    have hcodo : ∀ (i : Fin (r + 1)), IsOpenEmbedding
        (fun p => (⟨(T i.succ).toFun p, hmem i p⟩ : (T 0).complement)) := fun i =>
      ((T 0).complement.isOpen.isOpenEmbedding_subtypeVal.of_comp_iff _).1
        (T i.succ).isSmoothOpenEmbedding.isOpenEmbedding
    let T₁ : Fin (r + 1) → SurgeryTube P₁.manifold (k + 1) k := fun i =>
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
    have hF₁ : ∀ i, ∃ β : SphereDatum P₁.map (k + 1), (∀ z, β.sphere z = (T₁ i).toFun (z, 0)) ∧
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
      have hval : ContMDiff (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞
          (Subtype.val : (T 0).complement → P.manifold.carrier) := contMDiff_subtype_val
      have hc := mfderiv_comp (I := tubeModel (k + 1) k) (I' := manifoldModel (2 * k + 1))
        (I'' := manifoldModel (2 * k + 1)) (z, (0 : EuclideanSpace ℝ (Fin (k + 1))))
        (g := (Subtype.val : (T 0).complement → P.manifold.carrier))
        (f := fun p => (⟨(T i.succ).toFun p, hmem i p⟩ : (T 0).complement))
        (hval.contMDiffAt.mdifferentiableAt (by simp))
        ((hcod i _).contMDiffAt.mdifferentiableAt (by simp))
      have hc' := mfderiv_comp (I := tubeModel (k + 1) k) (I' := manifoldModel (2 * k + 1))
        (I'' := manifoldModel (2 * k + 1)) (z, (0 : EuclideanSpace ℝ (Fin (k + 1))))
        (g := s.old) (f := fun p => (⟨(T i.succ).toFun p, hmem i p⟩ : (T 0).complement))
        ((s.old_isSmoothOpenEmbedding.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt
          (by simp))
        ((hcod i _).contMDiffAt.mdifferentiableAt (by simp))
      rw [mfderiv_opens_val] at hc
      have h₁ : mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (T₁ i).toFun (z, 0) u =
          mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) s.old
            ⟨_, hmem i (z, 0)⟩
            (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (T i.succ).toFun
              (z, 0) u) := by
        refine (DFunLike.congr_fun hc' u).trans ?_
        exact congrArg (mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) s.old
          ⟨_, hmem i (z, 0)⟩) (DFunLike.congr_fun hc u).symm
      rw [h₁]
      exact (hfar ⟨_, hmem i (z, 0)⟩ (hfar' i (z, 0))).2 _ w c₁ c₂
    obtain ⟨P₂, B', c', G₂, H₁, hlow₁⟩ := ih P₁ T₁ hd₁ hF₁
    obtain ⟨C⟩ := Realization.nonempty_composition c c'
    obtain ⟨G'⟩ := NormalBordism.nonempty_composite (P := P) (P' := P₁) G G₂ C
    have up : ∀ (i : Fin (r + 1)) a b, ‖b‖ ≤ 1 →
        c.upper (tubeMap (T₁ i) (a, b)) = H₀.collar (tubeMap (T i.succ) (a, b), 1) :=
      fun i a b _ => hup ⟨_, hmem i (a, b)⟩ (hfar' i (a, b))
    have intQ : ∀ (i : Fin (r + 1)) a b,
        tubeMap (T₁ i) (a, b) ∉ (manifoldModel (2 * k + 1)).boundary P₁.manifold.carrier :=
      fun i a b hb => (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
        (isInteriorPoint_tube (T := T₁ i) (a, b))
    have intV : ∀ (i : Fin (r + 1)) a b,
        tubeMap (T i.succ) (a, b) ∉ (manifoldModel (2 * k + 1)).boundary P.manifold.carrier :=
      fun i a b hb => (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
        (isInteriorPoint_tube (T := T i.succ) (a, b))
    have dis : ∀ (i : Fin (r + 1)) (_ : Fin 1) a a' b b', ‖b‖ ≤ 1 → ‖b'‖ ≤ 1 →
        tubeMap (T i.succ) (a, b) ≠ tubeMap (T 0) (a', b') :=
      fun i _ a a' b b' _ _ => hdis i (a, b) (a', b')
    obtain ⟨H, hlow⟩ := exists_handlePresentation_composite C H₀ H₁ hlow₀ hlow₁ up intQ intV dis
    let e : Fin (r + 2) ≃ Fin 1 ⊕ Fin (r + 1) :=
      (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (r + 1)))).symm
    have es : ∀ s, Sum.elim (fun _ : Fin 1 => tubeMap (T 0)) (fun i => tubeMap (T i.succ)) s =
        tubeMap (T (e.symm s)) := by
      rintro (i | i)
      · have h : e.symm (.inl i) = 0 := by
          refine Fin.ext ?_
          change (i : ℕ) = 0
          omega
        rw [h]
        rfl
      · have h : e.symm (.inr i) = i.succ := by
          refine Fin.ext ?_
          change 1 + (i : ℕ) = i + 1
          omega
        rw [h]
        rfl
    have eT : (fun i => tubeMap (T i)) = fun i =>
        Sum.elim (fun _ : Fin 1 => tubeMap (T 0)) (fun i => tubeMap (T i.succ)) (e i) :=
      funext fun i => by rw [es, e.symm_apply_apply]
    rw [eT]
    exact ⟨P₂, B, C.d, G', H.reindex e, hlow⟩

end Multi

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem nonempty_handleTrace (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) :
    Nonempty (HandleTrace.{u} P.map ξ (baseTube f)) := by
  cases isEmpty_or_nonempty ι
  · exact nonempty_handleTrace_of_isEmpty P.toNormalMap _
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card ι = r + 1 :=
    ⟨Fintype.card ι - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let e : Fin (r + 1) ≃ ι := (Fintype.equivFinOfCardEq hr).symm
  let T : Fin (r + 1) → SurgeryTube P.manifold (k + 1) k := fun i =>
    { dim_eq := by omega
      toFun := baseTube f (e i)
      isSmoothOpenEmbedding := (hf.framed (e i)).isSmoothOpenEmbedding }
  obtain ⟨P', B, c, G, H, hlow⟩ := exists_handlePresentation_multiSurgery P.toNormalMap T
    (fun i j h => hf.disjoint (e.injective.ne h)) (fun i => (hf.framed (e i)).framed)
  have eT : (fun i => tubeMap (T (e.symm i))) = baseTube f := by
    funext i
    refine ContinuousMap.ext fun p => ?_
    change baseTube f (e (e.symm i)) p = baseTube f i p
    rw [e.apply_symm_apply]
  rw [← eT]
  exact ⟨(H.reindex e.symm).toHandleTrace G.map G.stab G.framing
    fun x => (congrArg G.map (hlow x)).trans (G.map_lower x)⟩

end Novikov.WallSurgery.Odd
