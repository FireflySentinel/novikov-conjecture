module

public import Novikov.WallSurgery.Tori.InteriorPasteConsistent
public import Novikov.WallSurgery.Tori.InteriorPasteMap

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube
  Surgery RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal

universe u v

theorem exists_pasteFraming {X : Type v} [TopologicalSpace X] {ξ η : ProjectionBundle X}
    {fold : C(X, X)} {N q r s t j : ℕ} (A₀ : TransportData ξ η fold s t)
    {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {sS : Surgery T V'}
    {c : RelativeCobordism V V' B} {τ : SurgeryTrace T sS c} {ι : C(V, W)} {TR : SurgeryTube W q r}
    {sR : Surgery TR V₁} (tp : TracePaste τ ι sR) (hι : Injective ι)
    (hl : ∀ w ∉ (manifoldModel (N + 1)).boundary V,
      IsLocalDiffeomorphAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ ι w)
    (hdis : Disjoint (closure (range T.toFun)) ((manifoldModel (N + 1)).boundary V))
    (hTR : ∀ p, TR.toFun p = ι (T.toFun p)) (F : C(c.total, X)) (Pm : C(V, X)) (Rm : C(W, X))
    (mapFar : ∀ a : τ.tube.complement, a.1.1 ∉ range T.toFun → F (τ.handle.old a) = Pm a.1.1)
    (K : StableFraming (cobordismModel (N + 1)) (ξ.pullback F) (s + j))
    (M : StableFraming (manifoldModel (N + 1)) (ξ.pullback Pm) s)
    (K_far : ∀ a : τ.tube.complement, a.1.1 ∉ range T.toFun →
      Represents (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old a
        (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
            (Fin (s + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
            (Fin ξ.rank → ℝ) × (Fin (s + j) → ℝ) from K.toFun (τ.handle.old a))
        (cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a.1))
    (Rf : StableFraming (manifoldModel (N + 1)) (η.pullback Rm) t)
    (A : V → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (rel : ∀ x ∉ (manifoldModel (N + 1)).boundary V, ∀ (k : ℕ) (v : Fin (N + 1) → ℝ)
      (b : Fin η.amb → ℝ) (u : Fin (t + k) → ℝ),
      (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + k) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + k) → ℝ) from (Rf.stabilize k).toFun (ι x))
        (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι x v, b, u) =
        (A₀.stabilize k).shiftMap Pm (M.stabilize k) (fun _ => A x) x (v, b, u))
    (Fr : c.total → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (Fr_far : ∀ a : τ.tube.complement, a.1.1 ∉ range T.toFun →
      a.1.1 ∉ (manifoldModel (N + 1)).boundary V → Fr (τ.handle.old a) = A a.1.1)
    (Frc : ∀ w ∈ tp.good, ContinuousAt Fr w) (Frb : ∀ w ∈ tp.good, Bijective (Fr w))
    (ψ : C(tp.total.total, X)) (ψg : ∀ w ∈ tp.good, ψ (tp.map w) = fold (F w))
    (ψf : ∀ b : tp.trace.tube.complement, b.1.1 ∉ range TR.toFun →
      ψ (tp.trace.handle.old b) = Rm b.1.1) :
    ∃ G : StableFraming (cobordismModel (N + 1)) (η.pullback ψ) (t + j),
      (∀ w ∈ tp.good, ∀ (ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
        (b : Fin η.amb → ℝ) (u : Fin (t + j) → ℝ),
        (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
            (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
            (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.map w))
          (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map w ζ, b, u) =
          (A₀.stabilize j).shiftMap F K
            (fun _ => (Fr w).prodMap (ContinuousLinearMap.id ℝ _)) w (ζ, b, u)) ∧
      ∀ a : tp.trace.tube.complement, a.1.1 ∉ range TR.toFun →
        ∀ (ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (b : Fin η.amb → ℝ)
          (u : Fin (t + j) → ℝ),
        (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
            (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
            (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from G.toFun (tp.trace.handle.old a))
          (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old a ζ,
            b, u) =
          cylinderFrame (η := η.pullback Rm) (Rf.stabilize j) a.1 (ζ, b, u) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have so := τ.handle.old_isSmoothOpenEmbedding
  have so' := tp.trace.handle.old_isSmoothOpenEmbedding
  have rangeTR : range TR.toFun = ι '' range T.toFun := by
    rw [← range_comp]
    exact congrArg range (funext hTR)
  have Frtb : ∀ w ∈ tp.good, Bijective ((Fr w).prodMap
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) := fun w hw =>
    Bijective.prodMap (Frb w hw) bijective_id
  have Φl := tp.isLocalDiffeomorphAt_map
  obtain ⟨dΦ, hdΦ⟩ : ∃ dΦ : ∀ w ∈ tp.good, ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1), ∀ w hw ζ,
      dΦ w hw ζ = mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map w ζ :=
    ⟨fun w hw => (Φl w hw).mfderivToContinuousLinearEquiv hn, fun _ _ _ => rfl⟩
  obtain ⟨dO, hdO⟩ : ∃ dO : tp.trace.tube.complement →
      ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
        (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1), ∀ b ζ,
      dO b ζ = mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old b ζ :=
    ⟨fun b => (so'.isLocalDiffeomorph b).mfderivToContinuousLinearEquiv hn, fun _ _ => rfl⟩
  obtain ⟨Aw, hAw⟩ : ∃ Aw : ∀ w ∈ tp.good, StableFraming (cobordismModel (N + 1))
      (η.pullback (fold.comp F)) (t + j), ∀ w hw, (Aw w hw).toFun w =
      (A₀.stabilize j).shiftMap F K (fun _ => (Fr w).prodMap (ContinuousLinearMap.id ℝ _)) w :=
    ⟨fun w hw => (A₀.stabilize j).shiftFraming F K
      (fun _ => (Fr w).prodMap (ContinuousLinearMap.id ℝ _)) continuous_const
      (fun _ => Frtb w hw), fun _ _ => rfl⟩
  obtain ⟨cyl, hcyl⟩ : ∃ cyl : (p : W.carrier × unitInterval) →
      (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
        (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
        (Fin η.rank → ℝ) × (Fin (t + j) → ℝ),
      ∀ p, cyl p = cylinderFrame (η := η.pullback Rm) (Rf.stabilize j) p :=
    ⟨_, fun _ => rfl⟩
  have viaC : ∀ (a : τ.tube.complement), a.1.1 ∉ range T.toFun →
      a.1.1 ∉ (manifoldModel (N + 1)).boundary V → ∀ (hw : τ.handle.old a ∈ tp.good)
      (b : tp.trace.tube.complement), (b.1 : (cylinder W).carrier) = (ι a.1.1, a.1.2) →
      ∀ ξ' (w' : Fin η.amb → ℝ) (u : Fin (t + j) → ℝ),
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from (Aw _ hw).toFun (τ.handle.old a))
        ((dΦ _ hw).symm ξ', w', u) = cyl b.1 ((dO b).symm ξ', w', u) := by
    intro a far int hw b hb ξ' w' u
    obtain ⟨η', he⟩ := ((so.isLocalDiffeomorph a).mfderivToContinuousLinearEquiv hn).surjective
      ((dΦ _ hw).symm ξ')
    change mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old a η' =
      (dΦ _ hw).symm ξ' at he
    have e₂ : (dO b).symm ξ' =
        (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι a.1.1 η'.1, η'.2) := by
      refine (dO b).injective (((dO b).apply_symm_apply _).trans ?_)
      refine Eq.trans ?_ (hdO b _).symm
      refine Eq.trans ?_ (tp.mfderiv_map hl a int b hb η')
      exact (((dΦ _ hw).apply_symm_apply ξ').symm.trans (hdΦ _ hw _)).trans
        (congrArg (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map
          (τ.handle.old a)) he.symm)
    rw [← he, e₂]
    refine (DFunLike.congr_fun (hAw _ hw) _).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (hcyl b.1) _).symm
    have h := shiftMap_cylinderFrame A₀ F Pm K M (τ.handle.old a) a.1 (mapFar a far) η'
      (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old a η')
      (A a.1.1) (fun p cc => K_far a far η' p cc) w' u
    have eF : (fun _ : c.total => (Fr (τ.handle.old a)).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) =
        fun _ => (A a.1.1).prodMap (ContinuousLinearMap.id ℝ _) := by
      rw [Fr_far a far int]
    rw [eF]
    refine h.trans ?_
    have rs := rel a.1.1 int j η'.1 w' u
    have e₀ : (show ((Fin (N + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin (t + j) → ℝ)) →L[ℝ]
          (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from (Rf.stabilize j).toFun (ι a.1.1))
          (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι a.1.1 η'.1, w', u) =
        (cylinderFrame (η := η.pullback Rm) (Rf.stabilize j) (ι a.1.1, a.1.2)
          ((mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι a.1.1 η'.1, η'.2), w', u)
          |> fun y => (y.1.1, y.2.1, y.2.2)) := rfl
    have key := rs.symm.trans e₀
    have b₁ : (b.1 : W.carrier × unitInterval) = (ι a.1.1, a.1.2) := hb
    rw [b₁]
    exact (congrArg (fun y : (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) =>
      (((y.1, (cylinderFrame (η := ξ.pullback Pm) (M.stabilize j) a.1
        (η', (0 : Fin ξ.amb → ℝ), (0 : Fin (s + j) → ℝ))).1.2), y.2.1, y.2.2) :
          ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) ×
            (Fin (t + j) → ℝ))) key).trans rfl
  have C₂b : ∀ z ∉ tp.map '' tp.core, ∃ b : tp.trace.tube.complement,
      b.1.1 ∉ range TR.toFun ∧ tp.trace.handle.old b = z := fun z h =>
    (tp.cover z).resolve_left h
  obtain ⟨Gf, hG₁, hG₂⟩ : ∃ Gf : (z : tp.total.total) →
      (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
        (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
        (Fin η.rank → ℝ) × (Fin (t + j) → ℝ),
      (∀ w ∈ tp.core, ∀ (hw : w ∈ tp.good), Gf (tp.map w) =
        (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from (Aw w hw).toFun w).comp
          ((dΦ w hw).symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ _))) ∧
      ∀ z ∉ tp.map '' tp.core, ∀ b : tp.trace.tube.complement, b.1.1 ∉ range TR.toFun →
        tp.trace.handle.old b = z → Gf z = (cyl b.1).comp
          ((dO b).symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ _)) := by
    have C₁e : ∀ z ∈ tp.map '' tp.core, ∃ w ∈ tp.core, tp.map w = z := fun z hz => hz
    refine ⟨fun z => if h : z ∈ tp.map '' tp.core then
      (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from
        (Aw _ (tp.core_good (C₁e z h).choose_spec.1)).toFun (C₁e z h).choose).comp
        ((dΦ _ (tp.core_good (C₁e z h).choose_spec.1)).symm.toContinuousLinearMap.prodMap
          (ContinuousLinearMap.id ℝ _))
      else (cyl (C₂b z h).choose.1).comp
        ((dO (C₂b z h).choose).symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ _)),
      fun w hk hw => ?_, fun z h b hb e => ?_⟩
    · have h : tp.map w ∈ tp.map '' tp.core := mem_image_of_mem _ hk
      have ew : (C₁e _ h).choose = w := tp.injective_map (C₁e _ h).choose_spec.2
      refine (dite_eq_left h).trans ?_
      have gen : ∀ w' (h' : w' ∈ tp.good), w' = w →
          (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
            (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
            (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from (Aw w' h').toFun w').comp
            ((dΦ w' h').symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ _)) =
          (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) ×
            (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
            (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) from (Aw w hw).toFun w).comp
            ((dΦ w hw).symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ _)) := by
        rintro w' h' rfl
        rfl
      exact gen _ _ ew
    · have eb : (C₂b z h).choose = b :=
        so'.isOpenEmbedding.injective ((C₂b z h).choose_spec.2.trans e.symm)
      refine (dite_eq_right h).trans ?_
      rw [eb]
  have GC₂ : ∀ b : tp.trace.tube.complement, b.1.1 ∉ range TR.toFun → ∀ ξ' w' u,
      Gf (tp.trace.handle.old b) (ξ', w', u) = cyl b.1 ((dO b).symm ξ', w', u) := by
    intro b hb ξ' w' u
    by_cases h : tp.trace.handle.old b ∈ tp.map '' tp.core
    · obtain ⟨w, hk, ew⟩ := (show ∃ w ∈ tp.core, tp.map w = tp.trace.handle.old b from h)
      obtain ⟨a, rfl, far, j₁, j₂⟩ := tp.overlap b hb w ew
      have int : a.1.1 ∉ (manifoldModel (N + 1)).boundary V := fun hb' =>
        Set.disjoint_left.1 hdis (tp.closure_of_old_core a hk) hb'
      rw [← ew, hG₁ _ hk (tp.core_good hk)]
      exact viaC a far int _ b (Prod.ext j₁.symm j₂.symm) ξ' w' u
    · rw [hG₂ _ h b hb rfl]
      rfl
  have GG : ∀ w ∈ tp.good, ∀ (hw : w ∈ tp.good) ξ' w' u,
      Gf (tp.map w) (ξ', w', u) = (show (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
          (Fin η.amb → ℝ) × (Fin (t + j) → ℝ)) →L[ℝ]
          ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) ×
          (Fin (t + j) → ℝ) from (Aw w hw).toFun w) ((dΦ w hw).symm ξ', w', u) := by
    intro w hg hw ξ' w' u
    by_cases hk : w ∈ tp.core
    · rw [hG₁ w hk hw]
      rfl
    rcases tp.good_cases w hg with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨a, int, rfl⟩
    · exact (hk (tp.disc_core d)).elim
    · exact (hk (tp.rim_core d)).elim
    have far : a.1.1 ∉ range T.toFun := fun h => hk (tp.old_core a h)
    obtain ⟨h', k⟩ := tp.map_old a
    have nT : ι a.1.1 ∉ range TR.toFun := by
      rw [rangeTR]
      rintro ⟨y, hy, e⟩
      exact far (hι e ▸ hy)
    rw [viaC a far int hw ⟨_, h'⟩ rfl, k]
    exact GC₂ ⟨_, h'⟩ nT ξ' w' u
  refine ⟨{
    toFun := Gf
    continuous := ?_
    apply_proj := ?_
    bijOn := ?_ }, fun w hw ζ b u => ?_, fun a ha ζ b u => ?_⟩
  rotate_left
  · intro z v w u
    by_cases h : z ∈ tp.map '' tp.core
    · obtain ⟨y, hk, rfl⟩ := h
      have hw := tp.core_good hk
      have e : η.proj (ψ (tp.map y)) = η.proj (fold (F y)) := congrArg η.proj (ψg y hw)
      change Gf (tp.map y) (v, η.proj (ψ (tp.map y)) w, u) = Gf (tp.map y) (v, w, u)
      rw [hG₁ y hk hw, e]
      exact (Aw y hw).apply_proj y ((dΦ y hw).symm v) w u
    · obtain ⟨a, ha, rfl⟩ := C₂b z h
      have e : η.proj (ψ (tp.trace.handle.old a)) = η.proj (Rm a.1.1) := congrArg η.proj (ψf a ha)
      change Gf (tp.trace.handle.old a) (v, η.proj (ψ (tp.trace.handle.old a)) w, u) =
        Gf (tp.trace.handle.old a) (v, w, u)
      refine (GC₂ a ha _ _ _).trans (Eq.trans ?_ (GC₂ a ha _ _ _).symm)
      refine (DFunLike.congr_fun (hcyl a.1) _).trans
        (Eq.trans ?_ (DFunLike.congr_fun (hcyl a.1) _).symm)
      rw [e]
      have k := (Rf.stabilize j).apply_proj a.1.1
        (show Fin (N + 1) → ℝ from ((dO a).symm v).1) w u
      exact congrArg (fun y : (Fin (N + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) =>
        (((y.1, (cylinderFrame (η := η.pullback Rm) (Rf.stabilize j) a.1
          ((dO a).symm v, (0 : Fin η.amb → ℝ), (0 : Fin (t + j) → ℝ))).1.2), y.2.1, y.2.2) :
            ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) ×
              (Fin (t + j) → ℝ))) k
  · intro z
    by_cases h : z ∈ tp.map '' tp.core
    · obtain ⟨y, hk, rfl⟩ := h
      have hw := tp.core_good hk
      have e : η.proj (ψ (tp.map y)) = η.proj (fold (F y)) := congrArg η.proj (ψg y hw)
      change BijOn (Gf (tp.map y)) {p | η.proj (ψ (tp.map y)) p.2.1 = p.2.1} univ
      rw [hG₁ y hk hw, e]
      exact bijOn_comp_prodMap (L := (dΦ y hw).symm.toContinuousLinearMap)
        (dΦ y hw).symm.bijective (η.proj (fold (F y))) ((Aw y hw).bijOn y)
    · obtain ⟨a, ha, rfl⟩ := C₂b z h
      have e : η.proj (ψ (tp.trace.handle.old a)) = η.proj (Rm a.1.1) := congrArg η.proj (ψf a ha)
      change BijOn (Gf (tp.trace.handle.old a))
        {p | η.proj (ψ (tp.trace.handle.old a)) p.2.1 = p.2.1} univ
      rw [hG₂ _ h a ha rfl, e]
      have hb : BijOn (cylinderFrame (η := η.pullback Rm) (Rf.stabilize j) a.1)
          {p | η.proj (Rm a.1.1) p.2.1 = p.2.1} univ :=
        bijOn_makeFrame (show Bijective fun ζ : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) =>
          (ζ.1, dtau a.1.2 ζ.2) from Bijective.prodMap bijective_id (dtau_bijective _))
          (η.proj (Rm a.1.1)) ((Rf.stabilize j).bijOn a.1.1)
      exact bijOn_comp_prodMap (L := (dO a).symm.toContinuousLinearMap) (dO a).symm.bijective
        (η.proj (Rm a.1.1)) (Eq.mpr (congrArg (fun Φ : (((Fin (N + 1) → ℝ) × EuclideanSpace ℝ
          (Fin 1)) × (Fin η.amb → ℝ) × (Fin (t + j) → ℝ)) →L[ℝ] ((Fin (N + 1) → ℝ) ×
          EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) =>
          BijOn Φ {p | η.proj (Rm a.1.1) p.2.1 = p.2.1} univ) (hcyl a.1)) hb)
  · refine (GG w hw hw _ b u).trans ?_
    have e : (dΦ w hw).symm (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map w
        ζ) = ζ := by
      rw [← hdΦ w hw, ContinuousLinearEquiv.symm_apply_apply]
    rw [e]
    exact DFunLike.congr_fun (hAw w hw) _
  · refine (GC₂ a ha _ b u).trans ?_
    have e : (dO a).symm (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1))
        tp.trace.handle.old a ζ) = ζ := by
      rw [← hdO a, ContinuousLinearEquiv.symm_apply_apply]
    rw [e]
    exact DFunLike.congr_fun (hcyl a.1) _
  · have pc : Continuous fun p : TangentBundle (cobordismModel (N + 1)) tp.total.total ×
        (Fin η.amb → ℝ) × (Fin (t + j) → ℝ) => p.1.proj :=
      (FiberBundle.continuous_proj _ _).comp continuous_fst
    have C₁c : IsClosed (tp.map '' tp.core) :=
      (tp.isCompact_core.image tp.continuous_map).isClosed
    set D₂ : Set tp.total.total := {z | ∃ b : tp.trace.tube.complement,
      b.1.1 ∉ range TR.toFun ∧ tp.trace.handle.old b = z} with hD₂
    have D₂c : IsClosed D₂ := by
      have memR : ∀ (a : W), a ∉ range TR.toFun → ∀ t : unitInterval,
          (show (cylinder W).carrier from (a, t)) ∈ tp.trace.tube.complement := by
        rintro a ha t ⟨p, hp⟩
        have h : tp.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) =
            (a, t) := hp
        rw [tp.trace.tube_apply] at h
        exact ha ⟨_, (Prod.ext_iff.1 h).1⟩
      have TRopen : IsOpen (range TR.toFun) :=
        TR.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
      set far₂ : Set (W.carrier × unitInterval) := {b | b.1 ∉ range TR.toFun} with hfar₂
      have : CompactSpace far₂ := isCompact_iff_compactSpace.1
        (TRopen.isClosed_compl.preimage continuous_fst).isCompact
      set o₂ : far₂ → tp.total.total := fun b => tp.trace.handle.old ⟨b.1, memR _ b.2 _⟩ with ho₂
      have o₂c : Continuous o₂ := so'.isOpenEmbedding.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _)
      have e : D₂ = range o₂ := by
        ext z
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact ⟨⟨b.1, hb⟩, rfl⟩
        · rintro ⟨b, rfl⟩
          exact ⟨⟨b.1, memR _ b.2 _⟩, b.2, rfl⟩
      rw [e]
      exact (isCompact_range o₂c).isClosed
    refine continuous_of_isClosed_cover (s := (fun p => p.1.proj) ⁻¹' (tp.map '' tp.core))
      (t := (fun p => p.1.proj) ⁻¹' D₂) (C₁c.preimage pc) (D₂c.preimage pc) ?_ ?_ ?_
    · refine eq_univ_of_forall fun p => ?_
      rcases tp.cover p.1.proj with h | h
      · exact Or.inl h
      · exact Or.inr h
    · refine continuousOn_of_local fun p₀ hp₀ => ?_
      obtain ⟨w₀, hk₀, e₀⟩ := hp₀
      have hw₀ := tp.core_good hk₀
      set σ := (Φl w₀ hw₀).localInverse with hσ
      replace e₀ : tp.map w₀ = p₀.1.proj := e₀
      have σm : p₀.1.proj ∈ σ.source := e₀ ▸ (Φl w₀ hw₀).localInverse_mem_source
      have σw : σ p₀.1.proj = w₀ := by
        rw [← e₀]
        exact (Φl w₀ hw₀).localInverse_left_inv (Φl w₀ hw₀).localInverse_mem_target
      set tm : TangentBundle (cobordismModel (N + 1)) tp.total.total →
          TangentBundle (cobordismModel (N + 1)) c.total :=
        tangentMapWithin (cobordismModel (N + 1)) (cobordismModel (N + 1)) σ σ.source with htm
      have So : IsOpen ((fun p : TangentBundle (cobordismModel (N + 1)) tp.total.total ×
          (Fin η.amb → ℝ) × (Fin (t + j) → ℝ) => p.1.proj) ⁻¹' σ.source) :=
        σ.open_source.preimage pc
      have tmc : ContinuousAt (fun p : TangentBundle (cobordismModel (N + 1)) tp.total.total ×
          (Fin η.amb → ℝ) × (Fin (t + j) → ℝ) => tm p.1) p₀ := by
        have h := (Φl w₀ hw₀).contMDiffOn_localInverse.continuousOn_tangentMapWithin (by simp)
          σ.open_source.uniqueMDiffOn
        exact (h.comp continuous_fst.continuousOn fun p hp => hp).continuousAt (So.mem_nhds σm)
      set E : TangentBundle (cobordismModel (N + 1)) tp.total.total × (Fin η.amb → ℝ) ×
          (Fin (t + j) → ℝ) → ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
            (Fin η.rank → ℝ) × (Fin (t + j) → ℝ) := fun p =>
        let zz := ((A₀.stabilize j).coefficientFraming F K).toFun (tm p.1).proj
          ((tm p.1).2, (A₀.stabilize j).shift (F (tm p.1).proj) p.2.1, p.2.2)
        ((Fr (σ p.1.proj) zz.1.1, zz.1.2), (A₀.stabilize j).rankCast zz.2.1, zz.2.2) with hE
      refine ⟨E, ?_, ?_⟩
      · have q : ContinuousAt (fun p : TangentBundle (cobordismModel (N + 1)) tp.total.total ×
            (Fin η.amb → ℝ) × (Fin (t + j) → ℝ) =>
            (tm p.1, (A₀.stabilize j).shift (F (tm p.1).proj) p.2.1, p.2.2)) p₀ := by
          have b : ContinuousAt (fun p : TangentBundle (cobordismModel (N + 1)) tp.total.total ×
              (Fin η.amb → ℝ) × (Fin (t + j) → ℝ) => F (tm p.1).proj) p₀ :=
            F.continuous.continuousAt.comp
              (ContinuousAt.comp (FiberBundle.continuous_proj _ _).continuousAt tmc)
          exact tmc.prodMk ((((A₀.stabilize j).shift.continuous.continuousAt.comp b).clm_apply
            (continuous_fst.comp continuous_snd).continuousAt).prodMk
              (continuous_snd.comp continuous_snd).continuousAt)
        have zc := ((A₀.stabilize j).coefficientFraming F K).continuous.continuousAt.comp q
        have fr : ContinuousAt (fun p : TangentBundle (cobordismModel (N + 1)) tp.total.total ×
            (Fin η.amb → ℝ) × (Fin (t + j) → ℝ) => Fr (σ p.1.proj)) p₀ := by
          have sc : ContinuousAt σ p₀.1.proj :=
            ((Φl w₀ hw₀).contMDiffOn_localInverse.contMDiffAt
              (σ.open_source.mem_nhds σm)).continuousAt
          refine ContinuousAt.comp (g := Fr) ?_ (ContinuousAt.comp (g := σ)
            (f := fun p : TangentBundle (cobordismModel (N + 1)) tp.total.total ×
              (Fin η.amb → ℝ) × (Fin (t + j) → ℝ) => p.1.proj) sc pc.continuousAt)
          change ContinuousAt Fr (σ p₀.1.proj)
          rw [σw]
          exact Frc w₀ hw₀
        exact ((fr.clm_apply zc.fst.fst).prodMk zc.fst.snd).prodMk
          (((A₀.stabilize j).rankCast.continuous.continuousAt.comp zc.snd.fst).prodMk zc.snd.snd)
      · filter_upwards [So.mem_nhds σm] with p hp hC
        obtain ⟨y, hk, e⟩ := hC
        replace e : tp.map y = p.1.proj := e
        have ey : σ p.1.proj = y := by
          rw [← e]
          have r := (Φl w₀ hw₀).localInverse_right_inv hp
          refine tp.injective_map ?_
          rw [e]
          exact r
        have hy := tp.core_good hk
        have ds : ∀ ξ' : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
            (dΦ y hy).symm ξ' = mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) σ
              p.1.proj ξ' := by
          intro ξ'
          refine (dΦ y hy).injective (((dΦ y hy).apply_symm_apply _).trans ?_)
          refine Eq.trans ?_ (hdΦ y hy _).symm
          have σd : MDifferentiableAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) σ
              p.1.proj := ((Φl w₀ hw₀).contMDiffOn_localInverse.contMDiffAt
            (σ.open_source.mem_nhds hp)).mdifferentiableAt hn
          have Φd : MDifferentiableAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map
              (σ p.1.proj) := by
            rw [ey]
            exact (Φl y hy).mdifferentiableAt hn
          have c := mfderiv_comp p.1.proj Φd σd
          have ev : tp.map ∘ σ =ᶠ[𝓝 p.1.proj] id := by
            filter_upwards [σ.open_source.mem_nhds hp] with z hz
            exact (Φl w₀ hw₀).localInverse_right_inv hz
          rw [ev.mfderiv_eq, mfderiv_id] at c
          have k := DFunLike.congr_fun c ξ'
          have gen : ∀ y', y' = y → ∀ v : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
              (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
                mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map y' v) =
              mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map y v := by
            rintro y' rfl v
            rfl
          exact k.trans (gen _ ey _)
        have pr : p.1.proj ∈ σ.source := hp
        have tp₁ : tm p.1 = ⟨y, (dΦ y hy).symm p.1.2⟩ := by
          have σd : MDifferentiableAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) σ
              p.1.proj := ((Φl w₀ hw₀).contMDiffOn_localInverse.contMDiffAt
            (σ.open_source.mem_nhds pr)).mdifferentiableAt hn
          refine (tangentMapWithin_eq_tangentMap (σ.open_source.uniqueMDiffOn _ pr) σd).trans ?_
          exact TotalSpace.ext ey (heq_of_eq (ds _).symm)
        change Gf p.1.proj (p.1.2, p.2) = E p
        have gG : Gf p.1.proj (p.1.2, p.2) = (show (((Fin (N + 1) → ℝ) ×
              EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) × (Fin (t + j) → ℝ)) →L[ℝ]
              ((Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) ×
              (Fin (t + j) → ℝ) from (Aw y hy).toFun y) ((dΦ y hy).symm p.1.2, p.2) := by
          have g := hG₁ y hk hy
          rw [e] at g
          exact DFunLike.congr_fun g _
        rw [gG, hAw]
        simp only [hE]
        rw [tp₁, ey]
        rfl
    · refine continuousOn_of_local fun p₀ hp₀ => ?_
      obtain ⟨b₀, hb₀, e₀⟩ := hp₀
      set ρ := (so'.isLocalDiffeomorph b₀).localInverse with hρ
      replace e₀ : tp.trace.handle.old b₀ = p₀.1.proj := e₀
      have ρm : p₀.1.proj ∈ ρ.source := e₀ ▸ (so'.isLocalDiffeomorph b₀).localInverse_mem_source
      set vρ : tp.total.total → (cylinder W).carrier := fun z => (ρ z).1 with hvρ
      have vs : ContMDiffOn (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ vρ ρ.source :=
        contMDiff_subtype_val.comp_contMDiffOn (so'.isLocalDiffeomorph b₀).contMDiffOn_localInverse
      set tm : TangentBundle (cobordismModel (N + 1)) tp.total.total →
          TangentBundle (cobordismModel (N + 1)) (cylinder W).carrier :=
        tangentMapWithin (cobordismModel (N + 1)) (cobordismModel (N + 1)) vρ ρ.source with htm
      have So : IsOpen ((fun p : TangentBundle (cobordismModel (N + 1)) tp.total.total ×
          (Fin η.amb → ℝ) × (Fin (t + j) → ℝ) => p.1.proj) ⁻¹' ρ.source) :=
        ρ.open_source.preimage pc
      have tmc : ContinuousAt (fun p : TangentBundle (cobordismModel (N + 1)) tp.total.total ×
          (Fin η.amb → ℝ) × (Fin (t + j) → ℝ) => (tm p.1, p.2.1, p.2.2)) p₀ := by
        have h := vs.continuousOn_tangentMapWithin (by simp) ρ.open_source.uniqueMDiffOn
        exact ((h.comp continuous_fst.continuousOn fun p hp => hp).continuousAt
          (So.mem_nhds ρm)).prodMk continuous_snd.continuousAt
      refine ⟨_, (continuous_cylinderFrame (V := W) (η := η.pullback Rm)
        (Rf.stabilize j)).continuousAt.comp tmc, ?_⟩
      filter_upwards [So.mem_nhds ρm] with p hp hC
      obtain ⟨b, hb, e⟩ := hC
      replace e : tp.trace.handle.old b = p.1.proj := e
      have pr : p.1.proj ∈ ρ.source := hp
      have eb : ρ p.1.proj = b := by
        have r := (so'.isLocalDiffeomorph b₀).localInverse_right_inv pr
        exact so'.isOpenEmbedding.injective (r.trans e.symm)
      have ρd : MDifferentiableAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ρ p.1.proj :=
        ((so'.isLocalDiffeomorph b₀).contMDiffOn_localInverse.contMDiffAt
          (ρ.open_source.mem_nhds pr)).mdifferentiableAt hn
      have vd : MDifferentiableAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) vρ p.1.proj :=
        (vs.contMDiffAt (ρ.open_source.mem_nhds pr)).mdifferentiableAt hn
      have ds : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) vρ p.1.proj p.1.2) =
          (dO b).symm p.1.2 := by
        have c₁ := mfderiv_comp p.1.proj (contMDiff_subtype_val.mdifferentiableAt hn) ρd
        have k₁ := (DFunLike.congr_fun c₁ p.1.2).trans
          (DFunLike.congr_fun (mfderiv_opens_val (I := cobordismModel (N + 1))
            tp.trace.tube.complement (ρ p.1.proj)) _)
        refine k₁.trans ((dO b).injective (Eq.trans ?_ ((dO b).apply_symm_apply _).symm))
        refine (hdO b _).trans ?_
        have od : MDifferentiableAt (cobordismModel (N + 1)) (cobordismModel (N + 1))
            tp.trace.handle.old (ρ p.1.proj) := (so'.isLocalDiffeomorph _).mdifferentiableAt hn
        have c₂ := mfderiv_comp p.1.proj od ρd
        have ev : tp.trace.handle.old ∘ ρ =ᶠ[𝓝 p.1.proj] id := by
          filter_upwards [ρ.open_source.mem_nhds pr] with z hz
          exact (so'.isLocalDiffeomorph b₀).localInverse_right_inv hz
        rw [ev.mfderiv_eq, mfderiv_id] at c₂
        have k₂ := DFunLike.congr_fun c₂ p.1.2
        have gen : ∀ b', ρ p.1.proj = b' → ∀ v : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
            (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
              mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old
                (ρ p.1.proj) v) =
            mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old b' v := by
          rintro b' rfl v
          rfl
        exact (gen b eb _).symm.trans k₂.symm
      have tm₁ : tm p.1 = ⟨b.1, (dO b).symm p.1.2⟩ := by
        refine (tangentMapWithin_eq_tangentMap (ρ.open_source.uniqueMDiffOn _ pr) vd).trans ?_
        exact TotalSpace.ext (congrArg Subtype.val eb) (heq_of_eq ds)
      change Gf p.1.proj (p.1.2, p.2) = _
      have gG : Gf p.1.proj (p.1.2, p.2) = cyl b.1 ((dO b).symm p.1.2, p.2) := by
        have g := GC₂ b hb p.1.2 p.2.1 p.2.2
        rw [e] at g
        exact g
      refine gG.trans ((DFunLike.congr_fun (hcyl b.1) _).trans ?_)
      change _ = cylinderFrame (η := η.pullback Rm) (Rf.stabilize j) (tm p.1).proj
        ((show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (tm p.1).2), p.2.1, p.2.2)
      rw [tm₁]
      rfl

end Novikov.WallSurgery.Tori
