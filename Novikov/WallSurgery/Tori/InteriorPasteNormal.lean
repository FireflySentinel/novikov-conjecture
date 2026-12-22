module

public import Novikov.WallSurgery.Tori.InteriorPasteData
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.WallSurgery.Tori.CobordismGlueCharts

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold SurgeryTube Surgery HandleSphere openUnitBall)
open _root_.Novikov.WallSurgery.Normal (NormalMap ProjectionBundle StableFraming appendStab)
open _root_.Novikov.WallSurgery.Realization (shrinkInterval coe_shrinkInterval
  isLocalDiffeomorphAt_shrinkInterval)

theorem NormalPasting.exists_interiorData {k n : ℕ} {y' : StructureRep k n}
    {ξ ξ' η : ProjectionBundle (Target (k + 1) n)} {P : NormalMap.{0} ξ (k + 1 + n)}
    {P' : NormalMap.{0} ξ' (k + 1 + n)} {R : NormalMap.{0} η (k + 1 + n)}
    (G : NormalPasting P P' R y') {q r : ℕ} (T : SurgeryTube P.manifold q r)
    (hT : Disjoint (closure (range T.toFun)) ((manifoldModel (k + 1 + n)).boundary P.manifold))
    (P₁ : NormalMap.{0} ξ (k + 1 + n)) (s : Surgery T P₁.manifold) (PS : G.Surgered T s)
    (map_old : ∀ a : T.complement, a.1 ∉ range T.toFun → P₁.map (s.old a) = P.map a.1)
    (m : ℕ) (M₁ : StableFraming (manifoldModel (k + 1 + n)) (ξ.pullback P₁.map)
      (P.stab + G.left.framingIso.extra + m))
    (e : ℕ) (he : P₁.stab + e = P.stab + G.left.framingIso.extra + m)
    (H : (P₁.framing.stabilize e).Homotopic (M₁.extendTo (P₁.stab + e) he.ge))
    (far : ∀ a : T.complement, a.1 ∉ range T.toFun →
      ∀ (v : Fin (k + 1 + n) → ℝ) (w : Fin ξ.amb → ℝ)
        (c : Fin (P.stab + G.left.framingIso.extra + m) → ℝ),
        (show ((Fin (k + 1 + n) → ℝ) × (Fin ξ.amb → ℝ) ×
            (Fin (P.stab + G.left.framingIso.extra + m) → ℝ)) →L[ℝ]
            (Fin (k + 1 + n) → ℝ) × (Fin ξ.rank → ℝ) ×
              (Fin (P.stab + G.left.framingIso.extra + m) → ℝ) from M₁.toFun (s.old a))
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) s.old a v, w, c) =
        (show ((Fin (k + 1 + n) → ℝ) × (Fin ξ.amb → ℝ) ×
            (Fin (P.stab + G.left.framingIso.extra + m) → ℝ)) →L[ℝ]
            (Fin (k + 1 + n) → ℝ) × (Fin ξ.rank → ℝ) ×
              (Fin (P.stab + G.left.framingIso.extra + m) → ℝ) from
          (G.left.framingIso.middle.stabilize m).toFun a.1) (v, w, c)) :
    ∃ (ψ₁ : C(PS.total, Target (k + 1) n))
      (F₁ : StableFraming (manifoldModel (k + 1 + n)) (η.pullback ψ₁) (R.stab + m))
      (frame₁ : P₁.manifold → (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ))
      (G₁ : NormalPasting P₁ P' ⟨PS.total, ψ₁, R.stab + m, F₁⟩ y'),
      G₁.orient = G.orient ∧ G₁.orient' = G.orient' ∧ G₁.orientR = G.orientR ∧
      (∀ a : PS.tube.complement, a.1 ∉ range PS.tube.toFun →
        ψ₁ (PS.surgery.old a) = R.map a.1) ∧
      (∀ w, ψ₁ (PS.left w) = G.left.fold (P₁.map w)) ∧
      (∀ a : T.complement, a.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold →
        frame₁ (s.old a) = G.left.frame (tubeCutoff T a.1, a.1)) ∧
      (∀ z, frame₁ (s.new z) = ContinuousLinearMap.id ℝ _) ∧
      (∀ a : PS.tube.complement, a.1 ∉ range PS.tube.toFun →
        ∀ (v : Fin (k + 1 + n) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (R.stab + m) → ℝ),
          (show ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
              (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from
            F₁.toFun (PS.surgery.old a))
            (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) PS.surgery.old a v,
              b, u) =
          (show ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
              (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from
            (R.framing.stabilize m).toFun a.1) (v, b, u)) ∧
      ∀ w ∉ (manifoldModel (k + 1 + n)).boundary P₁.manifold,
        ∀ (v : Fin (k + 1 + n) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (R.stab + m) → ℝ),
          (show ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
              (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from
            F₁.toFun (PS.left w))
            (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) PS.left w v, b, u) =
          (G.left.transport.stabilize m).shiftMap P₁.map M₁ frame₁ w (v, b, u) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have interiorT (p) : T.toFun p ∉ (manifoldModel (k + 1 + n)).boundary P.manifold :=
    disjoint_left.1 hT (subset_closure (mem_range_self p))
  have offT (a : P.manifold) (ha : a ∈ (manifoldModel (k + 1 + n)).boundary P.manifold) :
      a ∉ range T.toFun := fun h => disjoint_left.1 hT (subset_closure h) ha
  have so := s.old_isSmoothOpenEmbedding
  have sn := s.new_isSmoothOpenEmbedding
  have sdo := PS.surgery.old_isSmoothOpenEmbedding
  have sdn := PS.surgery.new_isSmoothOpenEmbedding
  have cover (w : P₁.manifold) : w ∈ range s.old ∨ w ∈ range s.new := by
    have : w ∈ range s.old ∪ range s.new := s.covers ▸ mem_univ w
    exact this
  have old_boundary (a : T.complement) := old_mem_boundary_iff s a
  let frame₂ : unitInterval × P₁.manifold →
      (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) := fun p =>
    if h : p.2 ∈ range s.old then G.left.frame (p.1 * tubeCutoff T h.choose.1, h.choose.1)
    else ContinuousLinearMap.id ℝ _
  have frame_old (t : unitInterval) (a : T.complement) :
      frame₂ (t, s.old a) = G.left.frame (t * tubeCutoff T a.1, a.1) := by
    have h : s.old a ∈ range s.old := mem_range_self a
    have e : h.choose = a := so.isOpenEmbedding.injective h.choose_spec
    simp only [frame₂, dite_eq_left h, e]
  have frame_new (t : unitInterval) (z) : frame₂ (t, s.new z) = ContinuousLinearMap.id ℝ _ := by
    by_cases h : s.new z ∈ range s.old
    · obtain ⟨a, ha⟩ := h
      rw [← ha, frame_old]
      obtain ⟨-, x, -, ha'⟩ := (s.old_eq_new a z.1 z.2).1 ha
      have hz : ‖‖(z.1 : EuclideanSpace ℝ (Fin q))‖ • (z.2 : EuclideanSpace ℝ (Fin (r + 1)))‖ ≤
          2 := by
        have h1 : ‖(z.1 : EuclideanSpace ℝ (Fin q))‖ < 1 := mem_ball_zero_iff.1 z.1.2
        have h2 : ‖(z.2 : EuclideanSpace ℝ (Fin (r + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 z.2.2
        rw [norm_smul, norm_norm, h2, mul_one]
        linarith
      have hc : tubeCutoff T a.1 = 0 := by
        rw [ha']
        exact tubeCutoff_zero T x _ hz
      have ht : t * tubeCutoff T a.1 = 0 := by
        rw [hc]
        exact Subtype.ext (mul_zero _)
      rw [ht]
      refine G.left.frame_zero a.1 ?_
      rw [ha']
      exact interiorT _
    · exact dite_eq_right h
  have frame_cont : ContinuousOn frame₂
      {p | p.2 ∉ (manifoldModel (k + 1 + n)).boundary P₁.manifold} := by
    rintro ⟨t, w⟩ hw
    refine ContinuousAt.continuousWithinAt ?_
    rcases cover w with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · have ha : a.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold := fun h =>
        hw ((old_boundary a).2 h)
      have oe : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) s.old) :=
        IsOpenEmbedding.id.prodMap so.isOpenEmbedding
      refine (oe.continuousAt_iff (x := (t, a))).1 ?_
      rw [show frame₂ ∘ Prod.map id s.old =
        fun p => G.left.frame (p.1 * tubeCutoff T p.2.1, p.2.1) from
          funext fun p => frame_old p.1 p.2]
      have hg : Continuous fun p : unitInterval × T.complement =>
          (p.1 * tubeCutoff T p.2.1, p.2.1) :=
        (continuous_fst.mul ((tubeCutoff T).continuous.comp
          (continuous_subtype_val.comp continuous_snd))).prodMk
            (continuous_subtype_val.comp continuous_snd)
      have ho : IsOpen {p : unitInterval × P.manifold |
          p.2 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold} :=
        (((manifoldModel (k + 1 + n)).isClosed_boundary (M := P.manifold) (n := ∞)
          hn).preimage continuous_snd).isOpen_compl
      exact ContinuousAt.comp (g := G.left.frame) (G.left.continuousOn_frame.continuousAt
        (ho.mem_nhds (by exact ha))) hg.continuousAt
    · refine (continuousAt_const (y := ContinuousLinearMap.id ℝ (Fin (k + 1 + n) → ℝ))).congr ?_
      filter_upwards [(sn.isOpenEmbedding.isOpen_range.preimage continuous_snd).mem_nhds
        (show (t, s.new z) ∈ Prod.snd ⁻¹' range s.new from mem_range_self z)] with p hp
      obtain ⟨z', hz'⟩ := hp
      rw [show p = (p.1, s.new z') from Prod.ext rfl hz'.symm, frame_new]
  have frame_det (t : unitInterval) (w : P₁.manifold)
      (hw : w ∉ (manifoldModel (k + 1 + n)).boundary P₁.manifold) : (frame₂ (t, w)).det ≠ 0 := by
    rcases cover w with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · rw [frame_old]
      exact G.left.det_frame _ a.1 fun h => hw ((old_boundary a).2 h)
    · rw [frame_new]
      change LinearMap.det (LinearMap.id : (Fin (k + 1 + n) → ℝ) →ₗ[ℝ] _) ≠ 0
      rw [LinearMap.det_id]
      exact one_ne_zero
  have frame_zero (w : P₁.manifold)
      (hw : w ∉ (manifoldModel (k + 1 + n)).boundary P₁.manifold) :
      frame₂ (0, w) = ContinuousLinearMap.id ℝ _ := by
    rcases cover w with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · rw [frame_old, show (0 : unitInterval) * tubeCutoff T a.1 = 0 from Subtype.ext (zero_mul _)]
      exact G.left.frame_zero a.1 fun h => hw ((old_boundary a).2 h)
    · exact frame_new _ _
  let frame₁ := fun w => frame₂ (1, w)
  let ql : C(P₁.manifold ⊕ P'.manifold, PS.total) :=
    ⟨Sum.elim PS.left PS.right, PS.left.continuous.sumElim PS.right.continuous⟩
  have qs : Surjective ql := fun z => by
    have : z ∈ range PS.left ∪ range PS.right := PS.range_union ▸ mem_univ z
    rcases this with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact ⟨Sum.inl w, hw⟩
    · exact ⟨Sum.inr w, hw⟩
  have hq : IsQuotientMap ql := ql.continuous.isClosedMap.isQuotientMap ql.continuous qs
  let gq : C(P₁.manifold ⊕ P'.manifold, Target (k + 1) n) :=
    ⟨Sum.elim (fun w => G.left.fold (P₁.map w)) fun w => R.map (G.right.incl w),
      (G.left.fold.continuous.comp P₁.map.continuous).sumElim
        (R.map.continuous.comp G.right.incl.continuous)⟩
  have seam (p p') (h : PS.left p = PS.right p') : G.left.fold (P₁.map p) = R.map (G.right.incl p') := by
    obtain ⟨x, hx, hx'⟩ := (PS.eq_iff p p').1 h
    rw [hx, map_old _ (offT _ (G.face_mem x)), ← G.left.map_incl, hx']
    exact congrArg R.map ((G.eq_iff _ _).2 ⟨x, rfl, rfl⟩)
  have factors : FactorsThrough gq ql := by
    rintro (a | a) (b | b) h
    · rw [PS.injective_left (show PS.left a = PS.left b from h)]
    · exact seam a b h
    · exact (seam b a (show PS.left b = PS.right a from h.symm)).symm
    · rw [PS.injective_right (show PS.right a = PS.right b from h)]
  let ψ₁ := hq.lift gq factors
  have ψq (x) : ψ₁ (ql x) = gq x :=
    DFunLike.congr_fun (hq.lift_comp gq factors) x
  have ψl (w) : ψ₁ (PS.left w) = G.left.fold (P₁.map w) := ψq (Sum.inl w)
  have ψr (w) : ψ₁ (PS.right w) = R.map (G.right.incl w) := ψq (Sum.inr w)
  have trange : range PS.tube.toFun = G.left.incl '' range T.toFun := by
    rw [show PS.tube.toFun = G.left.incl ∘ T.toFun from funext PS.tube_apply, range_comp]
  have tclosure : closure (range PS.tube.toFun) ⊆ G.left.incl '' closure (range T.toFun) := by
    rw [trange]
    exact closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image G.left.incl.continuous).isClosed
  have far_map (a : PS.tube.complement) (ha : a.1 ∉ range PS.tube.toFun) :
      ψ₁ (PS.surgery.old a) = R.map a.1 := by
    have : a.1 ∈ range G.left.incl ∪ range G.right.incl := G.range_union ▸ mem_univ _
    rcases this with ⟨a₀, h₀⟩ | ⟨w, hw⟩
    · have h₁ : a₀ ∉ range T.toFun := fun h => ha (trange ▸ h₀ ▸ mem_image_of_mem _ h)
      have h₂ : a₀ ∈ T.complement := fun ⟨x, hx⟩ => h₁ ⟨_, hx⟩
      have e : PS.surgery.old a = PS.left (s.old ⟨a₀, h₂⟩) :=
        (congrArg PS.surgery.old (Subtype.ext h₀.symm)).trans (PS.left_old ⟨a₀, h₂⟩).symm
      rw [e, ψl, map_old _ h₁, ← G.left.map_incl]
      exact congrArg R.map h₀
    · have e : PS.surgery.old a = PS.right w :=
        (congrArg PS.surgery.old (Subtype.ext hw.symm)).trans (PS.right_old w).symm
      rw [e, ψr]
      exact congrArg R.map hw
  let D := G.left.transport.stabilize m
  let Sid := D.shiftFraming P₁.map M₁ (fun _ => ContinuousLinearMap.id ℝ (Fin (k + 1 + n) → ℝ))
    continuous_const fun _ => bijective_id
  let F₁f : (w : P₁.manifold) → ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) ×
      (Fin (R.stab + m) → ℝ)) →L[ℝ] (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) ×
      (Fin (R.stab + m) → ℝ) := fun w =>
    ((frame₁ w).prodMap (ContinuousLinearMap.id ℝ
      ((Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ)))).comp (Sid.toFun w)
  have F₁f_eq (w v b u) : F₁f w (v, b, u) = D.shiftMap P₁.map M₁ frame₁ w (v, b, u) := rfl
  set A₁ : Set P₁.manifold := ((manifoldModel (k + 1 + n)).boundary P₁.manifold)ᶜ with hA₁
  have oA₁ : IsOpen A₁ :=
    ((manifoldModel (k + 1 + n)).isClosed_boundary (M := P₁.manifold) (n := ∞) hn).isOpen_compl
  have F₁f_cont : ContinuousOn (fun z : TangentBundle (manifoldModel (k + 1 + n)) P₁.manifold ×
      (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ) =>
        F₁f z.1.proj (show Fin (k + 1 + n) → ℝ from z.1.2, z.2.1, z.2.2))
      {z | z.1.proj ∈ A₁} := by
    have hf : ContinuousOn frame₁ A₁ :=
      frame_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun w hw => hw
    have hy := Sid.continuous
    have hf' : ContinuousOn (fun z : TangentBundle (manifoldModel (k + 1 + n)) P₁.manifold ×
        (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ) => frame₁ z.1.proj) {z | z.1.proj ∈ A₁} :=
      hf.comp ((FiberBundle.continuous_proj (Fin (k + 1 + n) → ℝ)
        (TangentSpace (manifoldModel (k + 1 + n)))).comp continuous_fst).continuousOn
          fun z hz => hz
    exact (hf'.clm_apply (continuous_fst.comp hy).continuousOn).prodMk
      (continuous_snd.comp hy).continuousOn
  obtain ⟨G₁f, G₁L, G₁app, G₁cont⟩ := Normal.exists_pushFraming
    (J := manifoldModel (k + 1 + n)) (M := P₁.manifold) (Z := PS.total)
    (Ψ := PS.left) (A := A₁) oA₁ (fun w hw => PS.isLocalDiffeomorphAt_left w hw)
    PS.injective_left.injOn F₁f F₁f_cont
  set A₂ : Set PS.tube.complement := {a | a.1 ∉ closure (range PS.tube.toFun)} with hA₂
  have oA₂ : IsOpen A₂ := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
  let F₂f : (a : PS.tube.complement) → ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) ×
      (Fin (R.stab + m) → ℝ)) →L[ℝ] (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) ×
      (Fin (R.stab + m) → ℝ) := fun a => (R.framing.stabilize m).toFun a.1
  have F₂f_cont : ContinuousOn (fun z : TangentBundle (manifoldModel (k + 1 + n))
      PS.tube.complement × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ) =>
        F₂f z.1.proj (show Fin (k + 1 + n) → ℝ from z.1.2, z.2.1, z.2.2))
      {z | z.1.proj ∈ A₂} := by
    refine Continuous.continuousOn ?_
    have ht : Continuous (tangentMap (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n))
        (Subtype.val : PS.tube.complement → R.manifold)) :=
      (contMDiff_subtype_val (I := manifoldModel (k + 1 + n)) (M := R.manifold)
        (U := PS.tube.complement) (n := ∞)).continuous_tangentMap (by simp)
    refine ((R.framing.stabilize m).continuous.comp
      ((ht.comp continuous_fst).prodMk continuous_snd)).congr fun z => ?_
    have e : tangentMap (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n))
        (Subtype.val : PS.tube.complement → R.manifold) z.1 = ⟨z.1.proj.1, z.1.2⟩ := by
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      change mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n))
        (Subtype.val : PS.tube.complement → R.manifold) z.1.proj z.1.2 = z.1.2
      rw [Normal.mfderiv_opens_val]
      rfl
    change (R.framing.stabilize m).toFun (tangentMap (manifoldModel (k + 1 + n))
      (manifoldModel (k + 1 + n)) (Subtype.val : PS.tube.complement → R.manifold) z.1).proj
      ((tangentMap (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n))
        (Subtype.val : PS.tube.complement → R.manifold) z.1).2, z.2) = _
    rw [e]
    rfl
  obtain ⟨G₂f, G₂L, G₂app, G₂cont⟩ := Normal.exists_pushFraming
    (J := manifoldModel (k + 1 + n)) (M := PS.tube.complement) (Z := PS.total)
    (Ψ := PS.surgery.old) (A := A₂) oA₂ (fun a _ => sdo.isLocalDiffeomorph a)
    sdo.isOpenEmbedding.injective.injOn F₂f F₂f_cont
  set O₁ := PS.left '' A₁ with hO₁
  set O₂ := PS.surgery.old '' A₂ with hO₂
  have oO₁ : IsOpen O₁ := isOpen_image_of_isLocalDiffeomorphAt
    (I := manifoldModel (k + 1 + n)) (J := manifoldModel (k + 1 + n)) oA₁
    fun w hw => PS.isLocalDiffeomorphAt_left w hw
  have oO₂ : IsOpen O₂ := sdo.isOpenEmbedding.isOpenMap _ oA₂
  have new_int (z) : s.new z ∈ A₁ := fun h =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h
      (((sn.isLocalDiffeomorph z).isInteriorPoint_iff hn).1 BoundarylessManifold.isInteriorPoint)
  have lift_closure (a : PS.tube.complement) (ha : a.1 ∈ G.left.incl '' closure (range T.toFun)) :
      ∃ (a₀ : T.complement), G.left.incl a₀.1 = a.1 ∧
        a₀.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold := by
    obtain ⟨a₀, h₀, h₁⟩ := ha
    refine ⟨⟨a₀, fun ⟨x, hx⟩ => a.2 ⟨x, ?_⟩⟩, h₁, disjoint_left.1 hT h₀⟩
    change PS.tube.toFun (x, 0) = a.1
    rw [PS.tube_apply, ← h₁]
    exact congrArg G.left.incl hx
  have union (z : PS.total) : z ∈ O₁ ∨ z ∈ O₂ := by
    have : z ∈ range PS.surgery.old ∪ range PS.surgery.new := PS.surgery.covers ▸ mem_univ z
    rcases this with ⟨a, rfl⟩ | ⟨y, rfl⟩
    · by_cases ha : a ∈ A₂
      · exact Or.inr ⟨a, ha, rfl⟩
      · obtain ⟨a₀, h₀, h₁⟩ := lift_closure a (tclosure (not_not.1 ha))
        refine Or.inl ⟨s.old a₀, fun h => h₁ ((old_boundary a₀).1 h), ?_⟩
        rw [PS.left_old]
        exact congrArg PS.surgery.old (Subtype.ext h₀)
    · exact Or.inl ⟨s.new y, new_int y, PS.left_new y⟩
  let ι : T.complement → PS.tube.complement := fun a => ⟨G.left.incl a.1, PS.mem_left a⟩
  have ι_diff (a : T.complement) (ha : a.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold) :
      IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ ι a := by
    have h₂ := (isLocalDiffeomorphAt_opensVal T.complement a).comp
      (manifoldModel (k + 1 + n)) _ (G.left.isLocalDiffeomorphAt_incl a.1 ha)
    exact isLocalDiffeomorphAt_opens_codRestrict h₂ PS.tube.complement PS.mem_left
  have ι_deriv (a : T.complement) (ha : a.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold)
      (v : Fin (k + 1 + n) → ℝ) :
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ι a v :
        Fin (k + 1 + n) → ℝ) =
      mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) G.left.incl a.1 v := by
    have h₁ := mfderiv_comp (I := manifoldModel (k + 1 + n)) (I' := manifoldModel (k + 1 + n))
      (I'' := manifoldModel (k + 1 + n)) a
      (g := (Subtype.val : PS.tube.complement → R.manifold)) (f := ι)
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt hn)
      ((ι_diff a ha).mdifferentiableAt hn)
    have h₂ := mfderiv_comp (I := manifoldModel (k + 1 + n)) (I' := manifoldModel (k + 1 + n))
      (I'' := manifoldModel (k + 1 + n)) a (g := G.left.incl)
      (f := (Subtype.val : T.complement → P.manifold))
      ((G.left.isLocalDiffeomorphAt_incl a.1 ha).mdifferentiableAt hn)
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt hn)
    rw [Normal.mfderiv_opens_val] at h₁ h₂
    exact DFunLike.congr_fun (h₁.symm.trans h₂) v
  have chain (a : T.complement) (ha : a.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold)
      (v : Fin (k + 1 + n) → ℝ) :
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) PS.left (s.old a)
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) s.old a v) :
        Fin (k + 1 + n) → ℝ) =
      mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) PS.surgery.old (ι a)
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) G.left.incl a.1 v) := by
    have hw : s.old a ∈ A₁ := fun h => ha ((old_boundary a).1 h)
    have h₁ := mfderiv_comp (I := manifoldModel (k + 1 + n)) (I' := manifoldModel (k + 1 + n))
      (I'' := manifoldModel (k + 1 + n)) a (g := PS.left) (f := s.old)
      ((PS.isLocalDiffeomorphAt_left _ hw).mdifferentiableAt hn)
      ((so.isLocalDiffeomorph a).mdifferentiableAt hn)
    have h₂ := mfderiv_comp (I := manifoldModel (k + 1 + n)) (I' := manifoldModel (k + 1 + n))
      (I'' := manifoldModel (k + 1 + n)) a (g := PS.surgery.old) (f := ι)
      ((sdo.isLocalDiffeomorph (ι a)).mdifferentiableAt hn) ((ι_diff a ha).mdifferentiableAt hn)
    have e : PS.left ∘ s.old = PS.surgery.old ∘ ι := funext PS.left_old
    rw [e] at h₁
    refine (DFunLike.congr_fun (h₁.symm.trans h₂) v).trans ?_
    exact congrArg (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n))
      PS.surgery.old (ι a)) (ι_deriv a ha v)
  have incl_surj (a : P.manifold) (ha : a ∉ (manifoldModel (k + 1 + n)).boundary P.manifold)
      (v : Fin (k + 1 + n) → ℝ) : ∃ ξv : Fin (k + 1 + n) → ℝ,
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) G.left.incl a ξv :
        Fin (k + 1 + n) → ℝ) = v :=
    ((G.left.isLocalDiffeomorphAt_incl a ha).mfderivToContinuousLinearEquiv hn).surjective v
  have key (a : T.complement) (ha : a.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold)
      (haT : a.1 ∉ range T.toFun) (v : Fin (k + 1 + n) → ℝ) (b : Fin η.amb → ℝ)
      (u : Fin (R.stab + m) → ℝ) :
      F₁f (s.old a)
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) s.old a v, b, u) =
        F₂f (ι a)
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) G.left.incl a.1 v,
            b, u) := by
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := (appendStab R.stab m).surjective u
    have hfr : frame₁ (s.old a) = G.left.frame (1, a.1) := by
      refine (frame_old 1 a).trans ?_
      rw [tubeCutoff_one T a.1 haT, show (1 : unitInterval) * 1 = 1 from Subtype.ext (one_mul _)]
    have hR := (G.left.framing_incl_transport a.1 ha v b u₁).trans
      (G.left.transport.shiftMap_apply P.map G.left.framingIso.middle (fun w => G.left.frame (1, w)) a.1 v b u₁)
    let y := G.left.transport.coefficientMap P.map G.left.framingIso.middle a.1
      (v, G.left.transport.shift (P.map a.1) b, u₁)
    have hC : D.coefficientMap P₁.map M₁ (s.old a)
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) s.old a v,
          D.shift (P₁.map (s.old a)) b, appendStab R.stab m (u₁, u₂)) =
        (y.1, y.2.1, appendStab R.stab m (y.2.2, u₂)) := by
      have h1 : D.coefficientMap P₁.map M₁ (s.old a)
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) s.old a v,
            D.shift (P₁.map (s.old a)) b, appendStab R.stab m (u₁, u₂)) =
          D.coefficientMap P.map (G.left.framingIso.middle.stabilize m) a.1
            (v, D.shift (P.map a.1) b, appendStab R.stab m (u₁, u₂)) := by
        refine (D.coefficientMap_apply _ _ _ _ _ _).trans
          (Eq.trans ?_ (D.coefficientMap_apply _ _ _ _ _ _).symm)
        rw [map_old a haT]
        set p := D.inverse (P.map a.1) (D.shift (P.map a.1) b, appendStab R.stab m (u₁, u₂))
        exact congrArg (fun z => (z.1, D.regroup z.2)) (far a haT v p.1 p.2)
      exact h1.trans (G.left.transport.stabilize_coefficientMap P.map m G.left.framingIso.middle a.1 v _
        u₁ u₂)
    have h2 : F₁f (s.old a)
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) s.old a v, b,
          appendStab R.stab m (u₁, u₂)) =
        (G.left.frame (1, a.1) y.1, G.left.transport.rankCast y.2.1, appendStab R.stab m (y.2.2, u₂)) := by
      refine (F₁f_eq _ _ _ _).trans ((D.shiftMap_apply P₁.map M₁ frame₁ _ _ _ _).trans ?_)
      rw [hC, hfr]
      rfl
    refine h2.trans (Eq.symm ?_)
    change (R.framing.stabilize m).toFun (G.left.incl a.1)
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) G.left.incl a.1 v, b,
        appendStab R.stab m (u₁, u₂)) = _
    refine (Normal.stabilize_apply R.framing m _ _ _ _).trans ?_
    have c1 : appendStab R.stab m (u₁, u₂) ∘ Fin.castAdd m = u₁ := by
      funext i
      rw [appendStab_eq_append]
      exact Fin.append_left _ _ i
    have c2 : appendStab R.stab m (u₁, u₂) ∘ Fin.natAdd R.stab = u₂ := by
      funext i
      rw [appendStab_eq_append]
      exact Fin.append_right _ _ i
    rw [c1, c2, appendStab_eq_append]
    exact congrArg (fun z => (z.1, z.2.1, Fin.append z.2.2 u₂)) hR
  have agree (z : PS.total) (h₁ : z ∈ O₁) (h₂ : z ∈ O₂) : G₁f z = G₂f z := by
    obtain ⟨w, hw, hz⟩ := h₁
    obtain ⟨a, ha, hz'⟩ := h₂
    have har : a.1 ∉ range PS.tube.toFun := fun h => ha (subset_closure h)
    rcases cover w with ⟨a₀, rfl⟩ | ⟨y, rfl⟩
    · have e : a = ι a₀ :=
        sdo.isOpenEmbedding.injective (hz'.trans (hz.symm.trans (PS.left_old a₀)))
      have ha₀ : a₀.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold := fun h =>
        hw ((old_boundary a₀).2 h)
      have haT : a₀.1 ∉ range T.toFun := fun h => har (by
        rw [e, trange]
        exact mem_image_of_mem _ h)
      refine ContinuousLinearMap.ext fun x => ?_
      obtain ⟨v, b, u⟩ := x
      obtain ⟨v', hv'⟩ := (sdo.isLocalDiffeomorph (ι a₀) |>.mfderivToContinuousLinearEquiv
        hn).surjective v
      obtain ⟨ξv, hξ⟩ := incl_surj a₀.1 ha₀ v'
      have ev : v = mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n))
          PS.surgery.old (ι a₀)
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) G.left.incl a₀.1 ξv) := by
        rw [show (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) G.left.incl a₀.1 ξv :
          Fin (k + 1 + n) → ℝ) = v' from hξ]
        exact hv'.symm
      have l1 := G₁app (s.old a₀) hw (mfderiv (manifoldModel (k + 1 + n))
        (manifoldModel (k + 1 + n)) s.old a₀ ξv) b u
      have l2 := G₂app (ι a₀) (e ▸ ha) (mfderiv (manifoldModel (k + 1 + n))
        (manifoldModel (k + 1 + n)) G.left.incl a₀.1 ξv) b u
      rw [chain a₀ ha₀, ← ev, hz] at l1
      have e2 : PS.surgery.old (ι a₀) = z := e ▸ hz'
      rw [← ev, e2] at l2
      exact l1.trans ((key a₀ ha₀ haT ξv b u).trans l2.symm)
    · have e : PS.surgery.old a = PS.surgery.new y := hz'.trans (hz.symm.trans (PS.left_new y))
      obtain ⟨-, x, -, hx⟩ := (PS.surgery.old_eq_new a y.1 y.2).1 e
      exact (har (hx ▸ mem_range_self _)).elim
  let Ff : PS.total → ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) ×
      (Fin (R.stab + m) → ℝ)) →L[ℝ] (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) ×
      (Fin (R.stab + m) → ℝ) := fun z => if z ∈ O₁ then G₁f z else G₂f z
  have Ff₁ (z) (h : z ∈ O₁) : Ff z = G₁f z := ite_eq_left h
  have Ff₂ (z) (h : z ∈ O₂) : Ff z = G₂f z := by
    by_cases h' : z ∈ O₁
    · exact (Ff₁ z h').trans (agree z h' h)
    · exact ite_eq_right h'
  let F₁ : StableFraming (manifoldModel (k + 1 + n)) (η.pullback ψ₁) (R.stab + m) :=
    { toFun := Ff
      continuous := by
        refine continuous_iff_continuousAt.2 fun p => ?_
        have pc : Continuous fun p : TangentBundle (manifoldModel (k + 1 + n)) PS.total ×
            (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ) => p.1.proj :=
          (FiberBundle.continuous_proj (Fin (k + 1 + n) → ℝ)
            (TangentSpace (manifoldModel (k + 1 + n)))).comp continuous_fst
        rcases union p.1.proj with h | h
        · refine (G₁cont p h).congr ?_
          filter_upwards [(oO₁.preimage pc).mem_nhds h] with p' hp'
          rw [Ff₁ _ hp']
          rfl
        · refine (G₂cont p h).congr ?_
          filter_upwards [(oO₂.preimage pc).mem_nhds h] with p' hp'
          rw [Ff₂ _ hp']
          rfl
      apply_proj := fun z v w u => by
        change Ff z (v, η.proj (ψ₁ z) w, u) = Ff z (v, w, u)
        rcases union z with h | h
        · obtain ⟨x, hx, rfl⟩ := h
          obtain ⟨L', -, hG⟩ := G₁L x hx
          rw [Ff₁ _ (mem_image_of_mem _ hx), hG, ψl]
          exact congrArg ((frame₁ x).prodMap (ContinuousLinearMap.id ℝ
            ((Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ)))) (Sid.apply_proj x (L'.symm v) w u)
        · obtain ⟨a, ha, rfl⟩ := h
          obtain ⟨L', -, hG⟩ := G₂L a ha
          rw [Ff₂ _ (mem_image_of_mem _ ha), hG, far_map a fun h => ha (subset_closure h)]
          exact (R.framing.stabilize m).apply_proj a.1 (L'.symm v) w u
      bijOn := fun z => by
        change BijOn (Ff z) {p | η.proj (ψ₁ z) p.2.1 = p.2.1} univ
        have move (L' : (Fin (k + 1 + n) → ℝ) ≃L[ℝ] (Fin (k + 1 + n) → ℝ))
            (Q : (Fin η.amb → ℝ) → Prop) :
            BijOn (L'.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
              ((Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)))) {p | Q p.2.1} {p | Q p.2.1} := by
          refine ⟨fun p hp => hp, fun p _ p' _ h => ?_, fun p hp => ?_⟩
          · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
            exact Prod.ext (L'.symm.injective e1) e2
          · refine ⟨(L' p.1, p.2), hp, Prod.ext ?_ rfl⟩
            exact L'.symm_apply_apply p.1
        rcases union z with h | h
        · obtain ⟨x, hx, rfl⟩ := h
          obtain ⟨L', -, hG⟩ := G₁L x hx
          rw [Ff₁ _ (mem_image_of_mem _ hx), hG, ψl]
          have hfr : Bijective (frame₁ x) :=
            ((frame₁ x).toContinuousLinearEquivOfDetNeZero (frame_det 1 x hx)).bijective
          have h1 : BijOn (F₁f x) {p | η.proj (G.left.fold (P₁.map x)) p.2.1 = p.2.1} univ :=
            (Bijective.prodMap hfr (bijective_id (α :=
              (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ)))).bijOn_univ.comp (Sid.bijOn x)
          exact h1.comp (move L' fun w => η.proj (G.left.fold (P₁.map x)) w = w)
        · obtain ⟨a, ha, rfl⟩ := h
          obtain ⟨L', -, hG⟩ := G₂L a ha
          rw [Ff₂ _ (mem_image_of_mem _ ha), hG, far_map a fun h => ha (subset_closure h)]
          exact ((R.framing.stabilize m).bijOn a.1).comp
            (move L' fun w => η.proj (R.map a.1) w = w) }
  have left_formula (w : P₁.manifold) (hw : w ∈ A₁) (v : Fin (k + 1 + n) → ℝ)
      (b : Fin η.amb → ℝ) (u : Fin (R.stab + m) → ℝ) :
      Ff (PS.left w)
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) PS.left w v, b, u) =
        F₁f w (v, b, u) := by
    rw [Ff₁ _ (mem_image_of_mem _ hw)]
    exact G₁app w hw v b u
  have far_formula (a : PS.tube.complement) (ha : a.1 ∉ range PS.tube.toFun)
      (v : Fin (k + 1 + n) → ℝ) (b : Fin η.amb → ℝ) (u : Fin (R.stab + m) → ℝ) :
      Ff (PS.surgery.old a)
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) PS.surgery.old a v,
            b, u) =
        F₂f a (v, b, u) := by
    by_cases h : a ∈ A₂
    · rw [Ff₂ _ (mem_image_of_mem _ h)]
      exact G₂app a h v b u
    · obtain ⟨a₀, h₀, ha₀⟩ := lift_closure a (tclosure (not_not.1 h))
      have e : a = ι a₀ := Subtype.ext h₀.symm
      subst e
      have haT : a₀.1 ∉ range T.toFun := fun h => ha (by
        rw [trange]
        exact mem_image_of_mem _ h)
      obtain ⟨ξv, hξ⟩ := incl_surj a₀.1 ha₀ v
      have hw : s.old a₀ ∈ A₁ := fun h => ha₀ ((old_boundary a₀).1 h)
      have l1 := left_formula (s.old a₀) hw (mfderiv (manifoldModel (k + 1 + n))
        (manifoldModel (k + 1 + n)) s.old a₀ ξv) b u
      rw [chain a₀ ha₀, PS.left_old] at l1
      rw [← hξ]
      exact l1.trans (key a₀ ha₀ haT ξv b u)
  have notRight (w : P'.manifold) : G.right.incl w ∉ range PS.tube.toFun := by
    rw [trange]
    rintro ⟨x, ⟨p, rfl⟩, h⟩
    obtain ⟨y, hy, -⟩ := (G.eq_iff _ _).1 h
    exact interiorT p (hy ▸ G.face_mem y)
  let er := G.right.framingIso.extra
  let Mr := G.right.framingIso.middle
  let Dr := G.right.transport.stabilize m
  have Hr : (P'.framing.stabilize (er + m)).Homotopic
      ((Mr.stabilize m).extendTo (P'.stab + (er + m)) (Nat.add_assoc _ _ _).le) := by
    have h₁ : P'.stab + er ≤ P'.stab + (er + m) := by omega
    have e₁ : P'.framing.stabilize (er + m) =
        (P'.framing.stabilize er).extendTo (P'.stab + (er + m)) h₁ := by
      rw [Normal.StableFraming.stabilize_eq_extendTo, Normal.StableFraming.stabilize_eq_extendTo,
        Normal.StableFraming.extendTo_extendTo]
    have e₂ : (Mr.stabilize m).extendTo (P'.stab + (er + m)) (Nat.add_assoc _ _ _).le =
        Mr.extendTo (P'.stab + (er + m)) h₁ := by
      rw [Normal.StableFraming.stabilize_eq_extendTo, Normal.StableFraming.extendTo_extendTo]
    rw [e₁, e₂]
    exact G.right.framingIso.homotopic.extendTo h₁
  obtain ⟨δ, hδ, hball⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ (x : y'.manifold) (τ : unitInterval),
      (τ : ℝ) < δ → G.collar (x, τ) ∉ closure (range T.toFun) := by
    set K := Prod.snd '' (G.collar ⁻¹' closure (range T.toFun)) with hK
    have Kc : IsClosed K :=
      ((isClosed_closure.preimage G.isSeamCollar.continuous).isCompact.image
        continuous_snd).isClosed
    have h0 : (0 : unitInterval) ∈ Kᶜ := by
      rintro ⟨⟨x, τ⟩, h, hτ⟩
      change τ = 0 at hτ
      subst hτ
      change G.collar (x, 0) ∈ closure (range T.toFun) at h
      rw [G.isSeamCollar.zero] at h
      exact disjoint_left.1 hT h (G.face_mem x)
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 Kc.isOpen_compl 0 h0
    refine ⟨δ, hδ, fun x τ hτ hc => h ?_ ⟨(x, τ), hc, rfl⟩⟩
    change dist (τ : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg τ.2.1]
    exact hτ
  set ε := min (δ / 2) (1 / 2) with hε
  have ε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have ε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have shrink_lt (τ : unitInterval) : (shrinkInterval ε τ : ℝ) < 1 ∧
      (shrinkInterval ε τ : ℝ) < δ := by
    rw [coe_shrinkInterval ε0.le ε1]
    have h1 : ε * τ ≤ ε := mul_le_of_le_one_right ε0.le τ.2.2
    have h2 : ε ≤ δ / 2 := min_le_left _ _
    have h3 : ε ≤ 1 / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have collar_mem (p : y'.manifold × unitInterval) :
      G.collar (p.1, shrinkInterval ε p.2) ∈ T.complement := by
    rintro ⟨x, hx⟩
    exact hball p.1 _ (shrink_lt p.2).2 (subset_closure ⟨_, hx⟩)
  let κ₁ : y'.manifold × unitInterval → P₁.manifold := fun p =>
    s.old ⟨G.collar (p.1, shrinkInterval ε p.2), collar_mem p⟩
  have shrink_cont : Continuous (shrinkInterval ε) :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have κcont : Continuous κ₁ :=
    so.isOpenEmbedding.continuous.comp ((G.isSeamCollar.continuous.comp
      (continuous_fst.prodMk (shrink_cont.comp continuous_snd))).subtype_mk _)
  have seamCollar : IsSeamCollar (y' := y') (P := P₁)
      (fun x => s.old ⟨G.face x, PS.face_mem x⟩) κ₁ := by
    refine ⟨κcont, fun x => ?_, fun p hp p' hp' h => ?_, fun x hx τ hτ => ?_⟩
    · refine congrArg s.old (Subtype.ext ?_)
      have h0 : shrinkInterval ε 0 = 0 := Subtype.ext (by
        rw [coe_shrinkInterval ε0.le ε1]
        exact mul_zero _)
      change G.collar (x, shrinkInterval ε 0) = G.face x
      rw [h0]
      exact G.isSeamCollar.zero x
    · have e := congrArg Subtype.val (so.isOpenEmbedding.injective h)
      have e' := G.isSeamCollar.injOn (show ((shrinkInterval ε p.2 : unitInterval) : ℝ) < 1 from
        (shrink_lt p.2).1) (show ((shrinkInterval ε p'.2 : unitInterval) : ℝ) < 1 from
        (shrink_lt p'.2).1) e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
      have e3 := congrArg (fun t : unitInterval => (t : ℝ)) e2
      simp only [coe_shrinkInterval ε0.le ε1] at e3
      exact Prod.ext e1 (Subtype.ext (mul_left_cancel₀ ε0.ne' e3))
    · have h1 := Normal.isLocalDiffeomorphAt_prodMap
        (show IsLocalDiffeomorphAt (manifoldModel (k + n)) (manifoldModel (k + n)) ∞
          (id : y'.manifold → y'.manifold) x from
          (Diffeomorph.refl (manifoldModel (k + n)) y'.manifold ∞).isLocalDiffeomorph x)
        (isLocalDiffeomorphAt_shrinkInterval ε0 ε1 τ hτ)
      have h2 := h1.comp (manifoldModel (k + 1 + n)) _
        (G.isSeamCollar.isLocalDiffeomorphAt x hx _ (shrink_lt τ).1)
      have h3 := isLocalDiffeomorphAt_opens_codRestrict h2 T.complement collar_mem
      exact h3.comp (manifoldModel (k + 1 + n)) _ (so.isLocalDiffeomorph _)
  have retract : HasRetractNeighbourhoods
      (fun x => s.old ⟨G.face x, PS.face_mem x⟩ : y'.manifold → P₁.manifold) := by
    intro W oW hW
    set W' : Set P.manifold := (Subtype.val '' (s.old ⁻¹' W)) ∩ (closure (range T.toFun))ᶜ with hW'
    have oW' : IsOpen W' := (T.complement.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (oW.preimage so.isOpenEmbedding.continuous)).inter isClosed_closure.isOpen_compl
    have fW' : range G.face ⊆ W' := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨⟨G.face x, PS.face_mem x⟩, hW (mem_range_self x), rfl⟩,
        fun h => disjoint_left.1 hT h (G.face_mem x)⟩
    obtain ⟨N, oN, fN, NW, Hn, H0, Hfix, H1⟩ := G.retract W' oW' fW'
    have Nc (x : N) : (x : P.manifold) ∈ T.complement := by
      obtain ⟨⟨a, -, ha⟩, -⟩ := NW x.2
      exact ha ▸ a.2
    let f : N → P₁.manifold := fun x => s.old ⟨x, Nc x⟩
    have fe : IsOpenEmbedding f := so.isOpenEmbedding.comp
      (IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_subtype_val.subtype_mk _)
        (fun a b h => Subtype.ext (congrArg (fun z : T.complement => (z : P.manifold)) h))
        fun U oU => by
          have e : (fun x : N => (⟨x, Nc x⟩ : T.complement)) '' U =
              Subtype.val ⁻¹' (Subtype.val '' U) := by
            ext z
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x, hx, rfl⟩
            · rintro ⟨x, hx, h⟩
              exact ⟨x, hx, Subtype.ext h⟩
          rw [e]
          exact (oN.isOpenEmbedding_subtypeVal.isOpenMap _ oU).preimage continuous_subtype_val)
    set eh := fe.isEmbedding.toHomeomorph with heh
    have eh_val (x : N) : (eh x : P₁.manifold) = f x := rfl
    have face_f (x : y'.manifold) :
        f ⟨G.face x, fN (mem_range_self x)⟩ = s.old ⟨G.face x, PS.face_mem x⟩ := rfl
    refine ⟨range f, fe.isOpen_range, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, face_f x⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨⟨a, haW, ha⟩, -⟩ := NW x.2
      have e : a = ⟨x, Nc x⟩ := Subtype.ext ha
      change s.old ⟨x, Nc x⟩ ∈ W
      rw [← e]
      exact haW
    · refine ⟨⟨fun p => eh (Hn (p.1, eh.symm p.2)),
        eh.continuous.comp (Hn.continuous.comp (continuous_fst.prodMk
          (eh.symm.continuous.comp continuous_snd)))⟩, fun x => ?_, fun t x hx => ?_,
        fun x => ?_⟩
      · change eh (Hn (0, eh.symm x)) = x
        rw [H0, eh.apply_symm_apply]
      · change eh (Hn (t, eh.symm x)) = x
        have h' : ((eh.symm x : N) : P.manifold) ∈ range G.face := by
          obtain ⟨z, hz⟩ := hx
          have e : f (eh.symm x) = x := by
            rw [← eh_val, eh.apply_symm_apply]
          have e' := congrArg Subtype.val (so.isOpenEmbedding.injective (hz.trans e.symm))
          exact ⟨z, e'⟩
        rw [Hfix t _ h', eh.apply_symm_apply]
      · obtain ⟨z, hz⟩ := H1 (eh.symm x)
        refine ⟨z, ?_⟩
        change _ = f (Hn (1, eh.symm x))
        exact congrArg s.old (Subtype.ext hz)
  refine ⟨ψ₁, F₁, frame₁,
    { left :=
        { incl := PS.left
          isLocalDiffeomorphAt_incl := PS.isLocalDiffeomorphAt_left
          fold := G.left.fold
          homotopic_fold := G.left.homotopic_fold
          map_incl := ψl
          torus_fold := G.left.torus_fold
          coefficient := G.left.coefficient
          stab := R.stab + m
          framing := D.coefficientFraming P₁.map M₁
          framingIso := D.pastingIso P₁.map P₁.framing M₁ e he H
          stab_eq := rfl
          amb_eq := G.left.amb_eq
          rank_eq := G.left.rank_eq
          frame := frame₂
          continuousOn_frame := frame_cont
          frame_zero := frame_zero
          det_frame := frame_det
          shift := G.left.shift
          bijOn_shift := G.left.bijOn_shift
          proj_shift := G.left.proj_shift
          framing_incl := fun w hw v b u => left_formula w hw v b u }
      right :=
        { incl := PS.right
          isLocalDiffeomorphAt_incl := PS.isLocalDiffeomorphAt_right
          fold := G.right.fold
          homotopic_fold := G.right.homotopic_fold
          map_incl := fun w => (ψr w).trans (G.right.map_incl w)
          torus_fold := G.right.torus_fold
          coefficient := G.right.coefficient
          stab := R.stab + m
          framing := Dr.coefficientFraming P'.map (Mr.stabilize m)
          framingIso := Dr.pastingIso P'.map P'.framing (Mr.stabilize m) (er + m)
            (Nat.add_assoc _ _ _).symm Hr
          stab_eq := rfl
          amb_eq := G.right.amb_eq
          rank_eq := G.right.rank_eq
          frame := G.right.frame
          continuousOn_frame := G.right.continuousOn_frame
          frame_zero := G.right.frame_zero
          det_frame := G.right.det_frame
          shift := G.right.shift
          bijOn_shift := G.right.bijOn_shift
          proj_shift := G.right.proj_shift
          framing_incl := ?_ }
      injective_left := PS.injective_left
      injective_right := PS.injective_right
      range_union := PS.range_union
      face := fun x => s.old ⟨G.face x, PS.face_mem x⟩
      face' := G.face'
      face_mem := fun x => (old_boundary _).2 (G.face_mem x)
      face'_mem := G.face'_mem
      eq_iff := PS.eq_iff
      collar := κ₁
      collar' := G.collar'
      isSeamCollar := seamCollar
      isSeamCollar' := G.isSeamCollar'
      retract := retract
      retract' := G.retract'
      face_torus := fun x => by
        rw [map_old _ (offT _ (G.face_mem x))]
        exact G.face_torus x
      orient := G.orient
      orient' := G.orient'
      orientR := G.orientR
      left_compatible := G.left.isShiftCompatible_pastingIso G.orient G.orientR G.left_compatible m
        P₁.stab e he _ (fun _ => rfl) _
      right_compatible := G.right.isShiftCompatible_pastingIso G.orient' G.orientR
        G.right_compatible m P'.stab (er + m) (Nat.add_assoc _ _ _).symm _ (fun _ => rfl) _ },
    rfl, rfl, rfl, far_map, ψl,
    fun a _ => (frame_old 1 a).trans (by
      rw [show (1 : unitInterval) * tubeCutoff T a.1 = tubeCutoff T a.1 from
        Subtype.ext (one_mul _)]),
    fun z => frame_new 1 z, far_formula,
    fun w hw v b u => (left_formula w hw v b u).trans (F₁f_eq w v b u)⟩
  intro w hw v b u
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := (appendStab R.stab m).surjective u
  let a : PS.tube.complement := ⟨G.right.incl w, PS.mem_right w⟩
  have ha1 : a.1 ∉ range PS.tube.toFun := notRight w
  have dR : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) PS.right w v :
      Fin (k + 1 + n) → ℝ) =
      mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) PS.surgery.old a
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) G.right.incl w v) := by
    let j : P'.manifold → PS.tube.complement := fun x => ⟨G.right.incl x, PS.mem_right x⟩
    have jd : IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ j w :=
      isLocalDiffeomorphAt_opens_codRestrict (G.right.isLocalDiffeomorphAt_incl w hw)
        PS.tube.complement PS.mem_right
    have h₁ := mfderiv_comp (I := manifoldModel (k + 1 + n)) (I' := manifoldModel (k + 1 + n))
      (I'' := manifoldModel (k + 1 + n)) w
      (g := (Subtype.val : PS.tube.complement → R.manifold)) (f := j)
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt hn) (jd.mdifferentiableAt hn)
    rw [Normal.mfderiv_opens_val] at h₁
    have h₂ := mfderiv_comp (I := manifoldModel (k + 1 + n)) (I' := manifoldModel (k + 1 + n))
      (I'' := manifoldModel (k + 1 + n)) w (g := PS.surgery.old) (f := j)
      ((sdo.isLocalDiffeomorph (j w)).mdifferentiableAt hn) (jd.mdifferentiableAt hn)
    have e : (PS.right : P'.manifold → PS.total) = PS.surgery.old ∘ j := funext PS.right_old
    rw [e]
    refine (DFunLike.congr_fun h₂ v).trans ?_
    exact congrArg (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n))
      PS.surgery.old a) (DFunLike.congr_fun h₁.symm v)
  have e0 : PS.right w = PS.surgery.old a := PS.right_old w
  have hR := (G.right.framing_incl_transport w hw v b u₁).trans
    (G.right.transport.shiftMap_apply P'.map Mr (fun w => G.right.frame (1, w)) w v b u₁)
  let y := G.right.transport.coefficientMap P'.map Mr w
    (v, G.right.transport.shift (P'.map w) b, u₁)
  have hz : Dr.coefficientMap P'.map (Mr.stabilize m) w
      (v, G.right.shift (P'.map w) b, appendStab R.stab m (u₁, u₂)) =
      (y.1, y.2.1, appendStab R.stab m (y.2.2, u₂)) :=
    G.right.transport.stabilize_coefficientMap P'.map m Mr w v _ u₁ u₂
  have c1 : appendStab R.stab m (u₁, u₂) ∘ Fin.castAdd m = u₁ := by
    funext i
    rw [appendStab_eq_append]
    exact Fin.append_left _ _ i
  have c2 : appendStab R.stab m (u₁, u₂) ∘ Fin.natAdd R.stab = u₂ := by
    funext i
    rw [appendStab_eq_append]
    exact Fin.append_right _ _ i
  have hF : (show ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) × (Fin (R.stab + m) → ℝ)) →L[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin (R.stab + m) → ℝ) from
      Ff (PS.right w))
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) PS.right w v, b,
        appendStab R.stab m (u₁, u₂)) =
      (G.right.frame (1, w) y.1, G.right.transport.rankCast y.2.1,
        appendStab R.stab m (y.2.2, u₂)) := by
    rw [dR, e0]
    refine (far_formula a ha1 _ b _).trans ?_
    change (R.framing.stabilize m).toFun (G.right.incl w)
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) G.right.incl w v, b,
        appendStab R.stab m (u₁, u₂)) = _
    refine (Normal.stabilize_apply R.framing m _ _ _ _).trans ?_
    rw [c1, c2, appendStab_eq_append]
    exact congrArg (fun z => (z.1, z.2.1, Fin.append z.2.2 u₂)) hR
  refine hF.trans ?_
  change _ = (G.right.frame (1, w) (Dr.coefficientMap P'.map (Mr.stabilize m) w
      (v, G.right.shift (P'.map w) b, appendStab R.stab m (u₁, u₂))).1,
    G.right.transport.rankCast (Dr.coefficientMap P'.map (Mr.stabilize m) w
      (v, G.right.shift (P'.map w) b, appendStab R.stab m (u₁, u₂))).2.1,
    (Dr.coefficientMap P'.map (Mr.stabilize m) w
      (v, G.right.shift (P'.map w) b, appendStab R.stab m (u₁, u₂))).2.2)
  rw [hz]

end Novikov.WallSurgery.Tori
