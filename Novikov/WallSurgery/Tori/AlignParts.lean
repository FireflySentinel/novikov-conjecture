module

public import Novikov.WallSurgery.Tori.AlignAlpha
public import Novikov.WallSurgery.Tori.AlignStd
public import Novikov.WallSurgery.Tori.AlignTarget

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem exists_faceFrames {c : Cobordism y y'} {c' : Cobordism y' y''} {m : c.Marking}
    {m' : c'.Marking} {κ : y'.manifold × unitInterval → c.data.2.manifold} (hκ : m.IsFaceCollar κ)
    {κ' : y'.manifold × unitInterval → c'.data.2.manifold} (hκ' : m'.reverse.IsFaceCollar κ')
    (hjm : ∀ q, targetReflection k n (c'.data.2.map (κ' (q, 0))) = c.data.2.map (κ (q, 0))) :
    ∃ (Af : y'.manifold → Frame (FaceModel k n) (Fin c'.data.1.bundle.amb → ℝ)
          (Fin c'.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
            (Fin c'.data.2.stab → ℝ)))
      (Bf : y'.manifold → Frame (FaceModel k n) (Fin c.data.1.bundle.amb → ℝ)
          (Fin c.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
            (Fin c.data.2.stab → ℝ))),
      (∀ q t v u, (Af q).toFun (t, v, u) =
        c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, v, u)) ∧
      (∀ q, (Af q).proj = c'.data.1.bundle.proj (c'.data.2.map (κ' (q, 0)))) ∧
      (∀ q t w u, (Bf q).toFun (t, w, u) =
        (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
            (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).1,
          (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).2)) ∧
      (∀ q, (Bf q).proj =
        c.data.1.bundle.proj (targetReflection k n (c'.data.2.map (κ' (q, 0))))) ∧
      ∀ q₀, ∃ L : y'.manifold → (FaceModel k n ≃L[ℝ] FaceModel k n),
        ContinuousAt (fun q => ((Af q).precomp (L q)).toFun) q₀ ∧
        ContinuousAt (fun q => ((Af q).precomp (L q)).inv) q₀ ∧
        ContinuousAt (fun q => ((Bf q).precomp (L q)).toFun) q₀ ∧
        ContinuousAt (fun q => ((Bf q).precomp (L q)).inv) q₀ := by
  have hic : Continuous fun q => c'.data.2.map (κ' (q, 0)) :=
    c'.data.2.map.continuous.comp (hκ'.continuous.comp (Continuous.prodMk_left 0))
  have hAfE : ∀ q, ∃ F : Frame (FaceModel k n) (Fin c'.data.1.bundle.amb → ℝ)
      (Fin c'.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
        (Fin c'.data.2.stab → ℝ)),
      (∀ t v u, F.toFun (t, v, u) =
        c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, v, u)) ∧
        F.proj = c'.data.1.bundle.proj (c'.data.2.map (κ' (q, 0))) := by
    intro q
    have hD : Bijective (faceDeriv (c := c'.reverse) κ' q) := hκ'.bijective_faceDeriv q
    obtain ⟨Dm, hDm⟩ : ∃ Dm : (FaceModel k n × (Fin c'.data.1.bundle.amb → ℝ) ×
          (Fin c'.data.2.stab → ℝ)) →L[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.amb → ℝ) × (Fin c'.data.2.stab → ℝ),
        ∀ t v u, Dm (t, v, u) = (faceDeriv (c := c'.reverse) κ' q t, v, u) :=
      ⟨(faceDeriv (c := c'.reverse) κ' q).prodMap (ContinuousLinearMap.id ℝ _),
        fun _ _ _ => rfl⟩
    have hDmb : Bijective Dm := by
      have e : ⇑Dm = Prod.map (faceDeriv (c := c'.reverse) κ' q) id :=
        funext fun ⟨t, v, u⟩ => hDm t v u
      rw [e]
      exact hD.prodMap bijective_id
    obtain ⟨FA, hFA⟩ : ∃ FA : (FaceModel k n × (Fin c'.data.1.bundle.amb → ℝ) ×
          (Fin c'.data.2.stab → ℝ)) →L[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) × (Fin c'.data.2.stab → ℝ),
        ∀ p, FA p = c'.data.2.framing.toFun (κ' (q, 0)) (Dm p) :=
      ⟨(show ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.amb → ℝ) ×
          (Fin c'.data.2.stab → ℝ)) →L[ℝ] (Fin (k + 1 + n) → ℝ) ×
            (Fin c'.data.1.bundle.rank → ℝ) × (Fin c'.data.2.stab → ℝ) from
          c'.data.2.framing.toFun (κ' (q, 0))).comp Dm, fun _ => rfl⟩
    have hb : BijOn FA {p | c'.data.1.bundle.proj (c'.data.2.map (κ' (q, 0))) p.2.1 = p.2.1}
        univ := by
      have h₁ : BijOn Dm {p | c'.data.1.bundle.proj (c'.data.2.map (κ' (q, 0))) p.2.1 = p.2.1}
          {p | c'.data.1.bundle.proj (c'.data.2.map (κ' (q, 0))) p.2.1 = p.2.1} := by
        refine ⟨fun ⟨t, v, u⟩ hp => ?_, hDmb.injective.injOn, fun p hp => ?_⟩
        · rw [hDm]
          exact hp
        · obtain ⟨⟨t, v, u⟩, e⟩ := hDmb.surjective p
          refine ⟨(t, v, u), ?_, e⟩
          rw [← e, hDm] at hp
          exact hp
      have h₂ := (c'.data.2.framing.bijOn (κ' (q, 0))).comp h₁
      exact h₂.congr fun p _ => (hFA p).symm
    obtain ⟨F, hF, hFp⟩ := exists_frame FA (c'.data.1.bundle.proj (c'.data.2.map (κ' (q, 0))))
      (fun v => DFunLike.congr_fun (c'.data.1.bundle.idem _) v)
      (fun t v u => by
        rw [hFA, hFA, hDm, hDm]
        exact c'.data.2.framing.apply_proj (κ' (q, 0)) _ v u) hb
    refine ⟨F, fun t v u => ?_, hFp⟩
    rw [hF]
    exact (hFA _).trans (congrArg (c'.data.2.framing.toFun (κ' (q, 0))) (hDm t v u))
  have hBfE : ∀ q, ∃ F : Frame (FaceModel k n) (Fin c.data.1.bundle.amb → ℝ)
      (Fin c.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
        (Fin c.data.2.stab → ℝ)),
      (∀ t w u, F.toFun (t, w, u) =
        (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
            (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).1,
          (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).2)) ∧
        F.proj = c.data.1.bundle.proj (targetReflection k n (c'.data.2.map (κ' (q, 0)))) := by
    intro q
    have hneg : Bijective fun t : FaceModel k n => (t.1, -t.2) :=
      bijective_id.prodMap (Equiv.neg ℝ).bijective
    obtain ⟨Dm, hDm⟩ : ∃ Dm : (FaceModel k n × (Fin c.data.1.bundle.amb → ℝ) ×
          (Fin c.data.2.stab → ℝ)) →L[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.amb → ℝ) × (Fin c.data.2.stab → ℝ),
        ∀ t w u, Dm (t, w, u) = (faceDeriv κ q (t.1, -t.2), w, u) :=
      ⟨((faceDeriv κ q).comp ((ContinuousLinearMap.id ℝ _).prodMap
        (-ContinuousLinearMap.id ℝ ℝ))).prodMap (ContinuousLinearMap.id ℝ _), fun _ _ _ => rfl⟩
    have hDmb : Bijective Dm := by
      have e : ⇑Dm = Prod.map (faceDeriv κ q ∘ fun t : FaceModel k n => (t.1, -t.2)) id :=
        funext fun ⟨t, w, u⟩ => hDm t w u
      rw [e]
      exact ((hκ.bijective_faceDeriv q).comp hneg).prodMap bijective_id
    obtain ⟨Rm, hRm⟩ : ∃ Rm : ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
          (Fin c.data.2.stab → ℝ)) →L[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) × (Fin c.data.2.stab → ℝ),
        ∀ p, Rm p = (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) p.1, p.2) :=
      ⟨(faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))).prodMap
        (ContinuousLinearMap.id ℝ _), fun _ => rfl⟩
    have hRmb : Bijective Rm := by
      have e : ⇑Rm = Prod.map (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))) id :=
        funext hRm
      rw [e]
      exact (faceReflection_bijective _).prodMap bijective_id
    obtain ⟨FB, hFB⟩ : ∃ FB : (FaceModel k n × (Fin c.data.1.bundle.amb → ℝ) ×
          (Fin c.data.2.stab → ℝ)) →L[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) × (Fin c.data.2.stab → ℝ),
        ∀ p, FB p = Rm (c.data.2.framing.toFun (κ (q, 0)) (Dm p)) :=
      ⟨Rm.comp ((show ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.amb → ℝ) ×
          (Fin c.data.2.stab → ℝ)) →L[ℝ] (Fin (k + 1 + n) → ℝ) ×
            (Fin c.data.1.bundle.rank → ℝ) × (Fin c.data.2.stab → ℝ) from
          c.data.2.framing.toFun (κ (q, 0))).comp Dm), fun _ => rfl⟩
    have hpr : (c.data.1.bundle.pullback c.data.2.map).proj (κ (q, 0)) =
        c.data.1.bundle.proj (targetReflection k n (c'.data.2.map (κ' (q, 0)))) :=
      congrArg c.data.1.bundle.proj (hjm q).symm
    have hb : BijOn FB {p | c.data.1.bundle.proj (targetReflection k n
        (c'.data.2.map (κ' (q, 0)))) p.2.1 = p.2.1} univ := by
      have h₁ : BijOn Dm {p | c.data.1.bundle.proj (targetReflection k n
            (c'.data.2.map (κ' (q, 0)))) p.2.1 = p.2.1}
          {p | (c.data.1.bundle.pullback c.data.2.map).proj (κ (q, 0)) p.2.1 = p.2.1} := by
        rw [hpr]
        refine ⟨fun ⟨t, v, u⟩ hp => ?_, hDmb.injective.injOn, fun p hp => ?_⟩
        · rw [hDm]
          exact hp
        · obtain ⟨⟨t, v, u⟩, e⟩ := hDmb.surjective p
          refine ⟨(t, v, u), ?_, e⟩
          rw [← e, hDm] at hp
          exact hp
      have h₂ := hRmb.bijOn_univ.comp ((c.data.2.framing.bijOn (κ (q, 0))).comp h₁)
      exact h₂.congr fun p _ => (hFB p).symm
    obtain ⟨F, hF, hFp⟩ := exists_frame FB
      (c.data.1.bundle.proj (targetReflection k n (c'.data.2.map (κ' (q, 0)))))
      (fun v => DFunLike.congr_fun (c.data.1.bundle.idem _) v)
      (fun t w u => by
        rw [hFB, hFB, hDm, hDm]
        have h₁ := c.data.2.framing.apply_proj (κ (q, 0)) (faceDeriv κ q (t.1, -t.2)) w u
        rw [hpr] at h₁
        exact congrArg Rm h₁) hb
    refine ⟨F, fun t w u => ?_, hFp⟩
    rw [hF]
    exact (hFB _).trans ((congrArg (fun z => Rm (c.data.2.framing.toFun (κ (q, 0)) z))
      (hDm t w u)).trans (hRm _))
  choose Af hAf hAfP using hAfE
  choose Bf hBf hBfP using hBfE
  refine ⟨Af, Bf, hAf, hAfP, hBf, hBfP, fun q₀ => ⟨faceChart y' q₀, ?_⟩⟩
  have hAt : ContinuousAt (fun q => ((Af q).precomp (faceChart y' q₀ q)).toFun) q₀ := by
    refine continuousAt_clm_apply.2 fun ⟨t, v, u⟩ => ?_
    have h₁ := continuousAt_framing_faceDeriv (c := c'.reverse) hκ' c'.data.2.framing q₀ t v u
    exact h₁.congr (Eventually.of_forall fun q => (hAf q (faceChart y' q₀ q t) v u).symm)
  have hBt : ContinuousAt (fun q => ((Bf q).precomp (faceChart y' q₀ q)).toFun) q₀ := by
    refine continuousAt_clm_apply.2 fun ⟨t, w, u⟩ => ?_
    have h₁ := continuousAt_framing_faceDeriv hκ c.data.2.framing q₀ (t.1, -t.2) w u
    have h₂ : Continuous fun q : y'.manifold =>
        faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) :=
      continuous_faceReflection (continuous_subtype_val.comp (continuous_fst.comp
        y'.map.continuous))
    have h₃ := (h₂.continuousAt.clm_apply h₁.fst).prodMk h₁.snd
    refine h₃.congr (Eventually.of_forall fun q => ?_)
    have e : faceChart y' q₀ q (t.1, -t.2) =
        ((faceChart y' q₀ q t).1, -(faceChart y' q₀ q t).2) := by
      unfold faceChart
      split_ifs
      · rfl
      · rfl
    refine Eq.trans ?_ (hBf q (faceChart y' q₀ q t) w u).symm
    dsimp only
    rw [e]
  have hAp : Continuous fun q => (Af q).proj := by
    simp only [hAfP]
    exact c'.data.1.bundle.proj.continuous.comp hic
  have hBp : Continuous fun q => (Bf q).proj := by
    simp only [hBfP]
    exact c.data.1.bundle.proj.continuous.comp ((targetReflection k n).continuous.comp hic)
  exact ⟨hAt, Frame.continuousAt_inv hAt hAp.continuousAt, hBt,
    Frame.continuousAt_inv hBt hBp.continuousAt⟩

theorem exists_stdFrames {X : Type*} [TopologicalSpace X] {N r s a : ℕ}
    (T : C(X, (Fin a → ℝ) →L[ℝ] (Fin r → ℝ))) (P : C(X, (Fin a → ℝ) →L[ℝ] (Fin a → ℝ)))
    (hP : ∀ x v, P x (P x v) = P x v) (hT : ∀ x v, T x (P x v) = T x v)
    (hb : ∀ x, BijOn (T x) {w | P x w = w} univ) :
    ∃ A : X → Frame (Fin N → ℝ) (Fin a → ℝ) (Fin s → ℝ)
        ((Fin N → ℝ) × (Fin r → ℝ) × (Fin s → ℝ)),
      (∀ x t v u, (A x).toFun (t, v, u) = (t, T x v, u)) ∧ (∀ x, (A x).proj = P x) ∧
      Continuous (fun x => (A x).toFun) ∧ Continuous (fun x => (A x).inv) := by
  have hE : ∀ x, ∃ F : Frame (Fin N → ℝ) (Fin a → ℝ) (Fin s → ℝ)
      ((Fin N → ℝ) × (Fin r → ℝ) × (Fin s → ℝ)),
      F.toFun = (ContinuousLinearMap.id ℝ _).prodMap
        ((T x).prodMap (ContinuousLinearMap.id ℝ _)) ∧ F.proj = P x := by
    intro x
    refine exists_frame _ (P x) (hP x) (fun t v u => ?_) ?_
    · change (t, T x (P x v), u) = (t, T x v, u)
      rw [hT]
    · refine ⟨fun _ _ => mem_univ _, fun a₁ h₁ b₁ h₂ hab => ?_, fun c _ => ?_⟩
      · obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 hab
        obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₄
        exact Prod.ext h₃ (Prod.ext ((hb x).injOn h₁ h₂ h₄) h₅)
      · obtain ⟨v, hv, e⟩ := (hb x).surjOn (mem_univ c.2.1)
        exact ⟨(c.1, v, c.2.2), hv, Prod.ext rfl (Prod.ext e rfl)⟩
  choose A hA hAP using hE
  have hAc : Continuous fun x => (A x).toFun := by
    simp only [hA]
    refine continuous_clm_apply.2 fun v => continuous_const.prodMk
      ((T.continuous.clm_apply continuous_const).prodMk continuous_const)
  have hPc : Continuous fun x => (A x).proj := by
    simp only [hAP]
    exact P.continuous
  refine ⟨A, fun x t v u => by rw [hA]; rfl, hAP, hAc, continuous_iff_continuousAt.2 fun x =>
    Frame.continuousAt_inv hAc.continuousAt hPc.continuousAt⟩

def alignJ (N r' s' extra : ℕ) :
    (((Fin N → ℝ) × (Fin r' → ℝ) × (Fin s' → ℝ)) × (Fin extra → ℝ)) ≃L[ℝ]
      (Fin N → ℝ) × (Fin r' → ℝ) × (Fin (s' + extra) → ℝ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr
    ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr (appendStab s' extra))))

def alignK (N r' s' extra r σ : ℕ) (h : r' + (s' + extra) = r + σ) :
    ((Fin N → ℝ) × (Fin r' → ℝ) × (Fin (s' + extra) → ℝ)) ≃L[ℝ]
      (Fin N → ℝ) × (Fin r → ℝ) × (Fin σ → ℝ) :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr ((appendStab r' (s' + extra)).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm)).toContinuousLinearEquiv.trans
      (appendStab r σ).symm))

theorem appendStab_eq_append (i j : ℕ) (q : (Fin i → ℝ) × (Fin j → ℝ)) :
    appendStab i j q = Fin.append q.1 q.2 := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · change Sum.elim q.1 q.2 (finSumFinEquiv.symm (Fin.castAdd j l)) = _
    rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left]
    rfl
  · change Sum.elim q.1 q.2 (finSumFinEquiv.symm (Fin.natAdd i l)) = _
    rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right]
    rfl

theorem append_alignK (N r' s' extra r σ : ℕ) (h : r' + (s' + extra) = r + σ)
    (z : (Fin N → ℝ) × (Fin r' → ℝ) × (Fin (s' + extra) → ℝ)) :
    (alignK N r' s' extra r σ h z).1 = z.1 ∧
      Fin.append (alignK N r' s' extra r σ h z).2.1 (alignK N r' s' extra r σ h z).2.2 =
        Fin.append z.2.1 z.2.2 ∘ Fin.cast h.symm := by
  refine ⟨rfl, ?_⟩
  have hc : ∀ q : Fin (r + σ) → ℝ,
      Fin.append ((appendStab r σ).symm q).1 ((appendStab r σ).symm q).2 = q := fun q => by
    rw [← appendStab_eq_append, (appendStab r σ).apply_symm_apply]
  refine (hc _).trans ?_
  change appendStab r' (s' + extra) (z.2.1, z.2.2) ∘ finCongr h.symm = _
  rw [appendStab_eq_append]
  rfl

section Framing

variable {O : Opens (SmoothCobordism.HandleSphere (k + 1))} {ξ' : Coefficient (k + 1) n O}
  (x' : NormalRep ξ') (η : ProjectionBundle (Target (k + 1) n)) {σ extra : ℕ}
  (P₁ : C(Target (k + 1) n, ((Fin ξ'.bundle.amb → ℝ) × (Fin x'.stab → ℝ) × (Fin extra → ℝ)) →L[ℝ]
    ((Fin ξ'.bundle.amb → ℝ) × (Fin x'.stab → ℝ) × (Fin extra → ℝ))))
  (P₂ : C(Target (k + 1) n, ((Fin η.amb → ℝ) × (Fin σ → ℝ)) →L[ℝ] ((Fin η.amb → ℝ) × (Fin σ → ℝ))))
  (hP₁ : ∀ z p, P₁ z p = (ξ'.bundle.proj z p.1, p.2))
  (hP₂ : ∀ z p, P₂ z p = (η.proj z p.1, p.2)) (Ψ : PIso P₁ P₂)
  (Λ : (((Fin (k + 1 + n) → ℝ) × (Fin ξ'.bundle.rank → ℝ) × (Fin x'.stab → ℝ)) × (Fin extra → ℝ))
    ≃L[ℝ] (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin σ → ℝ))

include hP₁ hP₂ in
theorem exists_pullFraming : ∃ F₀ : StableFraming (manifoldModel (k + 1 + n)) (η.pullback x'.map) σ,
    ∀ p (t : Fin (k + 1 + n) → ℝ) (w : Fin η.amb → ℝ) (e : Fin σ → ℝ), F₀.toFun p (t, w, e) =
      Λ (x'.framing.toFun p (t, (Ψ.inv (x'.map p) (w, e)).1, (Ψ.inv (x'.map p) (w, e)).2.1),
        (Ψ.inv (x'.map p) (w, e)).2.2) := by
  obtain ⟨F₀f, hF₀v⟩ : ∃ F₀f : (p : x'.manifold) →
      ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) × (Fin σ → ℝ)) →L[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin σ → ℝ),
      ∀ p t w e, F₀f p (t, w, e) =
        Λ (x'.framing.toFun p (t, (Ψ.inv (x'.map p) (w, e)).1, (Ψ.inv (x'.map p) (w, e)).2.1),
          (Ψ.inv (x'.map p) (w, e)).2.2) := by
    refine ⟨fun p =>
      let gg : ((Fin (k + 1 + n) → ℝ) × (Fin η.amb → ℝ) × (Fin σ → ℝ)) →L[ℝ]
          ((Fin ξ'.bundle.amb → ℝ) × (Fin x'.stab → ℝ) × (Fin extra → ℝ)) :=
        (Ψ.inv (x'.map p)).comp (ContinuousLinearMap.snd ℝ _ _)
      let Fx : ((Fin (k + 1 + n) → ℝ) × (Fin ξ'.bundle.amb → ℝ) × (Fin x'.stab → ℝ)) →L[ℝ]
          (Fin (k + 1 + n) → ℝ) × (Fin ξ'.bundle.rank → ℝ) × (Fin x'.stab → ℝ) := x'.framing.toFun p
      Λ.toContinuousLinearMap.comp ((Fx.comp ((ContinuousLinearMap.fst ℝ _ _).prod
        (((ContinuousLinearMap.fst ℝ _ _).comp gg).prod ((ContinuousLinearMap.fst ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp gg))))).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp gg))),
      fun _ _ _ _ => rfl⟩
  have hinvP : ∀ z w e, Ψ.inv z (η.proj z w, e) = Ψ.inv z (w, e) := fun z w e => by
    rw [← hP₂ z (w, e)]
    exact Ψ.inv_proj z (w, e)
  have hfib : ∀ z q, ξ'.bundle.proj z (Ψ.inv z q).1 = (Ψ.inv z q).1 := fun z q => by
    have h := Ψ.proj_inv z q
    rw [hP₁] at h
    exact congrArg Prod.fst h
  have hbij : ∀ p, BijOn (F₀f p) {z | η.proj (x'.map p) z.2.1 = z.2.1} univ := by
    intro p
    refine ⟨fun _ _ => mem_univ _, ?_, fun c _ => ?_⟩
    · rintro ⟨t, w, e⟩ h₁ ⟨t₂, w₂, e₂⟩ h₂ heq
      rw [hF₀v, hF₀v] at heq
      obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 (Λ.injective heq)
      have h₆ := (x'.framing.bijOn p).injOn
        (show (t, (Ψ.inv (x'.map p) (w, e)).1, (Ψ.inv (x'.map p) (w, e)).2.1) ∈
          {q : TangentSpace (manifoldModel (k + 1 + n)) p × (Fin ξ'.bundle.amb → ℝ) ×
            (Fin x'.stab → ℝ) | (ξ'.bundle.pullback x'.map).proj p q.2.1 = q.2.1} from
          hfib (x'.map p) _)
        (show (t₂, (Ψ.inv (x'.map p) (w₂, e₂)).1, (Ψ.inv (x'.map p) (w₂, e₂)).2.1) ∈
          {q : TangentSpace (manifoldModel (k + 1 + n)) p × (Fin ξ'.bundle.amb → ℝ) ×
            (Fin x'.stab → ℝ) | (ξ'.bundle.pullback x'.map).proj p q.2.1 = q.2.1} from
          hfib (x'.map p) _) h₄
      obtain ⟨h₇, h₈⟩ := Prod.ext_iff.1 h₆
      obtain ⟨h₈, h₉⟩ := Prod.ext_iff.1 h₈
      have h₁₀ : Ψ.inv (x'.map p) (w, e) = Ψ.inv (x'.map p) (w₂, e₂) :=
        Prod.ext h₈ (Prod.ext h₉ h₅)
      have h₁₁ := congrArg (Ψ.hom (x'.map p)) h₁₀
      rw [Ψ.hom_inv, Ψ.hom_inv, hP₂, hP₂] at h₁₁
      obtain ⟨h₁₂, h₁₃⟩ := Prod.ext_iff.1 h₁₁
      change η.proj (x'.map p) w = w at h₁
      change η.proj (x'.map p) w₂ = w₂ at h₂
      change η.proj (x'.map p) w = η.proj (x'.map p) w₂ at h₁₂
      rw [h₁, h₂] at h₁₂
      exact Prod.ext h₇ (Prod.ext h₁₂ h₁₃)
    · obtain ⟨d, hd⟩ : ∃ d, Λ.symm c = d := ⟨_, rfl⟩
      obtain ⟨⟨t, v, u₁⟩, hv, e₁⟩ := (x'.framing.bijOn p).surjOn (mem_univ
        (show (Fin (k + 1 + n) → ℝ) × (Fin (ξ'.bundle.pullback x'.map).rank → ℝ) ×
          (Fin x'.stab → ℝ) from d.1))
      change ξ'.bundle.proj (x'.map p) v = v at hv
      obtain ⟨z, hz⟩ : ∃ z, Ψ.hom (x'.map p) (v, u₁, d.2) = z := ⟨_, rfl⟩
      have h₁ : Ψ.inv (x'.map p) z = (v, u₁, d.2) := by
        rw [← hz, Ψ.inv_hom, hP₁]
        exact Prod.ext hv rfl
      have h₂ : η.proj (x'.map p) z.1 = z.1 := by
        have h := Ψ.proj_hom (x'.map p) (v, u₁, d.2)
        rw [hz, hP₂] at h
        exact congrArg Prod.fst h
      refine ⟨(t, z.1, z.2), h₂, ?_⟩
      refine (hF₀v p t z.1 z.2).trans ?_
      rw [Prod.mk.eta, h₁]
      refine Eq.trans ?_ (Λ.apply_symm_apply c)
      rw [hd]
      exact congrArg Λ (Prod.ext e₁ rfl)
  refine ⟨{ toFun := F₀f
            continuous := ?_
            apply_proj := fun p (t : Fin (k + 1 + n) → ℝ) (w : Fin η.amb → ℝ) e => by
              change F₀f p (t, η.proj (x'.map p) w, e) = F₀f p (t, w, e)
              rw [hF₀v, hF₀v, hinvP]
            bijOn := hbij }, hF₀v⟩
  have hp : Continuous fun z : TangentBundle (manifoldModel (k + 1 + n)) x'.manifold ×
      (Fin η.amb → ℝ) × (Fin σ → ℝ) => z.1.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_fst
  have hz : Continuous fun z : TangentBundle (manifoldModel (k + 1 + n)) x'.manifold ×
      (Fin η.amb → ℝ) × (Fin σ → ℝ) => Ψ.inv (x'.map z.1.proj) z.2 :=
    (Ψ.inv.continuous.comp (x'.map.continuous.comp hp)).clm_apply continuous_snd
  have h₁ : Continuous fun z : TangentBundle (manifoldModel (k + 1 + n)) x'.manifold ×
      (Fin η.amb → ℝ) × (Fin σ → ℝ) => x'.framing.toFun z.1.proj
        (z.1.2, (Ψ.inv (x'.map z.1.proj) z.2).1, (Ψ.inv (x'.map z.1.proj) z.2).2.1) :=
    x'.framing.continuous.comp (continuous_fst.prodMk
      ((continuous_fst.comp hz).prodMk (continuous_fst.comp (continuous_snd.comp hz))))
  have h₂ := Λ.continuous.comp (h₁.prodMk (continuous_snd.comp (continuous_snd.comp hz)))
  exact h₂.congr fun z => (hF₀v _ _ _ _).symm

include hP₁ hP₂ in
theorem exists_framingIso_of_path (hrank : ξ'.bundle.rank + (x'.stab + extra) = η.rank + σ)
    (F' : StableFraming (manifoldModel (k + 1 + n)) (η.pullback x'.map) σ)
    (u w : C(unitInterval × x'.manifold, ((Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin σ → ℝ))
      →L[ℝ] (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin σ → ℝ)))
    (huw : ∀ p c, u p (w p c) = c) (hwu : ∀ p c, w p (u p c) = c) (hu0 : ∀ x c, u (0, x) c = c)
    (γa γb : C(unitInterval, ((Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin σ → ℝ)) →L[ℝ]
      (Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin σ → ℝ)))
    (hab : ∀ s c, γa s (γb s c) = c) (hba : ∀ s c, γb s (γa s c) = c) (h0 : ∀ c, γa 0 c = c)
    (h1 : ∀ c, γa 1 c = Λ ((alignJ (k + 1 + n) ξ'.bundle.rank x'.stab extra).symm
      ((alignK (k + 1 + n) ξ'.bundle.rank x'.stab extra η.rank σ hrank).symm c)))
    (hF' : ∀ p t w' e, F'.toFun p (t, w', e) = u (1, p)
      (Λ (x'.framing.toFun p (t, (Ψ.inv (x'.map p) (w', e)).1, (Ψ.inv (x'.map p) (w', e)).2.1),
        (Ψ.inv (x'.map p) (w', e)).2.2))) :
    Nonempty (FramingIso x'.framing F') := by
  set J := alignJ (k + 1 + n) ξ'.bundle.rank x'.stab extra with hJ
  set Kc := alignK (k + 1 + n) ξ'.bundle.rank x'.stab extra η.rank σ hrank with hKc
  obtain ⟨bm, hbm⟩ : ∃ bm : C(Target (k + 1) n,
      ((Fin ξ'.bundle.amb → ℝ) × (Fin (x'.stab + extra) → ℝ)) →L[ℝ]
        ((Fin η.amb → ℝ) × (Fin σ → ℝ))),
      ∀ z v e, bm z (v, e) = Ψ.hom z (v, (appendStab x'.stab extra).symm e) :=
    ⟨⟨fun z => (Ψ.hom z).comp ((ContinuousLinearMap.id ℝ (Fin ξ'.bundle.amb → ℝ)).prodMap
      (appendStab x'.stab extra).symm.toContinuousLinearMap),
      Ψ.hom.continuous.clm_comp continuous_const⟩, fun _ _ _ => rfl⟩
  obtain ⟨Msi, hMsi⟩ : ∃ Msi : unitInterval → x'.manifold →
      ((Fin (k + 1 + n) → ℝ) × (Fin ξ'.bundle.rank → ℝ) × (Fin (x'.stab + extra) → ℝ)) →L[ℝ]
      ((Fin (k + 1 + n) → ℝ) × (Fin ξ'.bundle.rank → ℝ) × (Fin (x'.stab + extra) → ℝ)),
      ∀ s p z, Msi s p z = Kc.symm (u (s, p) (γa s (Kc z))) :=
    ⟨fun s p => Kc.symm.toContinuousLinearMap.comp ((u (s, p)).comp ((γa s).comp
      Kc.toContinuousLinearMap)), fun _ _ _ => rfl⟩
  obtain ⟨Mso, hMso⟩ : ∃ Mso : unitInterval → x'.manifold →
      ((Fin (k + 1 + n) → ℝ) × (Fin ξ'.bundle.rank → ℝ) × (Fin (x'.stab + extra) → ℝ)) →L[ℝ]
      ((Fin (k + 1 + n) → ℝ) × (Fin ξ'.bundle.rank → ℝ) × (Fin (x'.stab + extra) → ℝ)),
      ∀ s p z, Mso s p z = Kc.symm (γb s (w (s, p) (Kc z))) :=
    ⟨fun s p => Kc.symm.toContinuousLinearMap.comp ((γb s).comp ((w (s, p)).comp
      Kc.toContinuousLinearMap)), fun _ _ _ => rfl⟩
  have hl : ∀ s p z, Msi s p (Mso s p z) = z := fun s p z => by
    rw [hMsi, hMso, Kc.apply_symm_apply, hab, huw, Kc.symm_apply_apply]
  have hr : ∀ s p z, Mso s p (Msi s p z) = z := fun s p z => by
    rw [hMso, hMsi, Kc.apply_symm_apply, hwu, hba, Kc.symm_apply_apply]
  have hMsic : Continuous fun q : unitInterval × x'.manifold ×
      ((Fin (k + 1 + n) → ℝ) × (Fin ξ'.bundle.rank → ℝ) × (Fin (x'.stab + extra) → ℝ)) =>
        Msi q.1 q.2.1 q.2.2 := by
    have h₁ : Continuous fun q : unitInterval × x'.manifold ×
        ((Fin (k + 1 + n) → ℝ) × (Fin ξ'.bundle.rank → ℝ) × (Fin (x'.stab + extra) → ℝ)) =>
          γa q.1 (Kc q.2.2) :=
      (γa.continuous.comp continuous_fst).clm_apply
        (Kc.continuous.comp (continuous_snd.comp continuous_snd))
    have h₂ := Kc.symm.continuous.comp ((u.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).clm_apply h₁)
    exact h₂.congr fun q => (hMsi _ _ _).symm
  obtain ⟨Fs, hFs⟩ : ∃ Fs : unitInterval → StableFraming (manifoldModel (k + 1 + n))
      (ξ'.bundle.pullback x'.map) (x'.stab + extra),
      ∀ s p z, (Fs s).toFun p z = Msi s p ((x'.framing.stabilize extra).toFun p z) :=
    ⟨fun s =>
      { toFun := fun p => (Msi s p).comp ((x'.framing.stabilize extra).toFun p)
        continuous := hMsic.comp (continuous_const.prodMk (((FiberBundle.continuous_proj _ _).comp
          continuous_fst).prodMk (x'.framing.stabilize extra).continuous))
        apply_proj := fun p v w' e => congrArg (Msi s p)
          ((x'.framing.stabilize extra).apply_proj p v w' e)
        bijOn := fun p => by
          have h : Bijective (Msi s p) :=
            ⟨LeftInverse.injective (hr s p), RightInverse.surjective (hl s p)⟩
          exact h.bijOn_univ.comp ((x'.framing.stabilize extra).bijOn p) }, fun _ _ _ => rfl⟩
  have hF0 : Fs 0 = x'.framing.stabilize extra := by
    refine _root_.Novikov.WallSurgery.Normal.StableFraming.ext_toFun fun p z => ?_
    refine (hFs 0 p z).trans ((hMsi 0 p _).trans ?_)
    rw [h0, hu0]
    exact Kc.symm_apply_apply _
  have hhom : (x'.framing.stabilize extra).Homotopic (Fs 1) := by
    refine ⟨Fs, hF0, rfl, ?_⟩
    have h₁ : Continuous fun q : unitInterval ×
        TangentBundle (manifoldModel (k + 1 + n)) x'.manifold ×
        (Fin ξ'.bundle.amb → ℝ) × (Fin (x'.stab + extra) → ℝ) =>
          (q.1, q.2.1.proj, (x'.framing.stabilize extra).toFun q.2.1.proj (q.2.1.2, q.2.2)) :=
      continuous_fst.prodMk (((FiberBundle.continuous_proj _ _).comp
        (continuous_fst.comp continuous_snd)).prodMk
          ((x'.framing.stabilize extra).continuous.comp continuous_snd))
    exact (hMsic.comp h₁).congr fun q => (hFs _ _ _).symm
  have hkey : ∀ (p : x'.manifold) (t : Fin (k + 1 + n) → ℝ) (v : Fin ξ'.bundle.amb → ℝ)
      (e : Fin (x'.stab + extra) → ℝ), F'.toFun p (t, (bm (x'.map p) (v, e)).1,
        (bm (x'.map p) (v, e)).2) = Kc ((Fs 1).toFun p (t, v, e)) := by
    intro p t v e
    obtain ⟨ue, hue⟩ : ∃ ue, (appendStab x'.stab extra).symm e = ue := ⟨_, rfl⟩
    have h₁ : Ψ.inv (x'.map p) (bm (x'.map p) (v, e)) =
        (ξ'.bundle.proj (x'.map p) v, ue.1, ue.2) := by
      rw [hbm, hue, Ψ.inv_hom, hP₁]
    have h₂ : x'.framing.toFun p (t, ξ'.bundle.proj (x'.map p) v, ue.1) =
        x'.framing.toFun p (t, v, ue.1) := x'.framing.apply_proj p t v ue.1
    have h₃ : (x'.framing.stabilize extra).toFun p (t, v, e) =
        J (x'.framing.toFun p (t, v, ue.1), ue.2) := by
      rw [← hue]
      rfl
    have h₄ : Kc ((Fs 1).toFun p (t, v, e)) =
        u (1, p) (γa 1 (Kc ((x'.framing.stabilize extra).toFun p (t, v, e)))) := by
      exact (congrArg Kc (hFs 1 p _)).trans ((congrArg Kc (hMsi 1 p _)).trans
        (Kc.apply_symm_apply _))
    refine (hF' p t _ _).trans ?_
    rw [Prod.mk.eta, h₁]
    refine Eq.trans ?_ h₄.symm
    refine congrArg (u (1, p)) ?_
    have h₅ : γa 1 (Kc ((x'.framing.stabilize extra).toFun p (t, v, e))) =
        Λ (x'.framing.toFun p (t, v, ue.1), ue.2) := by
      refine (h1 _).trans (congrArg Λ ?_)
      exact (congrArg J.symm (Kc.symm_apply_apply _)).trans ((congrArg J.symm h₃).trans
        (J.symm_apply_apply _))
    rw [h₅]
    exact congrArg (fun z => Λ (z, ue.2)) h₂
  refine ⟨{ extra := extra
            middle := Fs 1
            homotopic := hhom
            rank_add := hrank
            bundleMap := bm
            bijOn_bundleMap := fun z => ?_
            framing_bundleMap := fun p v v₁ e => ?_ }⟩
  · have k₁ : BijOn (fun q : (Fin ξ'.bundle.amb → ℝ) × (Fin (x'.stab + extra) → ℝ) =>
        (q.1, (appendStab x'.stab extra).symm q.2)) {q | ξ'.bundle.proj z q.1 = q.1}
        {q | P₁ z q = q} := by
      refine ⟨fun q hq => ?_, fun a _ b _ h => ?_, fun q hq => ?_⟩
      · change P₁ z _ = _
        rw [hP₁]
        exact Prod.ext hq rfl
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
        exact Prod.ext h₁ ((appendStab x'.stab extra).symm.injective h₂)
      · change P₁ z q = q at hq
        rw [hP₁] at hq
        refine ⟨(q.1, appendStab x'.stab extra q.2), congrArg Prod.fst hq, ?_⟩
        exact Prod.ext rfl ((appendStab x'.stab extra).symm_apply_apply _)
    have k₂ : {q : (Fin η.amb → ℝ) × (Fin σ → ℝ) | P₂ z q = q} = {q | η.proj z q.1 = q.1} := by
      ext q
      change P₂ z q = q ↔ η.proj z q.1 = q.1
      rw [hP₂]
      exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
    rw [← k₂]
    exact ((Ψ.bijOn z).comp k₁).congr fun q _ => (hbm z q.1 q.2).symm
  · have h₁ := hkey p v v₁ e
    change let z := (Fs 1).toFun p (v, v₁, e)
      let pp := bm (x'.map p) (v₁, e)
      let z' := F'.toFun p (v, pp.1, pp.2)
      z'.1 = z.1 ∧ Fin.append z'.2.1 z'.2.2 = Fin.append z.2.1 z.2.2 ∘ Fin.cast hrank.symm
    intro z pp z'
    have h₂ : z' = Kc z := h₁
    rw [h₂]
    exact append_alignK _ _ _ _ _ _ _ _

end Framing

end Novikov.WallSurgery.Tori
