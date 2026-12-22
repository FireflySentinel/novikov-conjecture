module

public import Novikov.WallSurgery.Tori.NormalPasting
public import Novikov.WallSurgery.Tori.PastedTubes
public import Novikov.WallSurgery.Tori.PastedHomology
public import Novikov.WallSurgery.Odd.Relations
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Normal.Pieces
public import Novikov.WallSurgery.Tori.PastedLift
public import Novikov.WallSurgery.Tori.PastedRelations

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall (SU OrientedGroupRing blockMatrix sumSU sumIndex)
open _root_.Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open _root_.Novikov.WallSurgery.Normal
open _root_.Novikov.WallSurgery.Even (Cover Orientation FramingExtendsIn sphereSign framingAt
  IsNormalFrame BundleOrientation surgeryKernel homologyMap_smul_of_equivariant)
open _root_.Novikov.WallSurgery.Odd

theorem exists_mulVec_sumSU_iff {π : Type} [Group π] {w : π →* ℤˣ} {j r r' : ℕ}
    (s : SU w j r) (s' : SU w j r') (x : Fin (r + r') ⊕ Fin (r + r') → OrientedGroupRing w) :
    (∃ y : Fin (r + r') → OrientedGroupRing w,
        x = blockMatrix (sumSU s s').1 *ᵥ Sum.elim y 0) ↔
      (∃ y : Fin r → OrientedGroupRing w,
          x ∘ Sum.map (Fin.castAdd r') (Fin.castAdd r') = blockMatrix s.1 *ᵥ Sum.elim y 0) ∧
        ∃ y : Fin r' → OrientedGroupRing w,
          x ∘ Sum.map (Fin.natAdd r) (Fin.natAdd r) = blockMatrix s'.1 *ᵥ Sum.elim y 0 := by
  have expand : ∀ y : Fin (r + r') → OrientedGroupRing w,
      (blockMatrix (sumSU s s').1 *ᵥ Sum.elim y 0) ∘ sumIndex r r' =
        Sum.elim
          (Sum.elim ((blockMatrix s.1).toBlocks₁₁ *ᵥ (y ∘ Fin.castAdd r'))
            ((blockMatrix s'.1).toBlocks₁₁ *ᵥ (y ∘ Fin.natAdd r)))
          (Sum.elim ((blockMatrix s.1).toBlocks₂₁ *ᵥ (y ∘ Fin.castAdd r'))
            ((blockMatrix s'.1).toBlocks₂₁ *ᵥ (y ∘ Fin.natAdd r))) := by
    intro y
    have h₁ := submatrix_mulVec_equiv (blockMatrix (sumSU s s').1)
      (Sum.elim y 0 ∘ sumIndex r r') (sumIndex r r') (sumIndex r r')
    have h₂ : (Sum.elim y (0 : Fin (r + r') → OrientedGroupRing w) ∘ sumIndex r r') ∘
        (sumIndex r r').symm = Sum.elim y 0 := by
      funext i
      exact congrArg _ ((sumIndex r r').apply_symm_apply i)
    rw [h₂] at h₁
    rw [← h₁]
    have h₃ : (blockMatrix (sumSU s s').1).submatrix (sumIndex r r') (sumIndex r r') =
        _root_.Novikov.Wall.blockSum (blockMatrix s.1) (blockMatrix s'.1) :=
      _root_.Novikov.Wall.val_sumSU s s'
    have h₄ : Sum.elim y (0 : Fin (r + r') → OrientedGroupRing w) ∘ sumIndex r r' =
        Sum.elim (Sum.elim (y ∘ Fin.castAdd r') (y ∘ Fin.natAdd r)) 0 := by
      funext i
      rcases i with (i | i) | (i | i) <;> rfl
    rw [h₃, h₄, _root_.Novikov.Wall.blockSum, fromBlocks_mulVec]
    funext i
    rcases i with (i | i) | (i | i) <;>
      simp [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have one : ∀ {m : ℕ} (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (OrientedGroupRing w))
      (y : Fin m → OrientedGroupRing w),
      M *ᵥ Sum.elim y 0 = Sum.elim (M.toBlocks₁₁ *ᵥ y) (M.toBlocks₂₁ *ᵥ y) := by
    intro m M y
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [fromBlocks_mulVec]
    simp
  have left : ∀ u : Fin (r + r') ⊕ Fin (r + r') → OrientedGroupRing w,
      u ∘ Sum.map (Fin.castAdd r') (Fin.castAdd r') =
        (u ∘ sumIndex r r') ∘ Sum.map Sum.inl Sum.inl := by
    intro u
    funext i
    rcases i with i | i <;> rfl
  have right : ∀ u : Fin (r + r') ⊕ Fin (r + r') → OrientedGroupRing w,
      u ∘ Sum.map (Fin.natAdd r) (Fin.natAdd r) =
        (u ∘ sumIndex r r') ∘ Sum.map Sum.inr Sum.inr := by
    intro u
    funext i
    rcases i with i | i <;> rfl
  have pick : ∀ {α β γ δ : Type} {V : Type} (a : α → V) (b : β → V) (c : γ → V) (d : δ → V),
      Sum.elim (Sum.elim a b) (Sum.elim c d) ∘ Sum.map Sum.inl Sum.inl = Sum.elim a c ∧
        Sum.elim (Sum.elim a b) (Sum.elim c d) ∘ Sum.map Sum.inr Sum.inr = Sum.elim b d := by
    intro α β γ δ V a b c d
    constructor <;> funext i <;> rcases i with i | i <;> rfl
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨⟨y ∘ Fin.castAdd r', ?_⟩, ⟨y ∘ Fin.natAdd r, ?_⟩⟩
    · rw [left, expand, one]
      exact (pick _ _ _ _).1
    · rw [right, expand, one]
      exact (pick _ _ _ _).2
  · rintro ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩
    refine ⟨Fin.append y y', ?_⟩
    have h1 : Fin.append y y' ∘ Fin.castAdd r' = y := funext fun i => Fin.append_left _ _ i
    have h2 : Fin.append y y' ∘ Fin.natAdd r = y' := funext fun i => Fin.append_right _ _ i
    have h := expand (Fin.append y y')
    rw [h1, h2] at h
    rw [left, one] at hy
    rw [right, one] at hy'
    funext i
    obtain ⟨t, rfl⟩ := (sumIndex r r').surjective i
    have e := congrFun h t
    rw [Function.comp_apply] at e
    rw [e]
    rcases t with (t | t) | (t | t)
    · exact congrFun hy (.inl t)
    · exact congrFun hy' (.inl t)
    · exact congrFun hy (.inr t)
    · exact congrFun hy' (.inr t)

section Determinant

variable {k n : ℕ} {ξ η : ProjectionBundle (Target (k + 1) n)}
  {P : NormalMap.{0} ξ (k + 1 + n)} {R : NormalMap.{0} η (k + 1 + n)}
  (S : NormalPastedSide P R)

local notation "U" => targetCover (k + 1) n

theorem NormalPastedSide.det_frame_pos (w : P.manifold)
    (hw : w ∉ (manifoldModel (k + 1 + n)).boundary P.manifold) : 0 < (S.frame (1, w)).det := by
  have hc : Continuous fun t : unitInterval => (S.frame (t, w)).det :=
    ContinuousLinearMap.continuous_det.comp
      (S.continuousOn_frame.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hw)
  have h0 : (S.frame (0, w)).det = 1 := by
    rw [S.frame_zero w hw]
    exact LinearMap.det_id
  refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (S.det_frame 1 w hw).symm
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨1, h.le⟩
    ⟨0, h0.symm ▸ zero_le_one⟩
  exact S.det_frame t w hw ht

theorem NormalPastedSide.sign_det_framingAt
    (ε : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ)
    (εR : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η)
    (hc : IsShiftCompatible S.fold S.framingIso.bundleMap S.shift S.framingIso.rank_add
      S.rank_eq ε εR)
    (w : P.manifold) (hw : w ∉ (manifoldModel (k + 1 + n)).boundary P.manifold)
    (u u' : (targetCover (k + 1) n).space) (hu : (targetCover (k + 1) n).proj u = P.map w)
    (hu' : (targetCover (k + 1) n).proj u' = R.map (S.incl w))
    (h2 : (u' : Disc (k + 1) × (Fin n → ℝ)).2 = (u : Disc (k + 1) × (Fin n → ℝ)).2)
    (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
    (β' : (Fin η.rank → ℝ) →L[ℝ] (Fin η.amb → ℝ))
    (hβ : IsNormalFrame ξ (P.map w) β) (hβ' : IsNormalFrame η (R.map (S.incl w)) β') :
    (εR.sign u' β' : ℤ) * (SignType.sign (LinearMap.det (framingAt R.framing (S.incl w) β')) : ℤ) *
        (SignType.sign (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl
          w : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ)).det : ℤ) =
      (ε.sign u β : ℤ) * (SignType.sign (LinearMap.det (framingAt P.framing w β)) : ℤ) := by
  set x := P.map w with hx
  set t₁ := P.stab + S.framingIso.extra with ht₁
  set D : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
    mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl w with hD
  have hRx : R.map (S.incl w) = S.fold x := S.map_incl w
  have hβ'f : IsNormalFrame η (S.fold x) β' := hRx ▸ hβ'
  let c₂ : (Fin S.coefficient.rank → ℝ) ≃ₗ[ℝ] (Fin η.rank → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (finCongr S.rank_eq)
  let βζ : (Fin S.coefficient.rank → ℝ) →ₗ[ℝ] (Fin S.coefficient.amb → ℝ) :=
    (S.shift x).toLinearMap ∘ₗ β'.toLinearMap ∘ₗ c₂.toLinearMap
  have hζmem : ∀ v, S.coefficient.proj x (βζ v) = βζ v := fun v =>
    (S.bijOn_shift x).mapsTo (hβ'f.2 (c₂ v))
  have hζinj : Injective βζ := by
    intro a b e
    have e' := (S.bijOn_shift x).injOn (hβ'f.2 (c₂ a)) (hβ'f.2 (c₂ b)) e
    exact c₂.injective (hβ'f.1 e')
  have hrange : LinearMap.range βζ = LinearMap.range (S.coefficient.proj x).toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨βζ v, hζmem v⟩
    · rw [S.coefficient.finrank_range, LinearMap.finrank_range_of_inj hζinj, Module.finrank_fin_fun]
  obtain ⟨L, hL⟩ := βζ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hζinj)
  have hBfib : ∀ p : (Fin ξ.rank → ℝ) × (Fin t₁ → ℝ), S.coefficient.proj x (S.framingIso.bundleMap x (β p.1, p.2)).1 =
      (S.framingIso.bundleMap x (β p.1, p.2)).1 := fun p =>
    (S.framingIso.bijOn_bundleMap x).mapsTo (x := (β p.1, p.2)) (hβ.2 p.1)
  have hLβ : ∀ v, S.coefficient.proj x v = v → βζ (L v) = v := by
    intro v hv
    have hm : v ∈ LinearMap.range βζ := hrange ▸ ⟨v, hv⟩
    obtain ⟨a, rfl⟩ := hm
    exact congrArg βζ (DFunLike.congr_fun hL a)
  let Bf : (Fin ξ.rank → ℝ) × (Fin t₁ → ℝ) →ₗ[ℝ] (Fin S.coefficient.amb → ℝ) × (Fin S.stab → ℝ) :=
    (S.framingIso.bundleMap x).toLinearMap ∘ₗ LinearMap.prodMap β.toLinearMap LinearMap.id
  let M : (Fin ξ.rank → ℝ) × (Fin t₁ → ℝ) →ₗ[ℝ] (Fin S.coefficient.rank → ℝ) × (Fin S.stab → ℝ) :=
    LinearMap.prod (L ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ Bf) (LinearMap.snd ℝ _ _ ∘ₗ Bf)
  have hM1 : ∀ p, βζ (M p).1 = (S.framingIso.bundleMap x (β p.1, p.2)).1 := fun p => hLβ _ (hBfib p)
  have hM2 : ∀ p, (M p).2 = (S.framingIso.bundleMap x (β p.1, p.2)).2 := fun _ => rfl
  set N : (Fin ξ.rank → ℝ) × (Fin t₁ → ℝ) →ₗ[ℝ] (Fin ξ.rank → ℝ) × (Fin t₁ → ℝ) :=
    (shiftRegroup S.framingIso.rank_add).symm.toLinearMap ∘ₗ M with hN
  have hsgn : ε.sign u β * εR.sign u' β' * detSign (LinearMap.det N) = 1 :=
    hc u u' h2 (hu'.trans (hRx.trans (congrArg S.fold hu.symm))) β β' (hu.symm ▸ hβ)
      (hu'.symm ▸ hβ') M fun p => by
        rw [hu]
        exact ⟨hM1 p, hM2 p⟩
  let ρ₀ := shiftRegroup S.framingIso.rank_add
  have hNinj : Injective N := by
    intro a b e
    have e' : M a = M b := (ρ₀.symm).injective e
    have h1 : (S.framingIso.bundleMap x (β a.1, a.2)) = (S.framingIso.bundleMap x (β b.1, b.2)) := by
      refine Prod.ext ?_ ?_
      · rw [← hM1, ← hM1, e']
      · rw [← hM2, ← hM2, e']
    have hfib : ∀ p : (Fin ξ.rank → ℝ) × (Fin t₁ → ℝ),
        (β p.1, p.2) ∈ {q : (Fin ξ.amb → ℝ) × (Fin t₁ → ℝ) | ξ.proj x q.1 = q.1} :=
      fun p => hβ.2 p.1
    have h3 := (S.framingIso.bijOn_bundleMap x).injOn (hfib a) (hfib b) h1
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
    exact Prod.ext (hβ.1 h4) h5
  have hNdet : LinearMap.det N ≠ 0 := by
    have hu : IsUnit N := (Module.End.isUnit_iff N).2
      ⟨hNinj, LinearMap.injective_iff_surjective.1 hNinj⟩
    exact (hu.map LinearMap.det).ne_zero
  have hmid : SignType.sign (LinearMap.det (framingAt P.framing w β)) =
      SignType.sign (LinearMap.det (framingAt S.framingIso.middle w β)) := by
    have h1 := sign_det_framingAt_of_stablyHomotopic
      (stablyHomotopic_of_homotopic S.framingIso.homotopic) w β (hx ▸ hβ)
    rwa [det_framingAt_stabilize] at h1
  let E' := Fin (k + 1 + n) → ℝ
  let Aζ : (E' × (Fin S.coefficient.rank → ℝ) × (Fin S.stab → ℝ)) →ₗ[ℝ]
      E' × (Fin S.coefficient.rank → ℝ) × (Fin S.stab → ℝ) :=
    (S.framing.toFun w).toLinearMap ∘ₗ
      LinearMap.prodMap LinearMap.id (LinearMap.prodMap βζ LinearMap.id)
  let ρ : (E' × (Fin ξ.rank → ℝ) × (Fin t₁ → ℝ)) ≃ₗ[ℝ]
      E' × (Fin S.coefficient.rank → ℝ) × (Fin S.stab → ℝ) := (LinearEquiv.refl ℝ E').prodCongr ρ₀
  have hA : ρ.symm.toLinearMap ∘ₗ Aζ ∘ₗ ρ.toLinearMap ∘ₗ LinearMap.prodMap LinearMap.id N =
      framingAt S.framingIso.middle w β := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨v, a, c⟩ := q
    refine ρ.symm_apply_eq.2 ?_
    have eN : ρ (v, N (a, c)) = (v, M (a, c)) :=
      Prod.ext rfl (ρ₀.apply_symm_apply (M (a, c)))
    change Aζ (ρ (v, N (a, c))) = ρ (framingAt S.framingIso.middle w β (v, a, c))
    rw [eN]
    have h := S.framingIso.framing_bundleMap w v (β a) c
    dsimp only at h
    have e1 : (S.framingIso.bundleMap (P.map w) (β a, c)).1 = βζ (M (a, c)).1 :=
      (hM1 (a, c)).symm
    have e2 : (S.framingIso.bundleMap (P.map w) (β a, c)).2 = (M (a, c)).2 := rfl
    rw [e1, e2] at h
    obtain ⟨h₁, h₂⟩ := h
    refine Prod.ext h₁ ?_
    change ((S.framing.toFun w (v, βζ (M (a, c)).1, (M (a, c)).2)).2.1,
      (S.framing.toFun w (v, βζ (M (a, c)).1, (M (a, c)).2)).2.2) =
      ρ₀ (framingAt S.framingIso.middle w β (v, a, c)).2
    refine (appendStab S.coefficient.rank S.stab).injective ?_
    have e3 : (appendStab S.coefficient.rank S.stab) (ρ₀ (framingAt S.framingIso.middle w β (v, a, c)).2) =
        appendStab ξ.rank t₁ (framingAt S.framingIso.middle w β (v, a, c)).2 ∘
          Fin.cast S.framingIso.rank_add.symm := by
      change (appendStab S.coefficient.rank S.stab) ((appendStab S.coefficient.rank S.stab).symm _) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [e3]
    exact (appendStab_apply _ _ _ _).trans (h₂.trans
      (congrArg (· ∘ Fin.cast S.framingIso.rank_add.symm) (appendStab_apply _ _ _ _).symm))
  have hdetA : LinearMap.det Aζ * LinearMap.det N =
      LinearMap.det (framingAt S.framingIso.middle w β) := by
    have e : ρ.symm.toLinearMap ∘ₗ Aζ ∘ₗ ρ.toLinearMap ∘ₗ LinearMap.prodMap LinearMap.id N =
        (ρ.symm.toLinearMap ∘ₗ Aζ ∘ₗ ρ.symm.symm.toLinearMap) ∘ₗ
          LinearMap.prodMap LinearMap.id N := rfl
    rw [← hA, e, LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_prodMap,
      LinearMap.det_id, one_mul]
  let σ₀ : ((Fin S.coefficient.rank → ℝ) × (Fin S.stab → ℝ)) ≃ₗ[ℝ] (Fin η.rank → ℝ) × (Fin R.stab → ℝ) :=
    c₂.prodCongr (LinearEquiv.funCongrLeft ℝ ℝ (finCongr S.stab_eq))
  let σ : (E' × (Fin S.coefficient.rank → ℝ) × (Fin S.stab → ℝ)) ≃ₗ[ℝ]
      E' × (Fin η.rank → ℝ) × (Fin R.stab → ℝ) := (LinearEquiv.refl ℝ E').prodCongr σ₀
  have hR : framingAt R.framing (S.incl w) β' ∘ₗ
      LinearMap.prodMap D.toLinearMap LinearMap.id =
      LinearMap.prodMap (S.frame (1, w)).toLinearMap LinearMap.id ∘ₗ
        (σ.toLinearMap ∘ₗ Aζ ∘ₗ σ.symm.toLinearMap) := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨v, b, c⟩ := q
    let b' : Fin S.coefficient.rank → ℝ := c₂.symm b
    have hb' : c₂ b' = b := c₂.apply_symm_apply b
    have h := S.framing_incl w hw v (β' b) c
    dsimp only at h
    have e1 : S.shift (P.map w) (β' b) = βζ b' := by
      change _ = S.shift x (β' (c₂ b'))
      rw [hb']
    rw [e1] at h
    exact h
  have hdetR : LinearMap.det (framingAt R.framing (S.incl w) β') * D.det =
      (S.frame (1, w)).det * LinearMap.det Aζ := by
    have h := congrArg LinearMap.det hR
    simp only [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
      LinearMap.det_conj] at h
    exact h
  have hfr := S.det_frame_pos w hw
  have hs1 : (SignType.sign (LinearMap.det (framingAt R.framing (S.incl w) β')) : ℤ) *
      (SignType.sign D.det : ℤ) = (SignType.sign (LinearMap.det Aζ) : ℤ) := by
    rw [← signType_coe_mul, hdetR, signType_coe_mul, sign_pos hfr, SignType.coe_one, one_mul]
  have hs2 : (SignType.sign (LinearMap.det Aζ) : ℤ) * (detSign (LinearMap.det N) : ℤ) =
      (SignType.sign (LinearMap.det (framingAt P.framing w β)) : ℤ) := by
    rw [detSign_coe hNdet, ← signType_coe_mul, hdetA, hmid]
  have hu3 : (εR.sign u' β' : ℤ) = (ε.sign u β : ℤ) * (detSign (LinearMap.det N) : ℤ) := by
    have h : ∀ a b c : ℤˣ, a * b * c = 1 → b = a * c := by decide
    rw [← Units.val_mul, ← h _ _ _ hsgn]
  have hsq : (detSign (LinearMap.det N) : ℤ) * (detSign (LinearMap.det N) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  change (εR.sign u' β' : ℤ) * _ * (SignType.sign D.det : ℤ) = _
  rw [mul_assoc, hs1, hu3, ← hs2]
  ring

end Determinant

section Pieces

variable {k n : ℕ}

local notation "U" => targetCover (k + 1) n

structure GluedPiece {m : ℕ} {ξ η : ProjectionBundle (Target (k + 1) n)} (P : NormalMap.{0} ξ m)
    (R : NormalMap.{0} η m)
    (ε : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ)
    (εR : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η) where
  incl : C(P.manifold, R.manifold)
  injective : Injective incl
  isLocalDiffeomorphAt : ∀ w ∉ (manifoldModel m).boundary P.manifold,
    IsLocalDiffeomorphAt (manifoldModel m) (manifoldModel m) ∞ incl w
  lift : C(Cover (targetCover (k + 1) n) P.map, Cover (targetCover (k + 1) n) R.map)
  lift_base : ∀ x, (lift x).1.1 = incl x.1.1
  lift_smul : ∀ (g : FreeAbelian n) x, lift (g • x) = g • lift x
  framed : ∀ (j : ℕ) (f : FramedTube (targetCover (k + 1) n) P.map j),
    IsSmoothOpenEmbedding (tubeModel (j + 1) j) (manifoldModel m) (fun p => (f p).1.1) →
    (∀ p, (manifoldModel m).IsInteriorPoint (f p).1.1) →
    (∃ β : SphereDatum P.map (j + 1), (∀ z, β.sphere z = (f (z, 0)).1.1) ∧
      FramingExtendsIn P.framing (fun p => (f p).1.1) β.disc) →
    ∃ β : SphereDatum R.map (j + 1), (∀ z, β.sphere z = incl (f (z, 0)).1.1) ∧
      FramingExtendsIn R.framing (fun p => incl (f p).1.1) β.disc
  orient : ∀ x : Cover (targetCover (k + 1) n) P.map,
    x.1.1 ∉ (manifoldModel m).boundary P.manifold →
    ∀ (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
      (β' : (Fin η.rank → ℝ) →L[ℝ] (Fin η.amb → ℝ)),
    IsNormalFrame ξ (P.map x.1.1) β → IsNormalFrame η (R.map (incl x.1.1)) β' →
    (εR.sign (lift x).1.2 β' : ℤ) *
        (SignType.sign (LinearMap.det (framingAt R.framing (incl x.1.1) β')) : ℤ) *
        (SignType.sign (mfderiv (manifoldModel m) (manifoldModel m) incl x.1.1 :
          (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).det : ℤ) =
      (ε.sign x.1.2 β : ℤ) * (SignType.sign (LinearMap.det (framingAt P.framing x.1.1 β)) : ℤ)

def NormalPastedSide.piece {ξ η : ProjectionBundle (Target (k + 1) n)}
    {P : NormalMap.{0} ξ (k + 1 + n)} {R : NormalMap.{0} η (k + 1 + n)}
    (S : NormalPastedSide P R) (hi : Injective S.incl)
    (ε : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ)
    (εR : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η)
    (hc : IsShiftCompatible S.fold S.framingIso.bundleMap S.shift S.framingIso.rank_add
      S.rank_eq ε εR) : GluedPiece P R ε εR where
  incl := S.incl
  injective := hi
  isLocalDiffeomorphAt := S.isLocalDiffeomorphAt_incl
  lift := S.coverMap
  lift_base _ := rfl
  lift_smul := S.coverMap_smul
  framed _ f hemb hint hfr := S.framed_incl f hemb hint hfr
  orient x hx β β' hβ hβ' := by
    refine S.sign_det_framingAt ε εR hc x.1.1 hx x.1.2 (S.coverMap x).1.2 x.2.symm ?_ rfl β β'
      hβ hβ'
    exact (S.coverMap x).2.symm

structure GluedData {m : ℕ} {ξ ξ' η : ProjectionBundle (Target (k + 1) n)}
    (P : NormalMap.{0} ξ m) (P' : NormalMap.{0} ξ' m) (R : NormalMap.{0} η m)
    (ε : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ)
    (ε' : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ')
    (εR : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η) where
  left : GluedPiece P R ε εR
  right : GluedPiece P' R ε' εR
  disjoint : ∀ w w', left.incl w = right.incl w' →
    w ∈ (manifoldModel m).boundary P.manifold ∧ w' ∈ (manifoldModel m).boundary P'.manifold
  join : ∀ q : ℕ, 2 ≤ q →
    Bijective fun p : Homology ℤ (Cover (targetCover (k + 1) n) P.map) q ×
        Homology ℤ (Cover (targetCover (k + 1) n) P'.map) q =>
      (inducedMap ℤ left.lift).homologyMap q p.1 + (inducedMap ℤ right.lift).homologyMap q p.2
  joinOff : ∀ (K : Set P.manifold) (K' : Set P'.manifold), IsClosed K → IsClosed K' →
    Disjoint K ((manifoldModel m).boundary P.manifold) →
    Disjoint K' ((manifoldModel m).boundary P'.manifold) → ∀ q : ℕ, 2 ≤ q →
    ∀ (L : Set R.manifold), L = left.incl '' K ∪ right.incl '' K' →
    ∀ (h : ∀ x : Cover (targetCover (k + 1) n) P.map, x.1.1 ∉ K → (left.lift x).1.1 ∉ L)
      (h' : ∀ x : Cover (targetCover (k + 1) n) P'.map, x.1.1 ∉ K' → (right.lift x).1.1 ∉ L),
    Bijective fun p : Homology ℤ (Cover (targetCover (k + 1) n) (offMap P.map K)) q ×
        Homology ℤ (Cover (targetCover (k + 1) n) (offMap P'.map K')) q =>
      (inducedMap ℤ (coverOffOf left.lift K L h)).homologyMap q p.1 +
        (inducedMap ℤ (coverOffOf right.lift K' L h')).homologyMap q p.2

theorem NormalPasting.nonempty_gluedData {ξ ξ' η : ProjectionBundle (Target (k + 1) n)}
    {P : NormalMap.{0} ξ (k + 1 + n)} {P' : NormalMap.{0} ξ' (k + 1 + n)}
    {R : NormalMap.{0} η (k + 1 + n)} {y' : StructureRep k n} (G : NormalPasting P P' R y')
    {m : ℕ} (h : k + 1 + n = m) :
    Nonempty (GluedData (h ▸ P) (h ▸ P') (h ▸ R) G.orient G.orient' G.orientR) := by
  subst h
  refine ⟨
    { left := G.left.piece G.injective_left G.orient G.orientR G.left_compatible
      right := G.right.piece G.injective_right G.orient' G.orientR G.right_compatible
      disjoint := fun w w' e => ?_
      join := fun q hq => G.bijective_homology q hq
      joinOff := fun K K' hK hK' hKb hK'b q hq L hL h h' => ?_ }⟩
  · obtain ⟨v, rfl, rfl⟩ := (G.eq_iff w w').1 e
    exact ⟨G.face_mem v, G.face'_mem v⟩
  · subst hL
    exact G.bijective_homology_off (K := K) (K' := K') hK hK' hKb hK'b q hq

theorem GluedPiece.isFramedTube_lift {j : ℕ} {ξ₀ η : ProjectionBundle (Target (k + 1) n)}
    {A : Set (Target (k + 1) n)} {z : Chains ℤ (targetCover (k + 1) n).space (2 * j + 1)}
    (Q₀ : DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) A ξ₀ j z)
    (Qd : DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) A η j z)
    {ε₀ : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ₀}
    {εR : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η}
    (E₀ : GluedPiece Q₀.toNormalMap Qd.toNormalMap ε₀ εR)
    (h₀ : ∀ (x : Cover (targetCover (k + 1) n) Q₀.map) β, IsNormalFrame ξ₀ (Q₀.map x.1.1) β →
      (Q₀.degreeOne.orientation.sign x : ℤ) = ε₀.sign x.1.2 β *
        (SignType.sign (LinearMap.det (framingAt Q₀.framing x.1.1 β)) : ℤ))
    (hεR : ∀ (x : Cover (targetCover (k + 1) n) Qd.map) β, IsNormalFrame η (Qd.map x.1.1) β →
      (Qd.degreeOne.orientation.sign x : ℤ) = εR.sign x.1.2 β *
        (SignType.sign (LinearMap.det (framingAt Qd.framing x.1.1 β)) : ℤ))
    (t : FramedTube (targetCover (k + 1) n) Q₀.map j)
    (ht : IsFramedTube Q₀.framing Q₀.degreeOne.orientation (oddCoordinates j) t) :
    IsFramedTube Qd.framing Qd.degreeOne.orientation (oddCoordinates j) (E₀.lift.comp t) := by
  have hbase : (fun p => ((E₀.lift.comp t) p).1.1) = fun p => E₀.incl (t p).1.1 :=
    funext fun p => E₀.lift_base (t p)
  have hint : ∀ p, (t p).1.1 ∉ (manifoldModel (2 * j + 1)).boundary Q₀.manifold := fun p h =>
    (manifoldModel (2 * j + 1)).disjoint_interior_boundary.le_bot ⟨ht.isInteriorPoint p, h⟩
  have hld : ∀ p, IsLocalDiffeomorphAt (tubeModel (j + 1) j) (manifoldModel (2 * j + 1)) ∞
      (fun p => E₀.incl (t p).1.1) p := fun p =>
    IsLocalDiffeomorphAt.comp (hf := ht.isSmoothOpenEmbedding.isLocalDiffeomorph p)
      (hg := E₀.isLocalDiffeomorphAt _ (hint p))
  have hemb : IsSmoothOpenEmbedding (tubeModel (j + 1) j) (manifoldModel (2 * j + 1))
      fun p => E₀.incl (t p).1.1 := by
    refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
      (E₀.incl.continuous.comp ht.isSmoothOpenEmbedding.isOpenEmbedding.continuous)
      (E₀.injective.comp ht.isSmoothOpenEmbedding.isOpenEmbedding.injective)
      (isOpenMap_iff_nhds_le.2 fun p => ?_), hld⟩
    obtain ⟨Φ, hp, he⟩ :=
      _root_.Novikov.WallSurgery.Normal.exists_partialDiffeomorph (hld p)
    have h1 : Filter.map (fun p => E₀.incl (t p).1.1) (𝓝 p) = Filter.map Φ.toFun (𝓝 p) :=
      Filter.map_congr (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hp) he)
    rw [h1]
    exact le_of_eq_of_le (congrArg 𝓝 (he hp)) (Φ.toOpenPartialHomeomorph.map_nhds_eq hp).ge
  have hdiff : ∀ a : HandleSphere (j + 1),
      (mfderiv (tubeModel (j + 1) j) (manifoldModel (2 * j + 1))
        (fun p => E₀.incl (t p).1.1) (a, 0) :
        EuclideanSpace ℝ (Fin (j + 1 - 1)) × EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ]
          (Fin (2 * j + 1) → ℝ)) =
      (mfderiv (manifoldModel (2 * j + 1)) (manifoldModel (2 * j + 1)) E₀.incl (t (a, 0)).1.1 :
        (Fin (2 * j + 1) → ℝ) →L[ℝ] (Fin (2 * j + 1) → ℝ)).comp
      (mfderiv (tubeModel (j + 1) j) (manifoldModel (2 * j + 1)) (fun p => (t p).1.1) (a, 0) :
        EuclideanSpace ℝ (Fin (j + 1 - 1)) × EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ]
          (Fin (2 * j + 1) → ℝ)) := fun a =>
    mfderiv_comp (a, (0 : EuclideanSpace ℝ (Fin (j + 1))))
      ((E₀.isLocalDiffeomorphAt _ (hint (a, 0))).mdifferentiableAt (by simp))
      ((ht.isSmoothOpenEmbedding.isLocalDiffeomorph (a, 0)).mdifferentiableAt (by simp))
  refine ⟨by rw [hbase]; exact hemb, fun p => ?_, ?_, fun a => ?_⟩
  · rw [show ((E₀.lift.comp t) p).1.1 = E₀.incl (t p).1.1 from E₀.lift_base (t p)]
    exact ((E₀.isLocalDiffeomorphAt _ (hint p)).isInteriorPoint_iff (by simp)).1
      (ht.isInteriorPoint p)
  · obtain ⟨β, hβ, hF⟩ := E₀.framed j t ht.isSmoothOpenEmbedding ht.isInteriorPoint ht.framed
    refine ⟨β, fun x => (hβ x).trans (E₀.lift_base (t (x, 0))).symm, ?_⟩
    rw [hbase]
    exact hF
  · have h := ht.tubeSign_eq a
    set x := t (a, 0) with hx
    obtain ⟨β, hβ⟩ := exists_isNormalFrame (ξ := ξ₀) (Q₀.map x.1.1)
    obtain ⟨β', hβ'⟩ := exists_isNormalFrame (ξ := η) (Qd.map (E₀.incl x.1.1))
    have ho := E₀.orient x (hint (a, 0)) β β' hβ hβ'
    have hbx : (E₀.lift x).1.1 = E₀.incl x.1.1 := E₀.lift_base x
    have hd := hεR (E₀.lift x) β' (by rw [hbx]; exact hβ')
    rw [hbx] at hd
    rw [← hd, ← h₀ x β hβ] at ho
    set D : (Fin (2 * j + 1) → ℝ) →L[ℝ] (Fin (2 * j + 1) → ℝ) :=
      mfderiv (manifoldModel (2 * j + 1)) (manifoldModel (2 * j + 1)) E₀.incl x.1.1 with hD
    set Df : EuclideanSpace ℝ (Fin (j + 1 - 1)) × EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ]
        (Fin (2 * j + 1) → ℝ) :=
      mfderiv (tubeModel (j + 1) j) (manifoldModel (2 * j + 1)) (fun p => (t p).1.1) (a, 0)
      with hDf
    let σ : (Fin (2 * j + 1) → ℝ) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin (j + 1)) :=
      ((oddCoordinates j).symm.trans (tubeSplitEquiv j)).toLinearEquiv
    set Mf : Module.End ℝ (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin (j + 1))) :=
      σ.toLinearMap ∘ₗ Df.toLinearMap with hMf
    have e : (tubeSplit j ∘ₗ (oddCoordinates j).symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (D.comp Df).toLinearMap : Module.End ℝ (EuclideanSpace ℝ (Fin j) ×
          EuclideanSpace ℝ (Fin (j + 1)))) =
        (σ.toLinearMap ∘ₗ D.toLinearMap ∘ₗ σ.symm.toLinearMap) ∘ₗ Mf := by
      refine LinearMap.ext fun v => ?_
      change σ (D (Df v)) = σ (D (σ.symm (σ (Df v))))
      rw [σ.symm_apply_apply]
    have hdet : LinearMap.det ((σ.toLinearMap ∘ₗ D.toLinearMap ∘ₗ σ.symm.toLinearMap) ∘ₗ Mf) =
        D.det * LinearMap.det Mf := by
      rw [LinearMap.det_comp, LinearMap.det_conj]
    change (Qd.degreeOne.orientation.sign ((E₀.lift.comp t) (a, 0)) : ℤ) * sphereSign j a *
      (SignType.sign (LinearMap.det (tubeSplit j ∘ₗ
        (oddCoordinates j).symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (mfderiv (tubeModel (j + 1) j) (manifoldModel (2 * j + 1))
          (fun p => ((E₀.lift.comp t) p).1.1) (a, 0) :
            EuclideanSpace ℝ (Fin (j + 1 - 1)) × EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ]
              (Fin (2 * j + 1) → ℝ)).toLinearMap :
          Module.End ℝ (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin (j + 1))))) : ℤ) = 1
    have hD' : (mfderiv (tubeModel (j + 1) j) (manifoldModel (2 * j + 1))
        (fun p => ((E₀.lift.comp t) p).1.1) (a, 0) :
        EuclideanSpace ℝ (Fin (j + 1 - 1)) × EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ]
          (Fin (2 * j + 1) → ℝ)) = D.comp Df := by
      rw [hbase]
      exact hdiff a
    change (Q₀.degreeOne.orientation.sign x : ℤ) * sphereSign j a *
      (SignType.sign (LinearMap.det Mf) : ℤ) = 1 at h
    rw [hD', e, hdet, signType_coe_mul]
    change (Qd.degreeOne.orientation.sign (E₀.lift x) : ℤ) * sphereSign j a *
      ((SignType.sign D.det : ℤ) * (SignType.sign (LinearMap.det Mf) : ℤ)) = 1
    rw [← h, ← ho]
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_right_comm _ _ _))

theorem isTubeSystem_disjoint_boundary {j : ℕ} {ξ₀ : ProjectionBundle (Target (k + 1) n)}
    {A : Set (Target (k + 1) n)} {z : Chains ℤ (targetCover (k + 1) n).space (2 * j + 1)}
    {Q₀ : DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) A ξ₀ j z}
    {m : ℕ} {t : Fin m → FramedTube (targetCover (k + 1) n) Q₀.map j} (ht : Q₀.IsTubeSystem t) :
    (∀ i p, (t i p).1.1 ∉ (manifoldModel (2 * j + 1)).boundary Q₀.manifold) ∧
      Disjoint (coreUnion t) ((manifoldModel (2 * j + 1)).boundary Q₀.manifold) ∧
        IsClosed (coreUnion t) := by
  have h : ∀ i p, (t i p).1.1 ∉ (manifoldModel (2 * j + 1)).boundary Q₀.manifold :=
    fun i p h => (manifoldModel (2 * j + 1)).disjoint_interior_boundary.le_bot
      ⟨(ht.framed i).isInteriorPoint p, h⟩
  refine ⟨h, disjoint_left.2 fun w hw hb => ?_, ?_⟩
  · obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hw
    exact h i _ hb
  · exact isClosed_iUnion_of_finite fun i => (isCompact_range
      (((ht.framed i).isSmoothOpenEmbedding.isOpenEmbedding.continuous).comp
        (continuous_id.prodMk continuous_const))).isClosed

theorem surgeryKernel_eq_top_of_target {j : ℕ} (hj : 1 ≤ j) {M : Type} [TopologicalSpace M]
    (φ : C(M, Target (k + 1) n)) :
    surgeryKernel (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) φ j = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun y => ?_
  have : Subsingleton (Homology ℤ (targetCover (k + 1) n).space j) := by
    have : ContractibleSpace (targetCover (k + 1) n).space :=
      inferInstanceAs (ContractibleSpace (Disc (k + 1) × (Fin n → ℝ)))
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact Chains.subsingleton_of_contractible ℤ i
  change (inducedMap ℤ (_root_.Novikov.WallSurgery.Even.Cover.map (targetCover (k + 1) n)
    φ)).homologyMap j y = 0
  exact Subsingleton.elim _ _

theorem homologyMap_mem_span_coreClass {j m m' : ℕ} {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] {φ : C(M, Target (k + 1) n)} {ψ : C(N, Target (k + 1) n)}
    (l : C(Cover (targetCover (k + 1) n) φ, Cover (targetCover (k + 1) n) ψ))
    (hl : ∀ (γ : FreeAbelian n) x, l (γ • x) = γ • l x)
    (t : Fin m → FramedTube (targetCover (k + 1) n) φ j)
    (g : Fin m' → FramedTube (targetCover (k + 1) n) ψ j) (e : Fin m → Fin m')
    (he : ∀ i, g (e i) = l.comp (t i))
    (htop : ⊤ = Submodule.span (OrientedGroupRing (1 : FreeAbelian n →* ℤˣ))ᵐᵒᵖ
      (range fun i => (sphereImage ((t i).comp (coreSphere j)) :
        Homology ℤ (Cover (targetCover (k + 1) n) φ) j)))
    (y : Homology ℤ (Cover (targetCover (k + 1) n) φ) j) :
    (inducedMap ℤ l).homologyMap j y ∈ Submodule.span
      (OrientedGroupRing (1 : FreeAbelian n →* ℤˣ))ᵐᵒᵖ
      (range fun i => (sphereImage ((g i).comp (coreSphere j)) :
        Homology ℤ (Cover (targetCover (k + 1) n) ψ) j)) := by
  let lm : Homology ℤ (Cover (targetCover (k + 1) n) φ) j
      →ₗ[(OrientedGroupRing (1 : FreeAbelian n →* ℤˣ))ᵐᵒᵖ]
      Homology ℤ (Cover (targetCover (k + 1) n) ψ) j :=
    { toFun := (inducedMap ℤ l).homologyMap j
      map_add' := map_add _
      map_smul' := fun a x => homologyMap_smul_of_equivariant l hl j a x }
  have hle : (⊤ : Submodule (OrientedGroupRing (1 : FreeAbelian n →* ℤˣ))ᵐᵒᵖ
      (Homology ℤ (Cover (targetCover (k + 1) n) φ) j)).map lm ≤
      Submodule.span (OrientedGroupRing (1 : FreeAbelian n →* ℤˣ))ᵐᵒᵖ
        (range fun i => (sphereImage ((g i).comp (coreSphere j)) :
          Homology ℤ (Cover (targetCover (k + 1) n) ψ) j)) := by
    rw [htop, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨e i, ?_⟩
    change sphereImage ((g (e i)).comp (coreSphere j)) =
      (inducedMap ℤ l).homologyMap j (sphereImage ((t i).comp (coreSphere j)))
    rw [he]
    unfold sphereImage
    rw [ContinuousMap.comp_assoc, inducedMap_comp, ChainMap.homologyMap_comp]
    rfl
  exact hle (Submodule.mem_map_of_mem Submodule.mem_top)

theorem GluedData.hasMatrix_sum {j : ℕ} (hj : 2 ≤ j)
    {ξ ξ' η : ProjectionBundle (Target (k + 1) n)}
    {A : Set (Target (k + 1) n)}
    {z : Chains ℤ (targetCover (k + 1) n).space (2 * j + 1)}
    (Q : DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) A ξ j z)
    (Q' : DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) A ξ' j z)
    (Qd : DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) A η j z)
    {ε : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ}
    {ε' : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ'}
    {εR : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η}
    (E : GluedData Q.toNormalMap Q'.toNormalMap Qd.toNormalMap ε ε' εR)
    (hε : ∀ (x : Cover (targetCover (k + 1) n) Q.map) β, IsNormalFrame ξ (Q.map x.1.1) β →
      (Q.degreeOne.orientation.sign x : ℤ) = ε.sign x.1.2 β *
        (SignType.sign (LinearMap.det (framingAt Q.framing x.1.1 β)) : ℤ))
    (hε' : ∀ (x : Cover (targetCover (k + 1) n) Q'.map) β, IsNormalFrame ξ' (Q'.map x.1.1) β →
      (Q'.degreeOne.orientation.sign x : ℤ) = ε'.sign x.1.2 β *
        (SignType.sign (LinearMap.det (framingAt Q'.framing x.1.1 β)) : ℤ))
    (hεR : ∀ (x : Cover (targetCover (k + 1) n) Qd.map) β, IsNormalFrame η (Qd.map x.1.1) β →
      (Qd.degreeOne.orientation.sign x : ℤ) = εR.sign x.1.2 β *
        (SignType.sign (LinearMap.det (framingAt Qd.framing x.1.1 β)) : ℤ))
    {r r' : ℕ} (s : SU (1 : FreeAbelian n →* ℤˣ) j r) (s' : SU (1 : FreeAbelian n →* ℤˣ) j r')
    (hs : Q.HasMatrix s) (hs' : Q'.HasMatrix s') : Qd.HasMatrix (sumSU s s') := by
  rw [DegreeOneNormalMap.hasMatrix_iff] at hs hs' ⊢
  obtain ⟨f, hf, hsp, hrel⟩ := hs
  obtain ⟨f', hf', hsp', hrel'⟩ := hs'
  let g : Fin (r + r') → FramedTube (targetCover (k + 1) n) Qd.map j :=
    Fin.append (fun i => E.left.lift.comp (f i)) (fun i => E.right.lift.comp (f' i))
  have hgl : ∀ i, g (Fin.castAdd r' i) = E.left.lift.comp (f i) := fun i => Fin.append_left _ _ i
  have hgr : ∀ i, g (Fin.natAdd r i) = E.right.lift.comp (f' i) := fun i => Fin.append_right _ _ i
  have hg : Qd.IsTubeSystem g := by
    refine ⟨fun i => ?_, fun i i' hii => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hgl]
        exact E.left.isFramedTube_lift Q Qd hε hεR (f i) (hf.framed i)
      · rw [hgr]
        exact E.right.isFramedTube_lift Q' Qd hε' hεR (f' i) (hf'.framed i)
    · have hlr : ∀ i i', Disjoint (range fun p => (g (Fin.castAdd r' i) p).1.1)
          (range fun p => (g (Fin.natAdd r i') p).1.1) := by
        intro i i'
        refine disjoint_left.2 ?_
        rintro q ⟨p, rfl⟩ ⟨p', e⟩
        change (g (Fin.natAdd r i') p').1.1 = (g (Fin.castAdd r' i) p).1.1 at e
        rw [hgl, hgr] at e
        change (E.right.lift (f' i' p')).1.1 = (E.left.lift (f i p)).1.1 at e
        rw [E.left.lift_base, E.right.lift_base] at e
        exact (isTubeSystem_disjoint_boundary hf).1 i p (E.disjoint _ _ e.symm).1
      revert hii
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i' <;> intro hii
      · refine disjoint_left.2 ?_
        rintro q ⟨p, rfl⟩ ⟨p', e⟩
        change (g (Fin.castAdd r' i') p').1.1 = (g (Fin.castAdd r' i) p).1.1 at e
        rw [hgl, hgl] at e
        change (E.left.lift (f i' p')).1.1 = (E.left.lift (f i p)).1.1 at e
        rw [E.left.lift_base, E.left.lift_base] at e
        exact disjoint_left.1 (hf.disjoint fun h => hii (congrArg _ h)) (mem_range_self p)
          ⟨p', E.left.injective e⟩
      · exact hlr i i'
      · exact (hlr i' i).symm
      · refine disjoint_left.2 ?_
        rintro q ⟨p, rfl⟩ ⟨p', e⟩
        change (g (Fin.natAdd r i') p').1.1 = (g (Fin.natAdd r i) p).1.1 at e
        rw [hgr, hgr] at e
        change (E.right.lift (f' i' p')).1.1 = (E.right.lift (f' i p)).1.1 at e
        rw [E.right.lift_base, E.right.lift_base] at e
        exact disjoint_left.1 (hf'.disjoint fun h => hii (congrArg _ h)) (mem_range_self p)
          ⟨p', E.right.injective e⟩
  refine ⟨g, hg, ?_, fun x => ?_⟩
  · have h1 : ⊤ = Submodule.span (OrientedGroupRing (1 : FreeAbelian n →* ℤˣ))ᵐᵒᵖ
        (range (coreClass f)) := (surgeryKernel_eq_top_of_target (by omega) Q.map).symm.trans hsp
    have h2 : ⊤ = Submodule.span (OrientedGroupRing (1 : FreeAbelian n →* ℤˣ))ᵐᵒᵖ
        (range (coreClass f')) := (surgeryKernel_eq_top_of_target (by omega) Q'.map).symm.trans hsp'
    refine (surgeryKernel_eq_top_of_target (by omega) Qd.map).trans
      (le_antisymm (fun y _ => ?_) le_top)
    obtain ⟨⟨a, b⟩, rfl⟩ := (E.join j hj).2 y
    exact add_mem
      (homologyMap_mem_span_coreClass E.left.lift E.left.lift_smul f g (Fin.castAdd r') hgl h1 a)
      (homologyMap_mem_span_coreClass E.right.lift E.right.lift_smul f' g (Fin.natAdd r) hgr h2 b)
  · have hK := (isTubeSystem_disjoint_boundary hf).2
    have hK' := (isTubeSystem_disjoint_boundary hf').2
    have hL : coreUnion g = E.left.incl '' coreUnion f ∪ E.right.incl '' coreUnion f' := by
      ext q
      constructor
      · intro hq
        obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hq
        revert a
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro a _
        · have hm : (f i (a, 0)).1.1 ∈ coreUnion f := mem_iUnion.2 ⟨i, a, rfl⟩
          have hq : E.left.incl (f i (a, 0)).1.1 = (g (Fin.castAdd r' i) (a, 0)).1.1 := by
            rw [hgl]
            exact (E.left.lift_base _).symm
          refine Or.inl ?_
          change (g (Fin.castAdd r' i) (a, 0)).1.1 ∈ E.left.incl '' coreUnion f
          rw [← hq]
          exact mem_image_of_mem E.left.incl hm
        · have hm : (f' i (a, 0)).1.1 ∈ coreUnion f' := mem_iUnion.2 ⟨i, a, rfl⟩
          have hq : E.right.incl (f' i (a, 0)).1.1 = (g (Fin.natAdd r i) (a, 0)).1.1 := by
            rw [hgr]
            exact (E.right.lift_base _).symm
          refine Or.inr ?_
          change (g (Fin.natAdd r i) (a, 0)).1.1 ∈ E.right.incl '' coreUnion f'
          rw [← hq]
          exact mem_image_of_mem E.right.incl hm
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hw
          refine mem_iUnion.2 ⟨Fin.castAdd r' i, a, ?_⟩
          change (g (Fin.castAdd r' i) (a, 0)).1.1 = _
          rw [hgl]
          exact E.left.lift_base _
        · obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hw
          refine mem_iUnion.2 ⟨Fin.natAdd r i, a, ?_⟩
          change (g (Fin.natAdd r i) (a, 0)).1.1 = _
          rw [hgr]
          exact E.right.lift_base _
    have hl : ∀ x : Cover (targetCover (k + 1) n) Q.map, x.1.1 ∉ coreUnion f →
        (E.left.lift x).1.1 ∉ coreUnion g := by
      intro x hx hc
      rw [E.left.lift_base, hL] at hc
      rcases hc with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
      · exact hx (E.left.injective e ▸ hw)
      · exact disjoint_left.1 hK'.1 hw (E.disjoint x.1.1 w e.symm).2
    have hr : ∀ x : Cover (targetCover (k + 1) n) Q'.map, x.1.1 ∉ coreUnion f' →
        (E.right.lift x).1.1 ∉ coreUnion g := by
      intro x hx hc
      rw [E.right.lift_base, hL] at hc
      rcases hc with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
      · exact disjoint_left.1 hK.1 hw (E.disjoint w x.1.1 e).1
      · exact hx (E.right.injective e ▸ hw)
    have hbij := E.joinOff (coreUnion f) (coreUnion f') hK.2 hK'.2 hK.1 hK'.1 j hj (coreUnion g)
      hL hl hr
    have key := relationsOff_append (1 : FreeAbelian n →* ℤˣ) E.left.lift E.right.lift
      E.left.lift_smul E.right.lift_smul f f' g hgl hgr hl hr hbij hf.boundary_notMem
      hf'.boundary_notMem hg.boundary_notMem x
    refine key.trans ?_
    exact (and_congr (hrel _) (hrel' _)).trans (exists_mulVec_sumSU_iff s s' x).symm

theorem NormalPasting.hasMatrix_sum (h : 5 ≤ k + n) {j : ℕ} (h₁ : k + 1 + n = 2 * j + 1)
    {ξ ξ' η : ProjectionBundle (Target (k + 1) n)} {P : NormalMap.{0} ξ (k + 1 + n)}
    {P' : NormalMap.{0} ξ' (k + 1 + n)} {R : NormalMap.{0} η (k + 1 + n)} {y' : StructureRep k n}
    (G : NormalPasting P P' R y') {A : Set (Target (k + 1) n)}
    {z : Chains ℤ (targetCover (k + 1) n).space (2 * j + 1)}
    (Q : DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) A ξ j z)
    (Q' : DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) A ξ' j z)
    (Qd : DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) A η j z)
    (hQ : Q.toNormalMap = h₁ ▸ P) (hQ' : Q'.toNormalMap = h₁ ▸ P')
    (hQd : Qd.toNormalMap = h₁ ▸ R)
    (hε : ∀ (x : Cover (targetCover (k + 1) n) Q.map) β, IsNormalFrame ξ (Q.map x.1.1) β →
      (Q.degreeOne.orientation.sign x : ℤ) = G.orient.sign x.1.2 β *
        (SignType.sign (LinearMap.det (framingAt Q.framing x.1.1 β)) : ℤ))
    (hε' : ∀ (x : Cover (targetCover (k + 1) n) Q'.map) β, IsNormalFrame ξ' (Q'.map x.1.1) β →
      (Q'.degreeOne.orientation.sign x : ℤ) = G.orient'.sign x.1.2 β *
        (SignType.sign (LinearMap.det (framingAt Q'.framing x.1.1 β)) : ℤ))
    (hεR : ∀ (x : Cover (targetCover (k + 1) n) Qd.map) β, IsNormalFrame η (Qd.map x.1.1) β →
      (Qd.degreeOne.orientation.sign x : ℤ) = G.orientR.sign x.1.2 β *
        (SignType.sign (LinearMap.det (framingAt Qd.framing x.1.1 β)) : ℤ))
    {r r' : ℕ} (s : SU (1 : FreeAbelian n →* ℤˣ) j r) (s' : SU (1 : FreeAbelian n →* ℤˣ) j r')
    (hs : Q.HasMatrix s) (hs' : Q'.HasMatrix s') : Qd.HasMatrix (sumSU s s') := by
  obtain ⟨E⟩ := G.nonempty_gluedData h₁
  rw [← hQ, ← hQ', ← hQd] at E
  exact E.hasMatrix_sum (by omega) Q Q' Qd hε hε' hεR s s' hs hs'

end Pieces

end Novikov.WallSurgery.Tori
