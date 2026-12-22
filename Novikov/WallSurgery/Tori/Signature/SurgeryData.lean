module

public import Novikov.WallSurgery.Tori.Signature.BoxSum
public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Tori.Target

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (closedModel CompactManifold HandleSphere)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)
open HomotopySphere (IsParallelizable)

def appendedOutput {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b s : ℕ} (L : (Fin (a + b) → ℝ) ≃L[ℝ] (Fin a → ℝ) × (Fin b → ℝ))
    (o : X →L[ℝ] E × (Fin a → ℝ) × (Fin s → ℝ)) (γ : X →L[ℝ] (Fin b → ℝ)) :
    X →L[ℝ] E × (Fin (a + b) → ℝ) × (Fin s → ℝ) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp o).prod
    (((L.symm : _ →L[ℝ] _).comp
      (((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp o)).prod γ)).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp o)))

def splitEquiv (a b : ℕ) : (Fin (a + b) → ℝ) ≃L[ℝ] (Fin a → ℝ) × (Fin b → ℝ) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℝ ℝ)).toContinuousLinearEquiv

def doubleEquiv (a q : ℕ) :
    (Fin (a + (q + q)) → ℝ) ≃L[ℝ] (Fin a → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) :=
  (splitEquiv a (q + q)).trans
    ((ContinuousLinearEquiv.refl ℝ (Fin a → ℝ)).prodCongr (splitEquiv q q))

def reindexEquiv {a b : ℕ} (h : a = b) : (Fin a → ℝ) ≃L[ℝ] (Fin b → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm)).toContinuousLinearEquiv

def twistedFrame {a a' b b' q : ℕ} (ha : a' = a + (q + q)) (hb : b' = b + q)
    (β : (Fin b → ℝ) →L[ℝ] (Fin a → ℝ)) (K : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) × (Fin q → ℝ)) :
    (Fin b' → ℝ) →L[ℝ] (Fin a' → ℝ) :=
  ((((doubleEquiv a q).symm.trans (reindexEquiv ha).symm).toContinuousLinearMap).comp
    (β.prodMap K)).comp ((reindexEquiv hb).trans (splitEquiv b q)).toContinuousLinearMap

def doubledFrame {a a' b b' q : ℕ} (ha : a' = a + (q + q)) (hb : b' = b + q)
    (β : (Fin b → ℝ) →L[ℝ] (Fin a → ℝ)) : (Fin b' → ℝ) →L[ℝ] (Fin a' → ℝ) :=
  twistedFrame ha hb β (ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin q → ℝ))

section TwistedFrame

variable {a a' b b' q : ℕ} (ha : a' = a + (q + q)) (hb : b' = b + q)

theorem twistedFrame_apply (β : (Fin b → ℝ) →L[ℝ] (Fin a → ℝ))
    (K : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) × (Fin q → ℝ)) (t : Fin b' → ℝ) :
    twistedFrame ha hb β K t = (reindexEquiv ha).symm ((doubleEquiv a q).symm
      (β (splitEquiv b q (reindexEquiv hb t)).1, K (splitEquiv b q (reindexEquiv hb t)).2)) := rfl

theorem injective_twistedFrame {β : (Fin b → ℝ) →L[ℝ] (Fin a → ℝ)}
    {K : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) × (Fin q → ℝ)} (hβ : Injective β) (hK : Injective K) :
    Injective (twistedFrame ha hb β K) := fun t t' h => by
  rw [twistedFrame_apply, twistedFrame_apply] at h
  have e := (doubleEquiv a q).symm.injective ((reindexEquiv ha).symm.injective h)
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  exact (reindexEquiv hb).injective ((splitEquiv b q).injective (Prod.ext (hβ e₁) (hK e₂)))

theorem exists_twistedFrame_comp (g : (Fin b → ℝ) ≃L[ℝ] (Fin b → ℝ))
    (h : (Fin q → ℝ) ≃L[ℝ] (Fin q → ℝ)) :
    ∃ c : (Fin b' → ℝ) ≃L[ℝ] (Fin b' → ℝ),
      (∀ (β : (Fin b → ℝ) →L[ℝ] (Fin a → ℝ))
        (K : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) × (Fin q → ℝ)),
        twistedFrame ha hb (β.comp g.toContinuousLinearMap) (K.comp h.toContinuousLinearMap) =
          (twistedFrame ha hb β K).comp c.toContinuousLinearMap) ∧
      LinearMap.det c.toContinuousLinearMap.toLinearMap =
        LinearMap.det g.toContinuousLinearMap.toLinearMap *
          LinearMap.det h.toContinuousLinearMap.toLinearMap := by
  set τ := (reindexEquiv hb).trans (splitEquiv b q) with hτ
  refine ⟨(τ.trans (g.prodCongr h)).trans τ.symm, fun β K => ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun t => ?_
    have e : splitEquiv b q (reindexEquiv hb (((τ.trans (g.prodCongr h)).trans τ.symm) t)) =
        (g (splitEquiv b q (reindexEquiv hb t)).1, h (splitEquiv b q (reindexEquiv hb t)).2) :=
      τ.apply_symm_apply _
    change _ = twistedFrame ha hb β K (((τ.trans (g.prodCongr h)).trans τ.symm) t)
    rw [twistedFrame_apply, twistedFrame_apply, e]
    rfl
  · have e : ((τ.trans (g.prodCongr h)).trans τ.symm).toContinuousLinearMap.toLinearMap =
        τ.symm.toLinearEquiv.toLinearMap ∘ₗ
          (g.toContinuousLinearMap.toLinearMap.prodMap h.toContinuousLinearMap.toLinearMap) ∘ₗ
            τ.symm.toLinearEquiv.symm.toLinearMap := rfl
    rw [e, LinearMap.det_conj, LinearMap.det_prodMap]

theorem continuous_twistedFrame {X : Type*} [TopologicalSpace X]
    {β : X → (Fin b → ℝ) →L[ℝ] (Fin a → ℝ)}
    {K : X → (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) × (Fin q → ℝ)} {x : X} (hβ : ContinuousAt β x)
    (hK : ContinuousAt K x) : ContinuousAt (fun y => twistedFrame ha hb (β y) (K y)) x := by
  have h : ContinuousAt (fun y => (β y).prodMap (K y)) x :=
    (ContinuousLinearMap.prodMapL ℝ (Fin b → ℝ) (Fin a → ℝ) (Fin q → ℝ)
      ((Fin q → ℝ) × (Fin q → ℝ))).continuous.continuousAt.comp (hβ.prodMk hK)
  exact (continuousAt_const.clm_comp h).clm_comp continuousAt_const

end TwistedFrame

theorem eventually_bundleSign_eq {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type*}
    [TopologicalSpace Y] {U : _root_.Novikov.WallSurgery.Even.UniversalCover π Y}
    {η : ProjectionBundle Y} (ε : _root_.Novikov.WallSurgery.Even.BundleOrientation w U η)
    (f : U.space → (Fin η.rank → ℝ) →L[ℝ] (Fin η.amb → ℝ)) (u₀ : U.space)
    (hf : ContinuousAt f u₀)
    (hn : ∀ᶠ u in 𝓝 u₀, _root_.Novikov.WallSurgery.Even.IsNormalFrame η (U.proj u) (f u)) :
    ∀ᶠ u in 𝓝 u₀, ε.sign u (f u) = ε.sign u₀ (f u₀) := by
  let S := {p : U.space × ((Fin η.rank → ℝ) →L[ℝ] (Fin η.amb → ℝ)) //
    _root_.Novikov.WallSurgery.Even.IsNormalFrame η (U.proj p.1) p.2}
  have h := ε.isLocallyConstant.eventually_eq (⟨(u₀, f u₀), hn.self_of_nhds⟩ : S)
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  have ht : Tendsto (fun u => (u, f u)) (𝓝 u₀) (𝓝 (u₀, f u₀)) :=
    (continuousAt_id (x := u₀)).prodMk hf
  filter_upwards [ht.eventually h, hn] with u hu hu'
  exact hu ⟨(u, f u), hu'⟩ rfl

structure NormalBox {j n : ℕ} {O : Opens (HandleSphere j)} {ξ : Coefficient j n O}
    (x : NormalRep ξ) (r m : ℕ) where
  dimension : r + (m + 1) = j + n
  manifold : CompactManifold.{0} (closedModel (m + 1))
  disc : HomotopySphere.EvenSurgery.Closing.Disc manifold
  parallelizable : IsParallelizable disc.exterior
  box : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) → x.manifold
  isLocalDiffeomorph_box : IsLocalDiffeomorph
    (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) (manifoldModel (j + n)) ∞ box
  box_eq_iff : ∀ a b, box a = box b ↔ torusMk a.1 = torusMk b.1 ∧ a.2 = b.2
  tube : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) → Target j n
  continuous_tube : Continuous tube
  isOpenMap_tube : IsOpenMap tube
  tube_eq_iff : ∀ a b, tube a = tube b ↔ torusMk a.1 = torusMk b.1 ∧ a.2 = b.2
  map_box : ∀ a, x.map (box a) = tube a
  preimage : ∀ p a, x.map p = tube a → p = box a
  away : ∀ a, tube a ∉ collarImage j n O

namespace NormalBox

variable {j n r m : ℕ} {O : Opens (HandleSphere j)} {ξ : Coefficient j n O} {x : NormalRep ξ}
  (B : NormalBox x r m)

theorem tube_periodic {a b : Fin r → ℝ} (h : torusMk a = torusMk b)
    (v : EuclideanSpace ℝ (Fin (m + 1))) : B.tube (a, v) = B.tube (b, v) :=
  (B.tube_eq_iff _ _).2 ⟨h, rfl⟩

def outside : Set x.manifold := boxOutside B.box

theorem exists_targetProjection
    (P : (Fin (m + 1) → ℝ) →
      ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))
    (Pc : Continuous P) (Pout : ∀ v, 1 / 2 ≤ ‖WithLp.toLp 2 v‖ → ∀ w, P v w = (0, w.2)) :
    ∃ Q : Target j n →
      ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
      Continuous Q ∧ (∀ a, Q (B.tube a) = P (WithLp.ofLp a.2)) ∧
      ∀ z, (∀ a, ‖a.2‖ ≤ 1 → B.tube a ≠ z) → ∀ w, Q z w = (0, w.2) := by
  classical
  set flat : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ]
      (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    (0 : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] (Fin (m + 1) → ℝ)).prod
      (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)) with hflat
  have Pflat (v : EuclideanSpace ℝ (Fin (m + 1))) (hv : 1 / 2 ≤ ‖v‖) :
      P (WithLp.ofLp v) = flat := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [Pout _ (by simpa using hv)]
    rfl
  have far (v : EuclideanSpace ℝ (Fin (m + 1))) (hv : 1 < ‖v‖) : P (WithLp.ofLp v) = flat :=
    Pflat v (by linarith)
  let Q : Target j n → _ := fun z =>
    if h : ∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), ‖a.2‖ ≤ 1 ∧ B.tube a = z then
      P (WithLp.ofLp h.choose.2) else flat
  have value (a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :
      Q (B.tube a) = P (WithLp.ofLp a.2) := by
    by_cases h : ∃ b : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)),
        ‖b.2‖ ≤ 1 ∧ B.tube b = B.tube a
    · simp only [Q, dite_eq_left h]
      rw [((B.tube_eq_iff _ _).1 h.choose_spec.2).2]
    · simp only [Q, dite_eq_right h]
      exact (far a.2 (not_le.1 fun hc => h ⟨a, hc, rfl⟩)).symm
  have outer (z : Target j n) (hz : ∀ a, ‖a.2‖ ≤ 1 → B.tube a ≠ z) : Q z = flat :=
    dite_eq_right fun ⟨a, ha, e⟩ => hz a ha e
  refine ⟨Q, ?_, value, fun z hz w => by rw [outer z hz]; rfl⟩
  set K : Set ((Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :=
    Icc (0 : Fin r → ℝ) 1 ×ˢ closedBall 0 1 with hK
  have cK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have image : B.tube '' (univ ×ˢ closedBall 0 1) = B.tube '' K := by
    refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨a, v⟩, ⟨-, hv⟩, rfl⟩
    obtain ⟨b, hb, e⟩ := exists_latticeRepresentative a
    exact ⟨(b, v), ⟨hb, hv⟩, B.tube_periodic e v⟩
  set C₁ := B.tube '' (univ ×ˢ closedBall 0 1) with hC₁
  set C₂ := (B.tube '' (univ ×ˢ ball 0 (3 / 4)))ᶜ with hC₂
  have c₁ : IsClosed C₁ := image ▸ (cK.image B.continuous_tube).isClosed
  have c₂ : IsClosed C₂ :=
    (B.isOpenMap_tube _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
  have union : C₁ ∪ C₂ = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases h : z ∈ B.tube '' (univ ×ˢ ball 0 (3 / 4))
    · obtain ⟨a, ⟨-, ha⟩, rfl⟩ := h
      exact Or.inl ⟨a, ⟨mem_univ _, ball_subset_closedBall
        (ball_subset_ball (by norm_num) ha)⟩, rfl⟩
    · exact Or.inr h
  have on₂ : ContinuousOn Q C₂ := by
    refine (continuousOn_const (c := flat)).congr fun z hz => ?_
    by_cases h : ∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), ‖a.2‖ ≤ 1 ∧ B.tube a = z
    · obtain ⟨a, -, rfl⟩ := h
      rw [value]
      refine Pflat a.2 ?_
      have : ¬ ‖a.2‖ < 3 / 4 := fun hc => hz ⟨a, ⟨mem_univ _, mem_ball_zero_iff.2 hc⟩, rfl⟩
      linarith [not_lt.1 this]
    · exact dite_eq_right h
  have on₁ : ContinuousOn Q C₁ := by
    rw [image, continuousOn_iff_continuous_domRestrict]
    have : CompactSpace K := isCompact_iff_compactSpace.1 cK
    let t : K → B.tube '' K := fun a => ⟨B.tube a.1, mem_image_of_mem _ a.2⟩
    have tc : Continuous t := (B.continuous_tube.comp continuous_subtype_val).subtype_mk _
    have ts : Surjective t := by
      rintro ⟨_, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    refine (tc.isClosedMap.isQuotientMap tc ts).continuous_iff.2 ?_
    have e : (B.tube '' K).domRestrict Q ∘ t = fun a : K => P (WithLp.ofLp a.1.2) :=
      funext fun a => value a.1
    rw [e]
    exact Pc.comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_snd.comp continuous_subtype_val))
  rw [← continuousOn_univ, ← union]
  exact on₁.union_of_isClosed on₂ c₁ c₂

theorem exists_frameSign (η : ProjectionBundle (Target j n))
    (ha : η.amb = ξ.bundle.amb + ((m + 1) + (m + 1))) (hr : η.rank = ξ.bundle.rank + (m + 1))
    (Q : Target j n →
      ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))
    (G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ))
    (Fc : Continuous F) (Finj : ∀ v, Injective (F v))
    (Qfix : ∀ a v, Q (B.tube a) (F (WithLp.ofLp a.2) v) = F (WithLp.ofLp a.2) v)
    (Fflat : ∀ v, 1 / 2 ≤ ‖WithLp.toLp 2 v‖ →
      F v = (ContinuousLinearMap.inr ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)).comp (G v) ∧
        0 < (G v).det)
    (Qflat : ∀ z, (∀ a, ‖a.2‖ < 1 / 2 → B.tube a ≠ z) → ∀ w, Q z w = (0, w.2))
    (hproj : ∀ z (β : (Fin ξ.bundle.rank → ℝ) →L[ℝ] (Fin ξ.bundle.amb → ℝ)) K t,
      η.proj z (twistedFrame ha hr β K t) =
        twistedFrame ha hr ((ξ.bundle.proj z).comp β) ((Q z).comp K) t)
    (ε : _root_.Novikov.WallSurgery.Even.BundleOrientation 1 (targetCover j n) ξ.bundle)
    (ε' : _root_.Novikov.WallSurgery.Even.BundleOrientation 1 (targetCover j n) η) :
    ∃ δ : ℤˣ, ∀ u : (targetCover j n).space,
      (∀ a, ‖a.2‖ ≤ 1 → B.tube a ≠ (targetCover j n).proj u) → ∀ β,
        _root_.Novikov.WallSurgery.Even.IsNormalFrame ξ.bundle ((targetCover j n).proj u) β →
          (η.proj ((targetCover j n).proj u)).comp (doubledFrame ha hr β) =
              doubledFrame ha hr β ∧
            ε'.sign u (doubledFrame ha hr β) = δ * ε.sign u β := by
  classical
  let T := targetCover j n
  set K₀ := ContinuousLinearMap.inr ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) with hK₀
  set K : Target j n →
      (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := fun z =>
    if h : ∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), ‖a.2‖ < 1 ∧ B.tube a = z then
      F (WithLp.ofLp h.choose.2) else K₀ with hK
  have Ktube (a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) (h : ‖a.2‖ < 1) :
      K (B.tube a) = F (WithLp.ofLp a.2) := by
    have e : ∃ b : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)),
        ‖b.2‖ < 1 ∧ B.tube b = B.tube a := ⟨a, h, rfl⟩
    simp only [hK, dite_eq_left e]
    rw [((B.tube_eq_iff _ _).1 e.choose_spec.2).2]
  have Kout (z : Target j n)
      (h : ¬∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), ‖a.2‖ < 1 ∧ B.tube a = z) :
      K z = K₀ := dite_eq_right h
  have K₀inj : Injective K₀ := fun a b h => congrArg Prod.snd h
  have Kinj (z : Target j n) : Injective (K z) := by
    by_cases h : ∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), ‖a.2‖ < 1 ∧ B.tube a = z
    · obtain ⟨a, ha', rfl⟩ := h
      rw [Ktube a ha']
      exact Finj _
    · rw [Kout z h]
      exact K₀inj
  have Kfix (z : Target j n) : (Q z).comp (K z) = K z := by
    refine ContinuousLinearMap.ext fun v => ?_
    change Q z (K z v) = K z v
    by_cases h : ∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), ‖a.2‖ < 1 ∧ B.tube a = z
    · obtain ⟨a, ha', rfl⟩ := h
      rw [Ktube a ha']
      exact Qfix a v
    · rw [Kout z h]
      exact Qflat z (fun a ha' e => h ⟨a, lt_trans ha' (by norm_num), e⟩) _
  have normal (z : Target j n) (β : (Fin ξ.bundle.rank → ℝ) →L[ℝ] (Fin ξ.bundle.amb → ℝ))
      (hβ : _root_.Novikov.WallSurgery.Even.IsNormalFrame ξ.bundle z β)
      (L : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (Li : Injective L)
      (Lf : (Q z).comp L = L) :
      _root_.Novikov.WallSurgery.Even.IsNormalFrame η z (twistedFrame ha hr β L) := by
    refine ⟨injective_twistedFrame ha hr hβ.1 Li, fun t => ?_⟩
    have e : (ξ.bundle.proj z).comp β = β := ContinuousLinearMap.ext hβ.2
    rw [hproj, e, Lf]
  have flatfix (z : Target j n)
      (h : ∀ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), ‖a.2‖ < 1 / 2 → B.tube a ≠ z) :
      (Q z).comp K₀ = K₀ :=
    ContinuousLinearMap.ext fun v => Qflat z h _
  let β₀ (u : T.space) := _root_.Novikov.WallSurgery.Odd.frameAt (ξ := ξ.bundle) (T.proj u)
  have hβ₀ (u : T.space) : _root_.Novikov.WallSurgery.Even.IsNormalFrame ξ.bundle (T.proj u)
      (β₀ u) := _root_.Novikov.WallSurgery.Odd.isNormalFrame_frameAt _
  let S (u : T.space) (β : (Fin ξ.bundle.rank → ℝ) →L[ℝ] (Fin ξ.bundle.amb → ℝ)) : ℤˣ :=
    ε'.sign u (twistedFrame ha hr β (K (T.proj u))) * ε.sign u β
  have indep (u : T.space) (β : (Fin ξ.bundle.rank → ℝ) →L[ℝ] (Fin ξ.bundle.amb → ℝ))
      (hβ : _root_.Novikov.WallSurgery.Even.IsNormalFrame ξ.bundle (T.proj u) β) :
      S u β = S u (β₀ u) := by
    obtain ⟨g, hg⟩ := _root_.Novikov.WallSurgery.Odd.exists_frame_change (hβ₀ u) hβ
    obtain ⟨c, hc, hdet⟩ := exists_twistedFrame_comp ha hr g
      (ContinuousLinearEquiv.refl ℝ (Fin (m + 1) → ℝ))
    have h₁ : twistedFrame ha hr β (K (T.proj u)) =
        (twistedFrame ha hr (β₀ u) (K (T.proj u))).comp c.toContinuousLinearMap := by
      rw [hg, ← hc]
      rfl
    have hg0 : LinearMap.det g.toContinuousLinearMap.toLinearMap ≠ 0 :=
      (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
    have hid : LinearMap.det (ContinuousLinearEquiv.refl ℝ
        (Fin (m + 1) → ℝ)).toContinuousLinearMap.toLinearMap = 1 := LinearMap.det_id
    refine Units.ext ?_
    simp only [S, Units.val_mul]
    rw [h₁, ε'.frame_change u _ c (normal _ _ (hβ₀ u) _ (Kinj _) (Kfix _)), hg,
      ε.frame_change u _ g (hβ₀ u), hdet, hid, mul_one]
    have sq := _root_.Novikov.WallSurgery.Odd.signType_coe_mul_self hg0
    linear_combination ((ε'.sign u (twistedFrame ha hr (β₀ u) (K (T.proj u))) : ℤ) *
      (ε.sign u (β₀ u) : ℤ)) * sq
  have compact : IsClosed (B.tube '' (univ ×ˢ closedBall 0 (1 / 2))) := by
    have image : B.tube '' (univ ×ˢ closedBall 0 (1 / 2)) =
        B.tube '' (Icc (0 : Fin r → ℝ) 1 ×ˢ closedBall 0 (1 / 2)) := by
      refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
      rintro _ ⟨⟨a, v⟩, ⟨-, hv⟩, rfl⟩
      obtain ⟨b, hb, e⟩ := exists_latticeRepresentative a
      exact ⟨(b, v), ⟨hb, hv⟩, B.tube_periodic e v⟩
    rw [image]
    exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image B.continuous_tube).isClosed
  have loc : IsLocallyConstant fun u => S u (β₀ u) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u₀ => ?_
    set b := β₀ u₀ with hb
    let β : T.space → (Fin ξ.bundle.rank → ℝ) →L[ℝ] (Fin ξ.bundle.amb → ℝ) :=
      fun u => (ξ.bundle.proj (T.proj u)).comp b
    have hβc : Continuous β :=
      (ξ.bundle.proj.continuous.comp T.proj.continuous).clm_comp continuous_const
    have hβb : β u₀ = b := ContinuousLinearMap.ext fun v => (hβ₀ u₀).2 v
    have hframe : ∀ᶠ u in 𝓝 u₀,
        _root_.Novikov.WallSurgery.Even.IsNormalFrame ξ.bundle (T.proj u) (β u) := by
      have h : {f : (Fin ξ.bundle.rank → ℝ) →L[ℝ] (Fin ξ.bundle.amb → ℝ) | Injective f} ∈
          𝓝 (β u₀) := by
        rw [hβb]
        exact ContinuousLinearMap.isOpen_injective.mem_nhds (hβ₀ u₀).1
      filter_upwards [hβc.continuousAt h] with u hu
      exact ⟨hu, fun v => DFunLike.congr_fun (ξ.bundle.idem (T.proj u)) (b v)⟩
    have hε := eventually_bundleSign_eq ε β u₀ hβc.continuousAt hframe
    have main : ∀ᶠ u in 𝓝 u₀, S u (β u) = S u₀ (β u₀) := by
      by_cases h : ∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)),
          ‖a.2‖ < 1 ∧ B.tube a = T.proj u₀
      · obtain ⟨a, ha', e⟩ := h
        set O := B.tube '' (univ ×ˢ ball 0 1) with hO
        have Oo : IsOpen O := B.isOpenMap_tube _ (isOpen_univ.prod isOpen_ball)
        have Kc : ContinuousAt K (B.tube a) := by
          rw [ContinuousAt, ← B.isOpenMap_tube.map_nhds_eq B.continuous_tube.continuousAt,
            tendsto_map'_iff, Ktube a ha']
          have c : Continuous fun y : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) =>
              F (WithLp.ofLp y.2) := Fc.comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
          refine c.continuousAt.tendsto.congr' ?_
          have o : IsOpen {y : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) | ‖y.2‖ < 1} :=
            isOpen_lt continuous_snd.norm continuous_const
          filter_upwards [o.mem_nhds ha'] with y hy
          exact (Ktube y hy).symm
        have Kc' : ContinuousAt (fun u => K (T.proj u)) u₀ :=
          (e ▸ Kc : ContinuousAt K (T.proj u₀)).comp T.proj.continuous.continuousAt
        have hm : ∀ᶠ u in 𝓝 u₀, _root_.Novikov.WallSurgery.Even.IsNormalFrame η (T.proj u)
            (twistedFrame ha hr (β u) (K (T.proj u))) := by
          filter_upwards [hframe] with u hu
          exact normal _ _ hu _ (Kinj _) (Kfix _)
        have h' := eventually_bundleSign_eq ε' _ u₀
          (continuous_twistedFrame ha hr hβc.continuousAt Kc') hm
        filter_upwards [h', hε] with u h₁ h₂
        exact congrArg₂ (· * ·) h₁ h₂
      · set C := (B.tube '' (univ ×ˢ closedBall 0 (1 / 2)))ᶜ with hC
        have mem₀ : T.proj u₀ ∈ C := fun ⟨a, ⟨_, ha'⟩, e⟩ =>
          h ⟨a, lt_of_le_of_lt (mem_closedBall_zero_iff.1 ha') (by norm_num), e⟩
        have far (z : Target j n) (hz : z ∈ C)
            (a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) (ha' : ‖a.2‖ < 1 / 2) :
            B.tube a ≠ z := fun e =>
          hz ⟨a, ⟨mem_univ _, mem_closedBall_zero_iff.2 ha'.le⟩, e⟩
        have flat (u : T.space) (hu : T.proj u ∈ C)
            (hn : _root_.Novikov.WallSurgery.Even.IsNormalFrame ξ.bundle (T.proj u) (β u)) :
            S u (β u) = ε'.sign u (twistedFrame ha hr (β u) K₀) * ε.sign u (β u) := by
          refine congrArg (· * ε.sign u (β u)) ?_
          by_cases h' : ∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)),
              ‖a.2‖ < 1 ∧ B.tube a = T.proj u
          · obtain ⟨a, ha', e⟩ := h'
            have big : 1 / 2 ≤ ‖a.2‖ := le_of_not_gt fun hc => far _ hu a hc e
            obtain ⟨eF, hdet⟩ := Fflat (WithLp.ofLp a.2) (by simpa using big)
            let g := (G (WithLp.ofLp a.2)).toContinuousLinearEquivOfDetNeZero hdet.ne'
            obtain ⟨c, hc, hdc⟩ := exists_twistedFrame_comp ha hr
              (ContinuousLinearEquiv.refl ℝ (Fin ξ.bundle.rank → ℝ)) g
            have h₁ : twistedFrame ha hr (β u) (K (T.proj u)) =
                (twistedFrame ha hr (β u) K₀).comp c.toContinuousLinearMap := by
              rw [← e, Ktube a ha', eF, ← hc]
              rfl
            have hn' := normal _ _ hn K₀ K₀inj (flatfix _ (far _ hu))
            have hid : LinearMap.det (ContinuousLinearEquiv.refl ℝ
                (Fin ξ.bundle.rank → ℝ)).toContinuousLinearMap.toLinearMap = 1 := LinearMap.det_id
            have pos : 0 < LinearMap.det g.toContinuousLinearMap.toLinearMap := hdet
            refine Units.ext ?_
            rw [h₁, ε'.frame_change u _ c hn', hdc, hid, one_mul, sign_pos pos]
            exact mul_one _
          · rw [Kout _ h']
        have hCm : ∀ᶠ u in 𝓝 u₀, T.proj u ∈ C :=
          T.proj.continuous.continuousAt (compact.isOpen_compl.mem_nhds mem₀)
        have hm : ∀ᶠ u in 𝓝 u₀, _root_.Novikov.WallSurgery.Even.IsNormalFrame η (T.proj u)
            (twistedFrame ha hr (β u) K₀) := by
          filter_upwards [hframe, hCm] with u hu hu'
          exact normal _ _ hu K₀ K₀inj (flatfix _ (far _ hu'))
        have h' := eventually_bundleSign_eq ε' _ u₀
          (continuous_twistedFrame ha hr hβc.continuousAt continuousAt_const) hm
        filter_upwards [h', hε, hframe, hCm] with u h₁ h₂ h₃ h₄
        rw [flat u h₄ h₃, flat u₀ mem₀ hframe.self_of_nhds, h₁, h₂]
    filter_upwards [main, hframe] with u hu hu'
    rw [← indep u (β u) hu', hu, hβb]
  obtain ⟨u₁⟩ : Nonempty T.space := PathConnectedSpace.nonempty
  refine ⟨S u₁ (β₀ u₁), fun u hu β hβ => ?_⟩
  have Ku : K (T.proj u) = K₀ := Kout _ fun ⟨a, ha', e⟩ => hu a ha'.le e
  have fix : (Q (T.proj u)).comp K₀ = K₀ := Ku ▸ Kfix (T.proj u)
  refine ⟨?_, ?_⟩
  · refine ContinuousLinearMap.ext fun t => ?_
    exact (normal _ _ hβ K₀ K₀inj fix).2 t
  · have h : S u β = S u₁ (β₀ u₁) :=
      (indep u β hβ).trans (loc.apply_eq_of_preconnectedSpace u u₁)
    rw [← h]
    change ε'.sign u (twistedFrame ha hr β K₀) =
      ε'.sign u (twistedFrame ha hr β (K (T.proj u))) * ε.sign u β * ε.sign u β
    rw [Ku, mul_assoc, Int.units_mul_self, mul_one]

theorem exists_normalSurgery :
    ∃ (ξ' : Coefficient j n O) (x' : NormalRep ξ') (L : x.manifold → x'.manifold)
      (R : (Fin r → ℝ) × B.manifold → x'.manifold) (hs : x'.stab = x.stab)
      (ha : ξ'.bundle.amb = ξ.bundle.amb + ((m + 1) + (m + 1)))
      (hr : ξ'.bundle.rank = ξ.bundle.rank + (m + 1)),
      (∀ p ∈ B.outside, IsLocalDiffeomorphAt (manifoldModel (j + n)) (manifoldModel (j + n)) ∞ L p) ∧
      (∀ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core →
        IsLocalDiffeomorphAt (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
          (manifoldModel (j + n)) ∞ R a) ∧
      (∀ y, (∃ p ∈ B.outside, L p = y) ∨
        ∃ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core ∧ R a = y) ∧
      InjOn L B.outside ∧
      (∀ a b : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core → b.2 ∈ B.disc.core →
        (R a = R b ↔ torusMk a.1 = torusMk b.1 ∧ a.2 = b.2)) ∧
      (∀ p ∈ B.outside, ∀ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core →
        (L p = R a ↔ p = B.box (a.1, discProjection B.disc a.2))) ∧
      (∀ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core → ∀ y, R a = y →
        (manifoldModel (j + n)).IsInteriorPoint y) ∧
      (∀ a, x'.collar.toFun a = L (x.collar.toFun a)) ∧
      (∀ p ∈ B.outside, x'.map (L p) = x.map p) ∧
      (∀ a : (Fin r → ℝ) × B.manifold, a.2 ∈ B.disc.core →
        x'.map (R a) = x.map (B.box (a.1, discProjection B.disc a.2))) ∧
      (∀ z, (∀ a, B.tube a ≠ z) → ∀ w, ξ'.bundle.proj z w =
        (doubleEquiv ξ.bundle.amb (m + 1)).symm
          (ξ.bundle.proj z ((doubleEquiv ξ.bundle.amb (m + 1)) (w ∘ Fin.cast ha.symm)).1,
            (0, ((doubleEquiv ξ.bundle.amb (m + 1)) (w ∘ Fin.cast ha.symm)).2.2))
          ∘ Fin.cast ha) ∧
      (∀ p ∈ B.outside, ∀ (v : Fin (j + n) → ℝ) (w₁ : Fin ξ.bundle.amb → ℝ)
          (w₂ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (u : Fin x.stab → ℝ),
        let y := x.framing.toFun p (v, w₁, u)
        let y' := x'.framing.toFun (L p)
          (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) L p v,
            (doubleEquiv ξ.bundle.amb (m + 1)).symm (w₁, w₂) ∘ Fin.cast ha, u ∘ Fin.cast hs)
        y'.1 = y.1 ∧ y'.2.1 = (splitEquiv ξ.bundle.rank (m + 1)).symm (y.2.1, w₂.2) ∘ Fin.cast hr ∧
          y'.2.2 = y.2.2 ∘ Fin.cast hs) ∧
      (0 < m → ∀ (ε : _root_.Novikov.WallSurgery.Even.BundleOrientation 1 (targetCover j n)
            ξ.bundle)
          (ε' : _root_.Novikov.WallSurgery.Even.BundleOrientation 1 (targetCover j n) ξ'.bundle),
        ∃ δ : ℤˣ, ∀ u : (targetCover j n).space,
          (∀ a, ‖a.2‖ ≤ 1 → B.tube a ≠ (targetCover j n).proj u) → ∀ β,
            _root_.Novikov.WallSurgery.Even.IsNormalFrame ξ.bundle ((targetCover j n).proj u) β →
              (ξ'.bundle.proj ((targetCover j n).proj u)).comp (doubledFrame ha hr β) =
                  doubledFrame ha hr β ∧
                ε'.sign u (doubledFrame ha hr β) = δ * ε.sign u β) := by
  classical
  obtain ⟨P, Φ, Pc, Pidem, Prank, Pout, Φc, ΦP, Φbij, Φtrans, frames⟩ :=
    exists_discFraming B.disc B.parallelizable
  obtain ⟨Q, Qc, Qtube, Qfar⟩ := B.exists_targetProjection P Pc Pout
  obtain ⟨closedBoxed, X, L, R, hL, hR, hcover, Linj, hRR, hLR, hint⟩ :=
    exists_boxSurgery B.dimension x.manifold B.box B.isLocalDiffeomorph_box B.box_eq_iff
      B.manifold B.disc
  have Out : IsOpen B.outside := closedBoxed.isOpen_compl
  have core_open : IsOpen {a : (Fin r → ℝ) × B.manifold | a.2 ∈ B.disc.core} :=
    B.disc.isOpen_core.preimage continuous_snd
  set g : (Fin r → ℝ) × B.manifold → (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) :=
    fun a => (a.1, discProjection B.disc a.2) with hg
  have gc : ContinuousOn g {a | a.2 ∈ B.disc.core} :=
    continuousOn_fst.prodMk ((continuousOn_discProjection B.disc).comp continuousOn_snd
      fun _ h => h)
  have notbox (p : x.manifold) (hp : ∀ a, x.map p ≠ B.tube a) : p ∈ B.outside := by
    rintro ⟨a, -, e⟩
    exact hp a (e ▸ B.map_box a)
  have Lmap (p : x.manifold) (hp : p ∈ B.outside) : map L (𝓝 p) = 𝓝 (L p) := by
    have h : IsLocalDiffeomorphOn (manifoldModel (j + n)) (manifoldModel (j + n)) ∞ L
        B.outside := fun q => hL q.1 q.2
    exact h.isLocalHomeomorphOn.map_nhds_eq hp
  have Rmap (a : (Fin r → ℝ) × B.manifold) (ha : a.2 ∈ B.disc.core) : map R (𝓝 a) = 𝓝 (R a) := by
    have h : IsLocalDiffeomorphOn (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
        (manifoldModel (j + n)) ∞ R {a | a.2 ∈ B.disc.core} := fun q => hR q.1 q.2
    exact h.isLocalHomeomorphOn.map_nhds_eq ha
  have Lrange (p : x.manifold) (hp : p ∈ B.outside) : L '' B.outside ∈ 𝓝 (L p) := by
    rw [← Lmap p hp]
    exact image_mem_map (Out.mem_nhds hp)
  have Rrange (a : (Fin r → ℝ) × B.manifold) (ha : a.2 ∈ B.disc.core) :
      R '' {a | a.2 ∈ B.disc.core} ∈ 𝓝 (R a) := by
    rw [← Rmap a ha]
    exact image_mem_map (core_open.mem_nhds ha)
  have box_g {a b : (Fin r → ℝ) × B.manifold} (h : torusMk a.1 = torusMk b.1) (h' : a.2 = b.2) :
      B.box (g a) = B.box (g b) :=
    (B.box_eq_iff _ _).2 ⟨h, congrArg (discProjection B.disc) h'⟩
  have gout (a : (Fin r → ℝ) × B.manifold) (ha : a.2 ∈ B.disc.core)
      (h : 1 < ‖discProjection B.disc a.2‖) : B.box (g a) ∈ B.outside := by
    rintro ⟨b, hb, e⟩
    have := ((B.box_eq_iff _ _).1 e).2
    change b.2 = discProjection B.disc a.2 at this
    have hb2 := mem_closedBall_zero_iff.1 hb.2
    rw [this] at hb2
    linarith
  let f : X → Target j n := fun y =>
    if h : ∃ p ∈ B.outside, L p = y then x.map h.choose
    else x.map (B.box (g ((hcover y).resolve_left h).choose))
  have fL (p : x.manifold) (hp : p ∈ B.outside) : f (L p) = x.map p := by
    have h : ∃ q ∈ B.outside, L q = L p := ⟨p, hp, rfl⟩
    simp only [f, dite_eq_left h]
    rw [Linj h.choose_spec.1 hp h.choose_spec.2]
  have fR (a : (Fin r → ℝ) × B.manifold) (ha : a.2 ∈ B.disc.core) :
      f (R a) = x.map (B.box (g a)) := by
    by_cases h : ∃ p ∈ B.outside, L p = R a
    · obtain ⟨p, hp, e⟩ := h
      rw [← e, fL p hp, (hLR p hp a ha).1 e]
    · have h' := (hcover (R a)).resolve_left h
      simp only [f, dite_eq_right h]
      have e := (hRR _ a h'.choose_spec.1 ha).1 h'.choose_spec.2
      rw [box_g e.1 e.2]
  have fc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    rcases hcover y with ⟨p, hp, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [ContinuousAt, ← Lmap p hp, tendsto_map'_iff, fL p hp]
      refine x.map.continuous.continuousAt.tendsto.congr' ?_
      filter_upwards [Out.mem_nhds hp] with q hq
      exact (fL q hq).symm
    · rw [ContinuousAt, ← Rmap a ha, tendsto_map'_iff, fR a ha]
      have c : ContinuousAt (fun b => x.map (B.box (g b))) a :=
        (x.map.continuous.comp B.isLocalDiffeomorph_box.contMDiff.continuous).continuousAt.comp
          (gc.continuousAt (core_open.mem_nhds ha))
      refine c.tendsto.congr' ?_
      filter_upwards [core_open.mem_nhds ha] with b hb
      exact (fR b hb).symm
  let fmap : C(X, Target j n) := ⟨f, fc⟩
  set E₁ := doubleEquiv ξ.bundle.amb (m + 1) with hE₁
  set E₂ := splitEquiv ξ.bundle.rank (m + 1) with hE₂
  have Qform (z : Target j n) : ∃ v, Q z = P v := by
    by_cases h : ∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), B.tube a = z
    · obtain ⟨a, rfl⟩ := h
      exact ⟨_, Qtube a⟩
    · refine ⟨WithLp.ofLp (EuclideanSpace.single 0 1), ContinuousLinearMap.ext fun w => ?_⟩
      rw [Qfar z (fun a _ e => h ⟨a, e⟩), Pout _ (by
        change 1 / 2 ≤ ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖
        simp
        norm_num)]
  have Qidem (z : Target j n) (w) : Q z (Q z w) = Q z w := by
    obtain ⟨v, e⟩ := Qform z
    rw [e]
    exact DFunLike.congr_fun (Pidem v) w
  let pr : Target j n → (Fin (ξ.bundle.amb + ((m + 1) + (m + 1))) → ℝ) →L[ℝ]
      (Fin (ξ.bundle.amb + ((m + 1) + (m + 1))) → ℝ) := fun z =>
    (E₁.symm : _ →L[ℝ] _).comp (((ξ.bundle.proj z).prodMap (Q z)).comp (E₁ : _ →L[ℝ] _))
  have prv (z : Target j n) (w) : pr z w =
      E₁.symm (ξ.bundle.proj z (E₁ w).1, Q z (E₁ w).2) := rfl
  have prc : Continuous pr := by
    have inner : Continuous fun z => (ξ.bundle.proj z).prodMap (Q z) :=
      (ContinuousLinearMap.prodMapL ℝ (Fin ξ.bundle.amb → ℝ) (Fin ξ.bundle.amb → ℝ)
        ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))).continuous.comp
        (ξ.bundle.proj.continuous.prodMk Qc)
    exact continuous_const.clm_comp (inner.clm_comp continuous_const)
  have idem (z : Target j n) : (ξ.bundle.proj z).comp (ξ.bundle.proj z) = ξ.bundle.proj z :=
    ξ.bundle.idem z
  have ξidem (z : Target j n) (w) : ξ.bundle.proj z (ξ.bundle.proj z w) = ξ.bundle.proj z w :=
    DFunLike.congr_fun (idem z) w
  let bundle : ProjectionBundle (Target j n) :=
    { amb := ξ.bundle.amb + ((m + 1) + (m + 1))
      rank := ξ.bundle.rank + (m + 1)
      proj := ⟨pr, prc⟩
      idem := fun z => ContinuousLinearMap.ext fun w => by
        change pr z (pr z w) = pr z w
        rw [prv, prv, E₁.apply_symm_apply, ξidem, Qidem]
      finrank_range := fun z => by
        have e : LinearMap.range (pr z).toLinearMap =
            (LinearMap.range ((ξ.bundle.proj z).toLinearMap.prodMap (Q z).toLinearMap)).map
              E₁.symm.toLinearEquiv.toLinearMap := by
          change LinearMap.range (E₁.symm.toLinearEquiv.toLinearMap.comp
            (((ξ.bundle.proj z).toLinearMap.prodMap (Q z).toLinearMap).comp
              E₁.toLinearEquiv.toLinearMap)) = _
          rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
            (LinearEquiv.range E₁.toLinearEquiv)]
        change Module.finrank ℝ (LinearMap.range (pr z).toLinearMap) = _
        rw [e, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap,
          (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
          ξ.bundle.finrank_range]
        obtain ⟨v, ev⟩ := Qform z
        rw [ev, Prank] }
  let tv : Target j n → (Fin (ξ.bundle.amb + ((m + 1) + (m + 1))) → ℝ) →L[ℝ]
      (Fin (ξ.bundle.rank + (m + 1)) → ℝ) := fun z =>
    (E₂.symm : _ →L[ℝ] _).comp (((ξ.triv z).prodMap
      ((ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)).comp (Q z))).comp
        (E₁ : _ →L[ℝ] _))
  have tvv (z : Target j n) (w) : tv z w = E₂.symm (ξ.triv z (E₁ w).1, (Q z (E₁ w).2).2) := rfl
  have tvc : Continuous tv := by
    have s : Continuous fun z =>
        (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)).comp (Q z) :=
      continuous_const.clm_comp Qc
    have inner : Continuous fun z => (ξ.triv z).prodMap
        ((ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)).comp (Q z)) :=
      (ContinuousLinearMap.prodMapL ℝ (Fin ξ.bundle.amb → ℝ) (Fin ξ.bundle.rank → ℝ)
        ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (Fin (m + 1) → ℝ)).continuous.comp (ξ.triv.continuous.prodMk s)
    exact continuous_const.clm_comp (inner.clm_comp continuous_const)
  have flat (z : Target j n) (hz : ∀ a, B.tube a ≠ z) (w) : Q z w = (0, w.2) :=
    Qfar z (fun a _ => hz a) w
  have core_far (z : Target j n) (hz : z ∈ coreImage j n O) : ∀ a, B.tube a ≠ z :=
    fun a e => B.away a (e ▸ coreImage_subset j n O hz)
  let coeff : Coefficient j n O :=
    { bundle := bundle
      triv := ⟨tv, tvc⟩
      triv_proj := fun z w => by
        change tv z (pr z w) = tv z w
        rw [tvv, tvv, prv, E₁.apply_symm_apply, ξ.triv_proj, Qidem]
      bijOn_triv := fun z hz => by
        have fz := flat z (core_far z hz)
        have old := ξ.bijOn_triv z hz
        refine ⟨fun _ _ => mem_univ _, fun w hw w' hw' e => ?_, fun o _ => ?_⟩
        · change pr z w = w at hw
          change pr z w' = w' at hw'
          have h₁ := congrArg E₁ hw
          have h₂ := congrArg E₁ hw'
          rw [prv, E₁.apply_symm_apply, fz, Prod.ext_iff] at h₁ h₂
          have t := congrArg E₂ (show tv z w = tv z w' from e)
          rw [tvv, tvv, E₂.apply_symm_apply, E₂.apply_symm_apply, fz, fz, Prod.ext_iff] at t
          have a : (E₁ w).1 = (E₁ w').1 := old.injOn h₁.1 h₂.1 t.1
          have b : (E₁ w).2 = (E₁ w').2 := by
            rw [← h₁.2, ← h₂.2]
            exact Prod.ext rfl t.2
          exact E₁.injective (Prod.ext a b)
        · obtain ⟨w₁, hw₁, e₁⟩ := old.surjOn (mem_univ (E₂ o).1)
          refine ⟨E₁.symm (w₁, (0, (E₂ o).2)), ?_, ?_⟩
          · change pr z (E₁.symm (w₁, (0, (E₂ o).2))) = _
            rw [prv, E₁.apply_symm_apply, fz]
            exact congrArg E₁.symm (Prod.ext hw₁ rfl)
          · change tv z (E₁.symm (w₁, (0, (E₂ o).2))) = o
            rw [tvv, E₁.apply_symm_apply, fz]
            change E₂.symm (ξ.triv z w₁, (E₂ o).2) = o
            rw [e₁]
            exact E₂.symm_apply_apply o }
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have collar_far (a : collarDomain j n O) : ∀ b, x.map (x.collar.toFun a) ≠ B.tube b := by
    intro b e
    refine B.away b (e ▸ ?_)
    have : x.collar.toFun a ∈ x.map ⁻¹' collarImage j n O :=
      x.collar.range_toFun ▸ mem_range_self a
    exact this
  have collar_out (a : collarDomain j n O) : x.collar.toFun a ∈ B.outside :=
    notbox _ (collar_far a)
  have boundaryL (y : X) (hy : y ∈ (manifoldModel (j + n)).boundary X) :
      ∃ p ∈ B.outside, L p = y ∧ p ∈ (manifoldModel (j + n)).boundary x.manifold := by
    have nint : ¬ (manifoldModel (j + n)).IsInteriorPoint y :=
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hy
    rcases hcover y with ⟨p, hp, e⟩ | ⟨a, ha, e⟩
    · refine ⟨p, hp, e, (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun h => ?_⟩
      exact nint (e ▸ ((hL p hp).isInteriorPoint_iff h1).1 h)
    · exact absurd (hint a ha y e) nint
  let col : Collar fmap O :=
    { toFun := fun a => L (x.collar.toFun a)
      isLocalDiffeomorph := fun a => by
        exact IsLocalDiffeomorphAt.comp (hf := x.collar.isLocalDiffeomorph a)
          (hg := hL _ (collar_out a))
      eq_iff := fun a b => by
        rw [Linj.eq_iff (collar_out a) (collar_out b)]
        exact x.collar.eq_iff a b
      map_toFun := fun a => (fL _ (collar_out a)).trans (x.collar.map_toFun a)
      range_toFun := by
        refine Subset.antisymm ?_ fun y hy => ?_
        · rintro _ ⟨a, rfl⟩
          change f (L (x.collar.toFun a)) ∈ collarImage j n O
          rw [fL _ (collar_out a), x.collar.map_toFun]
          have : x.collar.toFun a ∈ x.map ⁻¹' collarImage j n O :=
            x.collar.range_toFun ▸ mem_range_self a
          rwa [mem_preimage, x.collar.map_toFun] at this
        · change f y ∈ collarImage j n O at hy
          rcases hcover y with ⟨p, hp, rfl⟩ | ⟨a, ha, rfl⟩
          · rw [fL p hp] at hy
            have : p ∈ range x.collar.toFun := x.collar.range_toFun.symm ▸ hy
            obtain ⟨c, rfl⟩ := this
            exact ⟨c, rfl⟩
          · rw [fR a ha, B.map_box] at hy
            exact absurd hy (B.away _) }
  have Qout (p : x.manifold) (hp : p ∈ B.outside) (w) : Q (x.map p) w = (0, w.2) := by
    refine Qfar _ (fun a ha e => hp ?_) w
    exact ⟨a, ⟨mem_univ _, mem_closedBall_zero_iff.2 ha⟩, (B.preimage p a e.symm).symm⟩
  have boxSelf : ContMDiff 𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)))
      (manifoldModel (j + n)) ∞ B.box := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact B.isLocalDiffeomorph_box.contMDiff
  let Db (b : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :
      ((Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (Fin (j + n) → ℝ) :=
    mfderiv 𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) (manifoldModel (j + n)) B.box b
  have Db_eq (b : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) :
      Db b = mfderiv (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
        (manifoldModel (j + n)) B.box b := by
    simp only [Db]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have Dbbij (b) : Bijective (Db b) := by
    rw [Db_eq]
    exact ((B.isLocalDiffeomorph_box b).mfderivToContinuousLinearEquiv h1).bijective
  let DL (p : x.manifold) : (Fin (j + n) → ℝ) →L[ℝ] (Fin (j + n) → ℝ) :=
    mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) L p
  let DR (a : (Fin r → ℝ) × B.manifold) :
      ((Fin r → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] (Fin (j + n) → ℝ) :=
    mfderiv (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) (manifoldModel (j + n)) R a
  have DLinv (p : x.manifold) (hp : p ∈ B.outside) : (DL p).IsInvertible :=
    (hL p hp).isInvertible_mfderiv h1
  have DRinv (a : (Fin r → ℝ) × B.manifold) (ha : a.2 ∈ B.disc.core) : (DR a).IsInvertible :=
    (hR a ha).isInvertible_mfderiv h1
  let V := Fin (j + n) → ℝ
  let Am := Fin (ξ.bundle.amb + ((m + 1) + (m + 1))) → ℝ
  let S := Fin x.stab → ℝ
  let pv : (V × Am × S) →L[ℝ] V := ContinuousLinearMap.fst ℝ V (Am × S)
  let pw : (V × Am × S) →L[ℝ] Am :=
    (ContinuousLinearMap.fst ℝ Am S).comp (ContinuousLinearMap.snd ℝ V (Am × S))
  let pu : (V × Am × S) →L[ℝ] S :=
    (ContinuousLinearMap.snd ℝ Am S).comp (ContinuousLinearMap.snd ℝ V (Am × S))
  let W₁ : (V × Am × S) →L[ℝ] (Fin ξ.bundle.amb → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (E₁.toContinuousLinearMap.comp pw)
  let W₂ : (V × Am × S) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (E₁.toContinuousLinearMap.comp pw)
  let T (p : x.manifold) : (V × (Fin ξ.bundle.amb → ℝ) × S) →L[ℝ]
      V × (Fin ξ.bundle.rank → ℝ) × S := x.framing.toFun p
  let FL (p : x.manifold) : (V × Am × S) →L[ℝ] V × (Fin (ξ.bundle.rank + (m + 1)) → ℝ) × S :=
    appendedOutput E₂ ((T p).comp (((DL p).inverse.comp pv).prod (W₁.prod pu)))
      ((ContinuousLinearMap.snd ℝ _ _).comp W₂)
  let IR (a : (Fin r → ℝ) × B.manifold) : (V × Am × S) →L[ℝ] (Fin r → ℝ) × (Fin (m + 1) → ℝ) :=
    (DR a).inverse.comp pv
  let βγ (a : (Fin r → ℝ) × B.manifold) : (V × Am × S) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    (Φ a.2).comp (((ContinuousLinearMap.snd ℝ _ _).comp (IR a)).prod W₂)
  let toE : (Fin (m + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm : _ →L[ℝ] _)
  let FR (a : (Fin r → ℝ) × B.manifold) :
      (V × Am × S) →L[ℝ] V × (Fin (ξ.bundle.rank + (m + 1)) → ℝ) × S :=
    appendedOutput E₂ ((T (B.box (g a))).comp
      (((Db (g a)).comp (((ContinuousLinearMap.fst ℝ _ _).comp (IR a)).prod
        (toE.comp ((ContinuousLinearMap.fst ℝ _ _).comp (βγ a))))).prod (W₁.prod pu)))
      ((ContinuousLinearMap.snd ℝ _ _).comp (βγ a))
  have FLv (p : x.manifold) (v : V) (w : Am) (u : S) : FL p (v, w, u) =
      ((T p ((DL p).inverse v, (E₁ w).1, u)).1,
        E₂.symm ((T p ((DL p).inverse v, (E₁ w).1, u)).2.1, (E₁ w).2.2),
        (T p ((DL p).inverse v, (E₁ w).1, u)).2.2) := rfl
  have FRv (a : (Fin r → ℝ) × B.manifold) (v : V) (w : Am) (u : S) : FR a (v, w, u) =
      let αμ := (DR a).inverse v
      let c := Φ a.2 (αμ.2, (E₁ w).2)
      let y := T (B.box (g a)) (Db (g a) (αμ.1, toE c.1), (E₁ w).1, u)
      (y.1, E₂.symm (y.2.1, c.2), y.2.2) := rfl
  have overlap (p : x.manifold) (hp : p ∈ B.outside) (a : (Fin r → ℝ) × B.manifold)
      (ha : a.2 ∈ B.disc.core) (e : L p = R a) : FL p = FR a := by
    have pe : p = B.box (g a) := (hLR p hp a ha).1 e
    have one : 1 < ‖discProjection B.disc a.2‖ := by
      refine not_le.1 fun hc => hp ?_
      exact ⟨g a, ⟨mem_univ _, mem_closedBall_zero_iff.2 hc⟩, pe.symm⟩
    have two : ‖discProjection B.disc a.2‖ < 2 := norm_discProjection_lt B.disc ha
    have pne : discProjection B.disc a.2 ≠ 0 := norm_pos_iff.1 (lt_trans one_pos one)
    have zrange : a.2 ∈ range B.disc.toFun := by
      rw [← discSection_discProjection B.disc pne]
      exact mem_range_self _
    set H : (Fin (m + 1) → ℝ) → B.manifold := fun v => discSection B.disc (WithLp.toLp 2 v) with hH
    set g' : B.manifold → (Fin (m + 1) → ℝ) := fun z => WithLp.ofLp (discProjection B.disc z)
      with hg'
    have pr_smooth : ContMDiffAt (closedModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (discProjection B.disc) a.2 := contMDiffAt_discProjection B.disc ha zrange
    have g'_smooth : ContMDiffAt (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ g' a.2 := by
      have c : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin (m + 1)) => WithLp.ofLp v :=
        PiLp.contDiff_ofLp
      exact c.contMDiff.contMDiffAt.comp a.2 pr_smooth
    have Hg (z : B.manifold) (hz : discProjection B.disc z ≠ 0) : H (g' z) = z :=
      discSection_discProjection B.disc hz
    have H_smooth : ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) ∞ H (g' a.2) := by
      have c : ContDiff ℝ ∞ fun v : Fin (m + 1) → ℝ => WithLp.toLp 2 v := PiLp.contDiff_toLp
      have s : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (closedModel (m + 1)) ∞
          (discSection B.disc) (discProjection B.disc a.2) :=
        (contMDiffOn_discSection B.disc).contMDiffAt (isOpen_compl_singleton.mem_nhds pne)
      exact ContMDiffAt.comp (g := discSection B.disc) (f := fun v => WithLp.toLp 2 v) (g' a.2) s
        c.contMDiff.contMDiffAt
    have near : ∀ᶠ z in 𝓝 a.2, discProjection B.disc z ≠ 0 :=
      pr_smooth.continuousAt.eventually_ne pne
    have HD (μ : Fin (m + 1) → ℝ) :
        mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) H (g' a.2)
          (mfderiv (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) g' a.2 μ) = μ := by
      have ev : (H ∘ g') =ᶠ[𝓝 a.2] id := by
        filter_upwards [near] with z hz
        exact Hg z hz
      have chain := mfderiv_comp a.2 (H_smooth.mdifferentiableAt h1)
        (g'_smooth.mdifferentiableAt h1)
      rw [ev.mfderiv_eq, mfderiv_id] at chain
      exact (DFunLike.congr_fun chain μ).symm
    have trans (μ : Fin (m + 1) → ℝ) (w₂ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
        Φ a.2 (μ, w₂) =
          (mfderiv (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) g' a.2 μ, w₂.2) := by
      have t := Φtrans (g' a.2) (by change 1 / 2 ≤ ‖discProjection B.disc a.2‖; linarith)
        (by exact two) (mfderiv (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) g' a.2 μ) w₂
      have Hz : discSection B.disc (WithLp.toLp 2 (g' a.2)) = a.2 := Hg a.2 pne
      rw [Hz] at t
      have e' := HD μ
      change Φ a.2 (mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) H (g' a.2)
        (mfderiv (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) g' a.2 μ), w₂) = _ at t
      rw [e'] at t
      exact t
    have Dg' (μ : Fin (m + 1) → ℝ) :
        toE (mfderiv (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) g' a.2 μ) =
          mfderiv (closedModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
            (discProjection B.disc) a.2 μ := by
      have ev : (toE ∘ g') = discProjection B.disc := funext fun z => by
        change WithLp.toLp 2 (WithLp.ofLp (discProjection B.disc z)) = _
        rw [WithLp.toLp_ofLp]
      have chain := mfderiv_comp a.2 (toE.contMDiff.mdifferentiableAt h1 (x := g' a.2))
        (g'_smooth.mdifferentiableAt h1)
      rw [ev, mfderiv_eq_fderiv, toE.fderiv] at chain
      exact (DFunLike.congr_fun chain μ).symm
    have gsmooth : ContMDiffAt (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
        (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) ∞ g a :=
      contMDiffAt_fst.prodMk (pr_smooth.comp a contMDiffAt_snd)
    have Dg (α : Fin r → ℝ) (μ : Fin (m + 1) → ℝ) :
        mfderiv (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
          (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) g a (α, μ) =
          (α, mfderiv (closedModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
            (discProjection B.disc) a.2 μ) := by
      have e : g = Prod.map id (discProjection B.disc) := rfl
      rw [e, mfderiv_prodMap mdifferentiableAt_id (pr_smooth.mdifferentiableAt h1), mfderiv_id]
      rfl
    have RL : R =ᶠ[𝓝 a] (L ∘ B.box) ∘ g := by
      have c : ∀ᶠ b : (Fin r → ℝ) × B.manifold in 𝓝 a,
          1 < ‖discProjection B.disc b.2‖ := by
        have cc : ContinuousAt (fun b : (Fin r → ℝ) × B.manifold =>
            ‖discProjection B.disc b.2‖) a :=
          (pr_smooth.continuousAt.comp continuous_snd.continuousAt).norm
        exact cc.eventually_const_lt one
      filter_upwards [c, core_open.mem_nhds ha] with b hb hbc
      exact ((hLR _ (gout b hbc hb) b hbc).2 rfl).symm
    have DRe (α : Fin r → ℝ) (μ : Fin (m + 1) → ℝ) : DR a (α, μ) =
        DL p (Db (g a) (α, mfderiv (closedModel (m + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (discProjection B.disc) a.2 μ)) := by
      have dbox : MDifferentiableAt (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
          (manifoldModel (j + n)) B.box (g a) :=
        (B.isLocalDiffeomorph_box (g a)).contMDiffAt.mdifferentiableAt h1
      have dL : MDifferentiableAt (manifoldModel (j + n)) (manifoldModel (j + n)) L
          (B.box (g a)) := pe ▸ (hL p hp).contMDiffAt.mdifferentiableAt h1
      have c₁ := mfderiv_comp (g a) dL dbox
      have c₂ := mfderiv_comp a (dL.comp (g a) dbox) (gsmooth.mdifferentiableAt h1)
      change mfderiv (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) (manifoldModel (j + n)) R a
        (α, μ) = _
      rw [RL.mfderiv_eq, c₂, c₁]
      change mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) L (B.box (g a))
        (mfderiv (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
          (manifoldModel (j + n)) B.box (g a) (mfderiv (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
            (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) g a (α, μ))) = _
      rw [Dg, ← Db_eq, ← pe]
      rfl
    refine ContinuousLinearMap.ext fun ⟨v, w, u⟩ => ?_
    have inv : (DR a) ((DR a).inverse v) = v :=
      (DRinv a ha).self_apply_inverse v
    set αμ := (DR a).inverse v with hαμ
    have back : (DL p).inverse v = Db (g a) (αμ.1, mfderiv (closedModel (m + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (discProjection B.disc) a.2 αμ.2) := by
      conv_lhs => rw [← inv, DRe αμ.1 αμ.2]
      exact (DLinv p hp).inverse_apply_self _
    rw [FLv, FRv]
    simp only [← hαμ, trans, Dg', back, ← pe]
  have shift (a b : (Fin r → ℝ) × B.manifold) (ha : a.2 ∈ B.disc.core) (hb : b.2 ∈ B.disc.core)
      (e : R a = R b) : FR a = FR b := by
    obtain ⟨et, ez⟩ := (hRR a b ha hb).1 e
    set c : Fin r → ℝ := b.1 - a.1 with hc
    have c0 : torusMk c = 0 := by rw [hc, torusMk_sub, et, sub_self]
    have beq : b = (a.1 + c, a.2) := Prod.ext (by change b.1 = a.1 + (b.1 - a.1); abel) ez.symm
    have per (z : Fin r → ℝ) : torusMk (z + c) = torusMk z := by rw [torusMk_add, c0, add_zero]
    have Rper : (fun d : (Fin r → ℝ) × B.manifold => R (d.1 + c, d.2)) =ᶠ[𝓝 a] R := by
      filter_upwards [core_open.mem_nhds ha] with d hd
      exact (hRR (d.1 + c, d.2) d hd hd).2 ⟨per _, rfl⟩
    have DReq : DR b = DR a := by
      have sh : MDifferentiableAt (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
          (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
          (Prod.map (fun z => z + c) (id : B.manifold → B.manifold)) a := by
        have s : ContDiff ℝ ∞ fun z : Fin r → ℝ => z + c := contDiff_id.add contDiff_const
        exact (s.contMDiff.prodMap contMDiff_id).mdifferentiable h1 a
      have dR : MDifferentiableAt (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
          (manifoldModel (j + n)) R (a.1 + c, a.2) :=
        (hR (a.1 + c, a.2) ha).contMDiffAt.mdifferentiableAt h1
      have chain := mfderiv_comp a
        (g := R) (f := Prod.map (fun z => z + c) (id : B.manifold → B.manifold)) dR sh
      have Dsh : mfderiv (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
          (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
          (Prod.map (fun z => z + c) (id : B.manifold → B.manifold)) a =
          ContinuousLinearMap.id ℝ ((Fin r → ℝ) × (Fin (m + 1) → ℝ)) := by
        have s : MDifferentiableAt 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ) (fun z => z + c) a.1 :=
          ((differentiable_id.add_const c) a.1).mdifferentiableAt
        rw [mfderiv_prodMap s mdifferentiableAt_id, mfderiv_id, mfderiv_eq_fderiv,
          fderiv_add_const, fderiv_fun_id]
        exact ContinuousLinearMap.ext fun _ => rfl
      rw [show R ∘ Prod.map (fun z => z + c) (id : B.manifold → B.manifold) =
        fun d => R (d.1 + c, d.2) from rfl, Rper.mfderiv_eq, Dsh] at chain
      change mfderiv (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) (manifoldModel (j + n)) R b =
        mfderiv (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) (manifoldModel (j + n)) R a
      rw [beq]
      exact chain.symm
    have gper : B.box (g b) = B.box (g a) := by
      rw [beq]
      exact box_g (per _) rfl
    have Dbper : Db (g b) = Db (g a) := by
      have eb : g b = g a + (c, 0) := by
        rw [beq]
        exact Prod.ext rfl (add_zero _).symm
      have per' : (fun z => B.box (z + (c, 0))) = B.box := funext fun z =>
        (B.box_eq_iff _ _).2 ⟨per _, add_zero _⟩
      have sh : HasMFDerivAt 𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)))
          𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) (fun z => z + (c, 0)) (g a)
          (ContinuousLinearMap.id ℝ ((Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)))) :=
        ((hasFDerivAt_id (𝕜 := ℝ) (g a)).add_const (c, 0)).hasMFDerivAt
      have chain := ((boxSelf.mdifferentiable h1 (g a + (c, 0))).hasMFDerivAt.comp (g a) sh)
      rw [show B.box ∘ (fun z => z + (c, 0)) = B.box from per'] at chain
      change mfderiv 𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)))
        (manifoldModel (j + n)) B.box (g b) = mfderiv
          𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) (manifoldModel (j + n)) B.box (g a)
      rw [eb, chain.mfderiv]
      rfl
    have zb : b.2 = a.2 := ez.symm
    refine ContinuousLinearMap.ext fun ⟨v, w, u⟩ => ?_
    rw [FRv, FRv]
    simp only [DReq, gper, Dbper, zb]
  let F : X → ((V × Am × S) →L[ℝ] V × (Fin (ξ.bundle.rank + (m + 1)) → ℝ) × S) := fun y =>
    if h : ∃ p ∈ B.outside, L p = y then FL h.choose
    else FR ((hcover y).resolve_left h).choose
  have FvL (p : x.manifold) (hp : p ∈ B.outside) : F (L p) = FL p := by
    have h : ∃ q ∈ B.outside, L q = L p := ⟨p, hp, rfl⟩
    simp only [F, dite_eq_left h]
    rw [Linj h.choose_spec.1 hp h.choose_spec.2]
  have FvR (a : (Fin r → ℝ) × B.manifold) (ha : a.2 ∈ B.disc.core) : F (R a) = FR a := by
    by_cases h : ∃ p ∈ B.outside, L p = R a
    · obtain ⟨p, hp, e⟩ := h
      rw [← e, FvL p hp]
      exact overlap p hp a ha e
    · have h' := (hcover (R a)).resolve_left h
      simp only [F, dite_eq_right h]
      exact shift _ a h'.choose_spec.1 ha h'.choose_spec.2
  have Fcont : Continuous fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
      F p.1.proj (show V × Am × S from (p.1.2, p.2)) := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    have base : Continuous fun p : TangentBundle (manifoldModel (j + n)) X × Am × S => p.1.proj :=
      (FiberBundle.continuous_proj _ _).comp continuous_fst
    rcases hcover p₀.1.proj with ⟨q₀, hq₀, e₀⟩ | ⟨a₀, ha₀, e₀⟩
    · have h := hL q₀ hq₀
      set inv := h.localInverse with hinv
      have src : p₀.1.proj ∈ inv.source := e₀ ▸ h.localInverse_mem_source
      have val₀ : inv p₀.1.proj = q₀ := by
        rw [← e₀]
        exact h.localInverse_left_inv h.localInverse_mem_target
      set O : Set X := inv.source ∩ inv ⁻¹' B.outside with hO
      have Oo : IsOpen O := h.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
        h.localInverse_open_source Out
      have mem₀ : p₀.1.proj ∈ O := ⟨src, by rw [mem_preimage, val₀]; exact hq₀⟩
      set U : Set (TangentBundle (manifoldModel (j + n)) X × Am × S) := {p | p.1.proj ∈ O} with hU
      have Uo : IsOpen U := Oo.preimage base
      have ismooth : ContMDiffOn (manifoldModel (j + n)) (manifoldModel (j + n)) ∞ inv O :=
        h.contMDiffOn_localInverse.mono inter_subset_left
      have T1 := ismooth.continuousOn_tangentMapWithin (by simp) Oo.uniqueMDiffOn
      have T2 : ContinuousOn (fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          tangentMapWithin (manifoldModel (j + n)) (manifoldModel (j + n)) inv O p.1) U :=
        T1.comp continuous_fst.continuousOn fun p hp => hp
      have Wc : Continuous fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          E₁ p.2.1 := E₁.continuous.comp (continuous_fst.comp continuous_snd)
      have inner : ContinuousOn (fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          (tangentMapWithin (manifoldModel (j + n)) (manifoldModel (j + n)) inv O p.1,
            (E₁ p.2.1).1, p.2.2)) U :=
        T2.prodMk ((continuous_fst.comp Wc).continuousOn.prodMk
          (continuous_snd.comp continuous_snd :
            Continuous fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
              p.2.2).continuousOn)
      have Tc := x.framing.continuous.comp_continuousOn inner
      have mc : ContinuousOn (fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          (E₁ p.2.1).2.2) U := (continuous_snd.comp (continuous_snd.comp Wc)).continuousOn
      have whole := (continuous_fst.comp_continuousOn Tc).prodMk
        ((E₂.symm.continuous.comp_continuousOn
          ((continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn Tc)).prodMk mc)
          ).prodMk (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn Tc)))
      refine (whole.congr fun p hp => ?_).continuousAt (Uo.mem_nhds mem₀)
      have m : inv p.1.proj ∈ B.outside := hp.2
      have r' : L (inv p.1.proj) = p.1.proj := h.localInverse_right_inv hp.1
      have tm : tangentMapWithin (manifoldModel (j + n)) (manifoldModel (j + n)) inv O p.1 =
          ⟨inv p.1.proj, mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) inv
            p.1.proj p.1.2⟩ := by
        rw [tangentMapWithin_eq_tangentMap (Oo.uniqueMDiffWithinAt hp)
          ((ismooth.contMDiffAt (Oo.mem_nhds hp)).mdifferentiableAt h1)]
        rfl
      have D : mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) inv p.1.proj p.1.2 =
          (DL (inv p.1.proj)).inverse p.1.2 := by
        have di : MDifferentiableAt (manifoldModel (j + n)) (manifoldModel (j + n)) inv
            p.1.proj := (ismooth.contMDiffAt (Oo.mem_nhds hp)).mdifferentiableAt h1
        have dL : MDifferentiableAt (manifoldModel (j + n)) (manifoldModel (j + n)) L
            (inv p.1.proj) := (hL _ m).contMDiffAt.mdifferentiableAt h1
        have chain := mfderiv_comp p.1.proj dL di
        have ev : (L ∘ inv) =ᶠ[𝓝 p.1.proj] id := by
          filter_upwards [Oo.mem_nhds hp] with z hz
          exact h.localInverse_right_inv hz.1
        rw [ev.mfderiv_eq, mfderiv_id] at chain
        have c := (DFunLike.congr_fun chain p.1.2).symm
        change DL (inv p.1.proj) (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) inv
          p.1.proj p.1.2) = p.1.2 at c
        conv_rhs => rw [← c]
        exact ((DLinv _ m).inverse_apply_self _).symm
      change F p.1.proj (p.1.2, p.2) = _
      conv_lhs => rw [← r', FvL _ m]
      have key : x.framing.toFun (tangentMapWithin (manifoldModel (j + n))
            (manifoldModel (j + n)) inv O p.1).proj
          ((tangentMapWithin (manifoldModel (j + n)) (manifoldModel (j + n)) inv O p.1).snd,
            (E₁ p.2.1).1, p.2.2) =
          T (inv p.1.proj) ((DL (inv p.1.proj)).inverse p.1.2, (E₁ p.2.1).1, p.2.2) := by
        erw [tm, D]
        rfl
      erw [FLv]
      exact (congrArg (fun z : V × (Fin ξ.bundle.rank → ℝ) × S =>
        (z.1, E₂.symm (z.2.1, (E₁ p.2.1).2.2), z.2.2)) key).symm
    · have h := hR a₀ ha₀
      set inv := h.localInverse with hinv
      have src : p₀.1.proj ∈ inv.source := e₀ ▸ h.localInverse_mem_source
      have val₀ : inv p₀.1.proj = a₀ := by
        rw [← e₀]
        exact h.localInverse_left_inv h.localInverse_mem_target
      set O : Set X := inv.source ∩ inv ⁻¹' {a | a.2 ∈ B.disc.core} with hO
      have Oo : IsOpen O := h.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
        h.localInverse_open_source core_open
      have mem₀ : p₀.1.proj ∈ O := ⟨src, by rw [mem_preimage, val₀]; exact ha₀⟩
      set U : Set (TangentBundle (manifoldModel (j + n)) X × Am × S) := {p | p.1.proj ∈ O} with hU
      have Uo : IsOpen U := Oo.preimage base
      have ismooth : ContMDiffOn (manifoldModel (j + n))
          (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) ∞ inv O :=
        h.contMDiffOn_localInverse.mono inter_subset_left
      have s1 : ContMDiffOn (manifoldModel (j + n)) 𝓘(ℝ, Fin r → ℝ) ∞ (fun z => (inv z).1) O :=
        contMDiff_fst.comp_contMDiffOn ismooth
      have s2 : ContMDiffOn (manifoldModel (j + n)) (closedModel (m + 1)) ∞
          (fun z => (inv z).2) O := contMDiff_snd.comp_contMDiffOn ismooth
      have T1 : ContinuousOn (fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          tangentMapWithin (manifoldModel (j + n)) 𝓘(ℝ, Fin r → ℝ) (fun z => (inv z).1) O p.1) U :=
        (s1.continuousOn_tangentMapWithin (by simp) Oo.uniqueMDiffOn).comp
          continuous_fst.continuousOn fun p hp => hp
      have T2 : ContinuousOn (fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          tangentMapWithin (manifoldModel (j + n)) (closedModel (m + 1)) (fun z => (inv z).2) O
            p.1) U :=
        (s2.continuousOn_tangentMapWithin (by simp) Oo.uniqueMDiffOn).comp
          continuous_fst.continuousOn fun p hp => hp
      have Wc : Continuous fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          E₁ p.2.1 := E₁.continuous.comp (continuous_fst.comp continuous_snd)
      have αc : ContinuousOn (fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          (tangentMapWithin (manifoldModel (j + n)) 𝓘(ℝ, Fin r → ℝ) (fun z => (inv z).1) O
            p.1).2) U :=
        (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
          𝓘(ℝ, Fin r → ℝ)).continuous).comp_continuousOn T1
      have Φin : ContinuousOn (fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          (tangentMapWithin (manifoldModel (j + n)) (closedModel (m + 1)) (fun z => (inv z).2) O
            p.1, (E₁ p.2.1).2)) U :=
        T2.prodMk (continuous_snd.comp Wc).continuousOn
      have cc := Φc.comp Φin fun p hp => by
        change (tangentMapWithin (manifoldModel (j + n)) (closedModel (m + 1))
          (fun z => (inv z).2) O p.1).proj ∈ B.disc.core
        exact hp.2
      have pos : ContinuousOn (fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
          g (inv p.1.proj)) U :=
        gc.comp (ismooth.continuousOn.comp base.continuousOn fun p hp => hp) fun p hp => hp.2
      have vec := αc.prodMk (toE.continuous.comp_continuousOn (continuous_fst.comp_continuousOn cc))
      have boxT : Continuous fun q : ((Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) ×
          ((Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1))) =>
          tangentMap 𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)))
            (manifoldModel (j + n)) B.box
            ((tangentBundleModelSpaceHomeomorph
              𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)))).symm q) :=
        (boxSelf.continuous_tangentMap (by simp)).comp
          (tangentBundleModelSpaceHomeomorph
            𝓘(ℝ, (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous
      have boxin := boxT.comp_continuousOn (pos.prodMk vec)
      have inner := boxin.prodMk ((continuous_fst.comp Wc).continuousOn.prodMk
        (continuous_snd.comp continuous_snd :
          Continuous fun p : TangentBundle (manifoldModel (j + n)) X × Am × S =>
            p.2.2).continuousOn)
      have Tc := x.framing.continuous.comp_continuousOn inner
      have mc := continuous_snd.comp_continuousOn cc
      have whole := (continuous_fst.comp_continuousOn Tc).prodMk
        ((E₂.symm.continuous.comp_continuousOn
          ((continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn Tc)).prodMk mc)
          ).prodMk (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn Tc)))
      refine (whole.congr fun p hp => ?_).continuousAt (Uo.mem_nhds mem₀)
      have hm : (inv p.1.proj).2 ∈ B.disc.core := hp.2
      have r' : R (inv p.1.proj) = p.1.proj := h.localInverse_right_inv hp.1
      have di := (ismooth.contMDiffAt (Oo.mem_nhds hp)).mdifferentiableAt h1
      have d1 := (s1.contMDiffAt (Oo.mem_nhds hp)).mdifferentiableAt h1
      have d2 := (s2.contMDiffAt (Oo.mem_nhds hp)).mdifferentiableAt h1
      have tm1 := tangentMapWithin_eq_tangentMap (Oo.uniqueMDiffWithinAt hp) d1
      have tm2 := tangentMapWithin_eq_tangentMap (Oo.uniqueMDiffWithinAt hp) d2
      have D : (mfderiv (manifoldModel (j + n)) 𝓘(ℝ, Fin r → ℝ) (fun z => (inv z).1)
            p.1.proj p.1.2,
          mfderiv (manifoldModel (j + n)) (closedModel (m + 1)) (fun z => (inv z).2)
            p.1.proj p.1.2) = (DR (inv p.1.proj)).inverse p.1.2 := by
        have dR : MDifferentiableAt (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1)))
            (manifoldModel (j + n)) R (inv p.1.proj) :=
          (hR _ hm).contMDiffAt.mdifferentiableAt h1
        have chain := mfderiv_comp p.1.proj dR di
        have ev : (R ∘ inv) =ᶠ[𝓝 p.1.proj] id := by
          filter_upwards [Oo.mem_nhds hp] with z hz
          exact h.localInverse_right_inv hz.1
        rw [ev.mfderiv_eq, mfderiv_id] at chain
        have split := mfderiv_prodMk d1 d2
        have c := (DFunLike.congr_fun chain p.1.2).symm
        change DR (inv p.1.proj) (mfderiv (manifoldModel (j + n))
          (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) inv p.1.proj p.1.2) = p.1.2 at c
        have s := DFunLike.congr_fun split p.1.2
        refine s.symm.trans ?_
        change mfderiv (manifoldModel (j + n)) (𝓘(ℝ, Fin r → ℝ).prod (closedModel (m + 1))) inv
          p.1.proj p.1.2 = _
        conv_rhs => rw [← c]
        exact ((DRinv _ hm).inverse_apply_self _).symm
      change F p.1.proj (p.1.2, p.2) = _
      conv_lhs => rw [← r', FvR _ hm]
      erw [FRv, ← D]
      let G (a : TangentBundle 𝓘(ℝ, Fin r → ℝ) (Fin r → ℝ))
          (b : TangentBundle (closedModel (m + 1)) B.manifold) :
          V × (Fin (ξ.bundle.rank + (m + 1)) → ℝ) × S :=
        let c := Φ b.proj (show Fin (m + 1) → ℝ from b.snd, (E₁ p.2.1).2)
        let z := x.framing.toFun (B.box (g (inv p.1.proj)))
          (Db (g (inv p.1.proj)) (show Fin r → ℝ from a.snd, toE c.1), (E₁ p.2.1).1, p.2.2)
        (z.1, E₂.symm (z.2.1, c.2), z.2.2)
      exact (congrArg₂ G tm1 tm2).symm
  have projv (y : X) (w : Am) : bundle.proj (f y) w =
      E₁.symm (ξ.bundle.proj (f y) (E₁ w).1, Q (f y) (E₁ w).2) := rfl
  have QfR (a : (Fin r → ℝ) × B.manifold) (ha : a.2 ∈ B.disc.core) :
      Q (f (R a)) = P (WithLp.ofLp (discProjection B.disc a.2)) := by
    rw [fR a ha, B.map_box, Qtube]
  let framing : StableFraming (manifoldModel (j + n)) (coeff.bundle.pullback fmap) x.stab :=
    { toFun := F
      continuous := Fcont
      apply_proj := fun y v w u => by
        change F y (v, bundle.proj (f y) w, u) = F y (v, w, u)
        rcases hcover y with ⟨p, hp, rfl⟩ | ⟨a, ha, rfl⟩
        · erw [FvL p hp, FLv, FLv, projv, E₁.apply_symm_apply, fL p hp]
          have t : T p ((DL p).inverse v, ξ.bundle.proj (x.map p) (E₁ w).1, u) =
              T p ((DL p).inverse v, (E₁ w).1, u) := x.framing.apply_proj p _ _ _
          simp only [t, Qout p hp]
        · have fa : f (R a) = x.map (B.box (g a)) := fR a ha
          erw [FvR a ha, FRv, FRv, projv, E₁.apply_symm_apply, QfR a ha]
          dsimp only
          erw [ΦP a.2 ha, fa]
          have t (z : V) : T (B.box (g a)) (z, ξ.bundle.proj (x.map (B.box (g a))) (E₁ w).1, u) =
              T (B.box (g a)) (z, (E₁ w).1, u) := x.framing.apply_proj _ _ _ _
          simp only [t]
      bijOn := fun y => by
        change BijOn (F y) {p : V × Am × S | bundle.proj (f y) p.2.1 = p.2.1} univ
        have fixed (w : Am) (hw : bundle.proj (f y) w = w) :
            ξ.bundle.proj (f y) (E₁ w).1 = (E₁ w).1 ∧ Q (f y) (E₁ w).2 = (E₁ w).2 := by
          have h := congrArg E₁ hw
          rw [projv, E₁.apply_symm_apply, Prod.ext_iff] at h
          exact h
        have unfixed (w₁ : Fin ξ.bundle.amb → ℝ) (w₂) (h₁ : ξ.bundle.proj (f y) w₁ = w₁)
            (h₂ : Q (f y) w₂ = w₂) :
            bundle.proj (f y) (E₁.symm (w₁, w₂)) = E₁.symm (w₁, w₂) := by
          rw [projv, E₁.apply_symm_apply, h₁, h₂]
        rcases hcover y with ⟨p, hp, rfl⟩ | ⟨a, ha, rfl⟩
        · have fy : f (L p) = x.map p := fL p hp
          have old := x.framing.bijOn p
          refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
          · rintro ⟨v, w, u⟩ h ⟨v', w', u'⟩ h' e
            have k := fixed w h
            have k' := fixed w' h'
            rw [fy, Qout p hp] at k k'
            rw [FvL p hp, FLv, FLv, Prod.ext_iff, Prod.ext_iff] at e
            have eγ := E₂.symm.injective e.2.1
            rw [Prod.ext_iff] at eγ
            have inner : ((DL p).inverse v, (E₁ w).1, u) = ((DL p).inverse v', (E₁ w').1, u') := by
              refine old.injOn k.1 k'.1 ?_
              exact Prod.ext e.1 (Prod.ext eγ.1 e.2.2)
            simp only [Prod.mk.injEq] at inner
            have ev : v = v' := by
              rw [← (DLinv p hp).self_apply_inverse v, ← (DLinv p hp).self_apply_inverse v',
                inner.1]
            have e2 : (E₁ w).2 = (E₁ w').2 := by
              rw [← k.2, ← k'.2]
              exact Prod.ext rfl eγ.2
            have ew : w = w' := E₁.injective (Prod.ext inner.2.1 e2)
            rw [ev, ew, inner.2.2]
          · rintro ⟨o₁, o₂, o₃⟩ -
            obtain ⟨⟨v₀, w₀, u₀⟩, hw₀, e₀⟩ := old.surjOn (mem_univ (o₁, (E₂ o₂).1, o₃))
            refine ⟨(DL p v₀, E₁.symm (w₀, (0, (E₂ o₂).2)), u₀), ?_, ?_⟩
            · refine unfixed _ _ (by rw [fy]; exact hw₀) ?_
              rw [fy, Qout p hp]
            · erw [FvL p hp, FLv, E₁.apply_symm_apply, (DLinv p hp).inverse_apply_self]
              have e₁ : T p (v₀, w₀, u₀) = (o₁, (E₂ o₂).1, o₃) := e₀
              rw [e₁]
              exact Prod.ext rfl (Prod.ext (E₂.symm_apply_apply o₂) rfl)
        · have fy : f (R a) = x.map (B.box (g a)) := fR a ha
          have old := x.framing.bijOn (B.box (g a))
          have Φb := Φbij a.2 ha
          have Qa := QfR a ha
          refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
          · rintro ⟨v, w, u⟩ h ⟨v', w', u'⟩ h' e
            have k := fixed w h
            have k' := fixed w' h'
            rw [Qa] at k k'
            rw [fy] at k k'
            rw [FvR a ha, FRv, FRv, Prod.ext_iff, Prod.ext_iff] at e
            have eγ := E₂.symm.injective e.2.1
            rw [Prod.ext_iff] at eγ
            set αμ := (DR a).inverse v with hαμ
            set αμ' := (DR a).inverse v' with hαμ'
            set c := Φ a.2 (αμ.2, (E₁ w).2) with hc
            set c' := Φ a.2 (αμ'.2, (E₁ w').2) with hc'
            have inner : (Db (g a) (αμ.1, toE c.1), (E₁ w).1, u) =
                (Db (g a) (αμ'.1, toE c'.1), (E₁ w').1, u') := by
              refine old.injOn k.1 k'.1 ?_
              exact Prod.ext e.1 (Prod.ext eγ.1 e.2.2)
            simp only [Prod.mk.injEq] at inner
            have eD := (Dbbij (g a)).1 inner.1
            simp only [Prod.mk.injEq] at eD
            have ec : c = c' := Prod.ext
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.injective eD.2) eγ.2
            have eμ : (αμ.2, (E₁ w).2) = (αμ'.2, (E₁ w').2) := Φb.injOn k.2 k'.2 ec
            simp only [Prod.mk.injEq] at eμ
            have ev : v = v' := by
              rw [← (DRinv a ha).self_apply_inverse v, ← (DRinv a ha).self_apply_inverse v',
                ← hαμ, ← hαμ', show αμ = αμ' from Prod.ext eD.1 eμ.1]
            have ew : w = w' := E₁.injective (Prod.ext inner.2.1 eμ.2)
            rw [ev, ew, inner.2.2]
          · rintro ⟨o₁, o₂, o₃⟩ -
            obtain ⟨⟨v₀, w₀, u₀⟩, hw₀, e₀⟩ := old.surjOn (mem_univ (o₁, (E₂ o₂).1, o₃))
            obtain ⟨d, hd⟩ := (Dbbij (g a)).2 v₀
            obtain ⟨⟨μ, w₂⟩, hw₂, ec⟩ := Φb.surjOn (mem_univ (WithLp.ofLp d.2, (E₂ o₂).2))
            refine ⟨(DR a (d.1, μ), E₁.symm (w₀, w₂), u₀), ?_, ?_⟩
            · refine unfixed _ _ (by rw [fy]; exact hw₀) ?_
              rw [Qa]
              exact hw₂
            · rw [FvR a ha, FRv, E₁.apply_symm_apply,
                (DRinv a ha).inverse_apply_self (d.1, μ)]
              change (let c := Φ a.2 (μ, w₂)
                let y := T (B.box (g a)) (Db (g a) (d.1, toE c.1), w₀, u₀)
                (y.1, E₂.symm (y.2.1, c.2), y.2.2)) = (o₁, o₂, o₃)
              rw [ec]
              have ed : (d.1, toE (WithLp.ofLp d.2)) = d :=
                Prod.ext rfl (WithLp.toLp_ofLp 2 d.2)
              dsimp only
              rw [ed, hd]
              have e₁ : T (B.box (g a)) (v₀, w₀, u₀) = (o₁, (E₂ o₂).1, o₃) := e₀
              rw [e₁]
              exact Prod.ext rfl (Prod.ext (E₂.symm_apply_apply o₂) rfl) }
  have normmap : ∀ y ∈ (manifoldModel (j + n)).boundary X,
      ‖((fmap y).1 : EuclideanSpace ℝ (Fin j))‖ = 1 := by
    intro y hy
    obtain ⟨p, hp, rfl, hb⟩ := boundaryL y hy
    change ‖((f (L p)).1 : EuclideanSpace ℝ (Fin j))‖ = 1
    rw [fL p hp]
    exact x.norm_map p hb
  have framing_collar : ∀ a : collarDomain j n O, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
      framing.toFun (col.toFun a)
          (mfderiv (collarModel j n) (manifoldModel (j + n)) col.toFun a v, w, u) =
        (appendStab j n (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord a v),
          coeff.triv (fmap (col.toFun a)) w, u) := by
    intro a ha v w u
    set p := x.collar.toFun a with hp
    have po : p ∈ B.outside := collar_out a
    have dc : MDifferentiableAt (collarModel j n) (manifoldModel (j + n)) x.collar.toFun a :=
      (x.collar.isLocalDiffeomorph a).contMDiffAt.mdifferentiableAt h1
    have dL : MDifferentiableAt (manifoldModel (j + n)) (manifoldModel (j + n)) L p :=
      (hL p po).contMDiffAt.mdifferentiableAt h1
    have chain : mfderiv (collarModel j n) (manifoldModel (j + n)) col.toFun a v =
        DL p (mfderiv (collarModel j n) (manifoldModel (j + n)) x.collar.toFun a v) :=
      DFunLike.congr_fun (mfderiv_comp a dL dc) v
    change F (L p) (mfderiv (collarModel j n) (manifoldModel (j + n)) col.toFun a v, w, u) =
      (_, coeff.triv (f (L p)) w, u)
    erw [chain, FvL p po, FLv, (DLinv p po).inverse_apply_self, fL p po]
    have old : T p (mfderiv (collarModel j n) (manifoldModel (j + n)) x.collar.toFun a v,
        (E₁ w).1, u) =
        (appendStab j n (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord a v),
          ξ.triv (x.map p) (E₁ w).1, u) := x.framing_collar a ha v (E₁ w).1 u
    rw [old]
    have tr : coeff.triv (x.map p) w =
        E₂.symm (ξ.triv (x.map p) (E₁ w).1, (Q (x.map p) (E₁ w).2).2) := rfl
    rw [tr, Qout p po]
  let x' : NormalRep coeff :=
    { manifold := X
      map := fmap
      norm_map := normmap
      collar := col
      stab := x.stab
      framing := framing
      framing_collar := framing_collar }
  refine ⟨coeff, x', L, R, rfl, rfl, rfl, hL, hR, hcover, Linj, hRR, hLR, hint, fun _ => rfl, fL, fR,
    fun z hz w => ?_, fun p hp v w₁ w₂ u => ?_, fun hm ε ε' => ?_⟩
  · have e : Q z (E₁ w).2 = (0, (E₁ w).2.2) := flat z hz _
    change E₁.symm (ξ.bundle.proj z (E₁ w).1, Q z (E₁ w).2) = _
    rw [e]
    rfl
  · have e : F (L p) (DL p v, E₁.symm (w₁, w₂), u) = FL p (DL p v, E₁.symm (w₁, w₂), u) := by
      rw [FvL p hp]
    have val : FL p (DL p v, E₁.symm (w₁, w₂), u) =
        ((T p (v, w₁, u)).1, E₂.symm ((T p (v, w₁, u)).2.1, w₂.2), (T p (v, w₁, u)).2.2) := by
      rw [FLv, (DLinv p hp).inverse_apply_self, E₁.apply_symm_apply]
    exact ⟨congrArg Prod.fst (e.trans val), congrArg (fun z => z.2.1) (e.trans val),
      congrArg (fun z => z.2.2) (e.trans val)⟩
  · obtain ⟨F, G, Fc, Finj, Pfix, Fflat⟩ := frames hm
    refine B.exists_frameSign bundle rfl rfl Q F G Fc Finj (fun a v => ?_) Fflat
      (fun z hz w => ?_) (fun z β K t => ?_) ε ε'
    · rw [Qtube]
      exact Pfix _ v
    · by_cases h : ∃ a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin (m + 1)), ‖a.2‖ ≤ 1 ∧ B.tube a = z
      · obtain ⟨a, -, rfl⟩ := h
        rw [Qtube]
        refine Pout _ ?_ w
        have big : ¬‖a.2‖ < 1 / 2 := fun hc => hz a hc rfl
        simpa using le_of_not_gt big
      · exact Qfar z (fun a ha' e => h ⟨a, ha', e⟩) w
    · set w := twistedFrame (a := ξ.bundle.amb) (a' := ξ.bundle.amb + ((m + 1) + (m + 1)))
        (b := ξ.bundle.rank) (b' := ξ.bundle.rank + (m + 1)) rfl rfl β K t with hw
      have e : E₁ w = (β (E₂ t).1, K (E₂ t).2) := E₁.apply_symm_apply _
      change E₁.symm (ξ.bundle.proj z (E₁ w).1, Q z (E₁ w).2) = _
      rw [e]
      rfl

end NormalBox

end Novikov.WallSurgery.Tori
