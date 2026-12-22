module

public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Realization.CornerData

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel IsCorner
  RelativeCobordism)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Normal

universe u

section Pull

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {s t : ℕ}

def pullFraming {η : ProjectionBundle M'} (G : StableFraming I' η s) (f : C(M, M'))
    (Φ : M → (E × (Fin t → ℝ)) ≃L[ℝ] (E' × (Fin s → ℝ)))
    (hΦ : Continuous fun z : TangentBundle I M × (Fin t → ℝ) =>
      ((⟨f z.1.proj, (Φ z.1.proj (z.1.2, z.2)).1⟩ : TangentBundle I' M'),
        (Φ z.1.proj (z.1.2, z.2)).2))
    (Q : (E' × (Fin η.rank → ℝ) × (Fin s → ℝ)) ≃L[ℝ] (E × (Fin η.rank → ℝ) × (Fin t → ℝ))) :
    StableFraming I (η.pullback f) t where
  toFun x := Q.toContinuousLinearMap.comp
    ((show (E' × (Fin η.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] E' × (Fin η.rank → ℝ) × (Fin s → ℝ) from
        G.toFun (f x)).comp
      (((ContinuousLinearMap.fst ℝ E' (Fin s → ℝ)).comp ((Φ x).toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ E ((Fin η.amb → ℝ) × (Fin t → ℝ))).prod
            ((ContinuousLinearMap.snd ℝ (Fin η.amb → ℝ) (Fin t → ℝ)).comp
              (ContinuousLinearMap.snd ℝ E _))))).prod
        (((ContinuousLinearMap.fst ℝ (Fin η.amb → ℝ) (Fin t → ℝ)).comp
            (ContinuousLinearMap.snd ℝ E _)).prod
          ((ContinuousLinearMap.snd ℝ E' (Fin s → ℝ)).comp ((Φ x).toContinuousLinearMap.comp
            ((ContinuousLinearMap.fst ℝ E ((Fin η.amb → ℝ) × (Fin t → ℝ))).prod
              ((ContinuousLinearMap.snd ℝ (Fin η.amb → ℝ) (Fin t → ℝ)).comp
                (ContinuousLinearMap.snd ℝ E _))))))))
  continuous := by
    have h : Continuous fun z : TangentBundle I M × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
        ((⟨f z.1.proj, (Φ z.1.proj (z.1.2, z.2.2)).1⟩ : TangentBundle I' M'),
          (Φ z.1.proj (z.1.2, z.2.2)).2) :=
      hΦ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact Q.continuous.comp (G.continuous.comp ((continuous_fst.comp h).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp h))))
  apply_proj x v w c := by
    have h : ∀ (v : E') (w : Fin η.amb → ℝ) (c : Fin s → ℝ),
        (show E' × (Fin η.rank → ℝ) × (Fin s → ℝ) from
          G.toFun (f x) (v, η.proj (f x) w, c)) = G.toFun (f x) (v, w, c) := G.apply_proj (f x)
    exact congrArg Q (h _ _ _)
  bijOn x := by
    have hG : BijOn (show (E' × (Fin η.amb → ℝ) × (Fin s → ℝ)) →
        E' × (Fin η.rank → ℝ) × (Fin s → ℝ) from G.toFun (f x))
        {p | η.proj (f x) p.2.1 = p.2.1} univ := G.bijOn (f x)
    let e : (E × (Fin η.amb → ℝ) × (Fin t → ℝ)) ≃ (E' × (Fin η.amb → ℝ) × (Fin s → ℝ)) :=
      { toFun := fun p => ((Φ x (p.1, p.2.2)).1, p.2.1, (Φ x (p.1, p.2.2)).2)
        invFun := fun q => (((Φ x).symm (q.1, q.2.2)).1, q.2.1, ((Φ x).symm (q.1, q.2.2)).2)
        left_inv := fun p => by
          dsimp only
          rw [Prod.mk.eta, (Φ x).symm_apply_apply]
        right_inv := fun q => by
          dsimp only
          rw [Prod.mk.eta, (Φ x).apply_symm_apply] }
    exact Q.bijective.bijOn_univ.comp (bijOn_comp_of_proj (P := fun a => η.proj (f x) a = a) hG
      e.bijective fun _ => rfl)

theorem homotopic_pullFraming {η : ProjectionBundle M'} {G G' : StableFraming I' η s}
    (h : G.Homotopic G') (f : C(M, M')) (Φ : M → (E × (Fin t → ℝ)) ≃L[ℝ] (E' × (Fin s → ℝ)))
    (hΦ : Continuous fun z : TangentBundle I M × (Fin t → ℝ) =>
      ((⟨f z.1.proj, (Φ z.1.proj (z.1.2, z.2)).1⟩ : TangentBundle I' M'),
        (Φ z.1.proj (z.1.2, z.2)).2))
    (Q : (E' × (Fin η.rank → ℝ) × (Fin s → ℝ)) ≃L[ℝ] (E × (Fin η.rank → ℝ) × (Fin t → ℝ))) :
    (pullFraming G f Φ hΦ Q).Homotopic (pullFraming G' f Φ hΦ Q) := by
  obtain ⟨Ψ, h0, h1, hc⟩ := h
  refine ⟨fun τ => pullFraming (Ψ τ) f Φ hΦ Q,
    congrArg (fun K : StableFraming I' η s => pullFraming K f Φ hΦ Q) h0,
    congrArg (fun K : StableFraming I' η s => pullFraming K f Φ hΦ Q) h1, ?_⟩
  have hb : Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) ×
      (Fin t → ℝ) => ((⟨f p.2.1.proj, (Φ p.2.1.proj (p.2.1.2, p.2.2.2)).1⟩ : TangentBundle I' M'),
        (Φ p.2.1.proj (p.2.1.2, p.2.2.2)).2) :=
    hΦ.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have h' := hc.comp (continuous_fst.prodMk ((continuous_fst.comp hb).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk (continuous_snd.comp hb))))
  exact Q.continuous.comp h'

theorem exists_copy {η : ProjectionBundle M'} {g φ : C(M, M')}
    (h : ∀ x, η.proj (g x) = η.proj (φ x)) (F : StableFraming I (η.pullback g) t) :
    ∃ F' : StableFraming I (η.pullback φ) t, ∀ x p, F'.toFun x p = F.toFun x p := by
  refine ⟨{
    toFun := F.toFun
    continuous := F.continuous
    apply_proj := fun x v w u => ?_
    bijOn := fun x => ?_ }, fun _ _ => rfl⟩
  · have k := F.apply_proj x v w u
    change F.toFun x (v, η.proj (g x) w, u) = F.toFun x (v, w, u) at k
    rw [h x] at k
    exact k
  · have k := F.bijOn x
    change BijOn (F.toFun x) {p | η.proj (g x) p.2.1 = p.2.1} univ at k
    rw [h x] at k
    exact k

theorem homotopic_pullFraming_path {η : ProjectionBundle M'} (G : StableFraming I' η s)
    (f : unitInterval → C(M, M'))
    (Φ : unitInterval → M → (E × (Fin t → ℝ)) ≃L[ℝ] (E' × (Fin s → ℝ)))
    (hΦ : ∀ τ, Continuous fun z : TangentBundle I M × (Fin t → ℝ) =>
      ((⟨f τ z.1.proj, (Φ τ z.1.proj (z.1.2, z.2)).1⟩ : TangentBundle I' M'),
        (Φ τ z.1.proj (z.1.2, z.2)).2))
    (hΦc : Continuous fun z : unitInterval × TangentBundle I M × (Fin t → ℝ) =>
      ((⟨f z.1 z.2.1.proj, (Φ z.1 z.2.1.proj (z.2.1.2, z.2.2)).1⟩ : TangentBundle I' M'),
        (Φ z.1 z.2.1.proj (z.2.1.2, z.2.2)).2))
    (Q : (E' × (Fin η.rank → ℝ) × (Fin s → ℝ)) ≃L[ℝ] (E × (Fin η.rank → ℝ) × (Fin t → ℝ)))
    (φ : C(M, M')) (hφ : ∀ τ x, η.proj (f τ x) = η.proj (φ x))
    {F F' : StableFraming I (η.pullback φ) t}
    (hF : ∀ x p, F.toFun x p = (pullFraming G (f 0) (Φ 0) (hΦ 0) Q).toFun x p)
    (hF' : ∀ x p, F'.toFun x p = (pullFraming G (f 1) (Φ 1) (hΦ 1) Q).toFun x p) :
    F.Homotopic F' := by
  have hc : ∀ τ, ∃ Fτ : StableFraming I (η.pullback φ) t,
      ∀ x p, Fτ.toFun x p = (pullFraming G (f τ) (Φ τ) (hΦ τ) Q).toFun x p :=
    fun τ => exists_copy (hφ τ) (pullFraming G (f τ) (Φ τ) (hΦ τ) Q)
  choose Ψ hΨ using hc
  refine ⟨Ψ, StableFraming.ext_toFun fun x p => (hΨ 0 x p).trans (hF x p).symm,
    StableFraming.ext_toFun fun x p => (hΨ 1 x p).trans (hF' x p).symm, ?_⟩
  have e : (fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
      (Ψ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2)) = fun p =>
      (pullFraming G (f p.1) (Φ p.1) (hΦ p.1) Q).toFun p.2.1.proj (p.2.1.2, p.2.2) :=
    funext fun p => hΨ p.1 p.2.1.proj (p.2.1.2, p.2.2)
  refine Eq.mpr (congrArg Continuous e) ?_
  have hb : Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) ×
      (Fin t → ℝ) => ((⟨f p.1 p.2.1.proj, (Φ p.1 p.2.1.proj (p.2.1.2, p.2.2.2)).1⟩ :
        TangentBundle I' M'), (Φ p.1 p.2.1.proj (p.2.1.2, p.2.2.2)).2) :=
    hΦc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact Q.continuous.comp (G.continuous.comp ((continuous_fst.comp hb).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk (continuous_snd.comp hb))))

end Pull

def splitLast (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℕ) :
    (E × (Fin (s + 1) → ℝ)) ≃ₗ[ℝ] ((E × ℝ) × (Fin s → ℝ)) where
  toFun p := ((p.1, p.2 (Fin.last s)), fun i => p.2 i.castSucc)
  invFun q := (q.1.1, Fin.snoc (α := fun _ => ℝ) q.2 q.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    refine Prod.ext rfl (funext fun i => ?_)
    change (Fin.snoc (α := fun _ => ℝ) (fun i => p.2 i.castSucc) (p.2 (Fin.last s)) :
      Fin (s + 1) → ℝ) i = p.2 i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast j => rw [Fin.snoc_castSucc]
  right_inv q := by
    refine Prod.ext (Prod.ext rfl ?_) (funext fun i => ?_)
    · change (Fin.snoc (α := fun _ => ℝ) q.2 q.1.2 : Fin (s + 1) → ℝ) (Fin.last s) = q.1.2
      rw [Fin.snoc_last]
    · change (Fin.snoc (α := fun _ => ℝ) q.2 q.1.2 : Fin (s + 1) → ℝ) i.castSucc = q.2 i
      rw [Fin.snoc_castSucc]

def resIso {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {s : ℕ}
    (A : (E × ℝ) ≃L[ℝ] E') : (E × (Fin (s + 1) → ℝ)) ≃L[ℝ] (E' × (Fin s → ℝ)) :=
  ((splitLast E s).trans (A.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (Fin s → ℝ)))
    ).toContinuousLinearEquiv

def resOut {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] (r s : ℕ)
    (Λ : (E × ℝ) ≃L[ℝ] E') : (E' × (Fin r → ℝ) × (Fin s → ℝ)) ≃L[ℝ]
      (E × (Fin r → ℝ) × (Fin (s + 1) → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ((Λ.symm z.1).1, z.2.1, Fin.snoc (α := fun _ => ℝ) z.2.2 (Λ.symm z.1).2)
      map_add' := fun a b => by
        refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
        · change (Λ.symm (a.1 + b.1)).1 = (Λ.symm a.1).1 + (Λ.symm b.1).1
          rw [map_add]
          rfl
        · change (Fin.snoc (α := fun _ => ℝ) (a.2.2 + b.2.2) (Λ.symm (a.1 + b.1)).2 :
            Fin (s + 1) → ℝ) i = (Fin.snoc (α := fun _ => ℝ) a.2.2 (Λ.symm a.1).2 :
              Fin (s + 1) → ℝ) i + (Fin.snoc (α := fun _ => ℝ) b.2.2 (Λ.symm b.1).2 :
                Fin (s + 1) → ℝ) i
          induction i using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, map_add]
            rfl
          | cast j => simp only [Fin.snoc_castSucc, Pi.add_apply]
      map_smul' := fun c a => by
        refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
        · change (Λ.symm (c • a.1)).1 = c • (Λ.symm a.1).1
          rw [map_smul]
          rfl
        · change (Fin.snoc (α := fun _ => ℝ) (c • a.2.2) (Λ.symm (c • a.1)).2 : Fin (s + 1) → ℝ) i =
            c * (Fin.snoc (α := fun _ => ℝ) a.2.2 (Λ.symm a.1).2 : Fin (s + 1) → ℝ) i
          induction i using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, map_smul]
            rfl
          | cast j => simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      invFun := fun w => (Λ (w.1, w.2.2 (Fin.last s)), w.2.1, fun i => w.2.2 i.castSucc)
      left_inv := fun z => by
        refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
        · change Λ ((Λ.symm z.1).1, (Fin.snoc (α := fun _ => ℝ) z.2.2 (Λ.symm z.1).2 :
            Fin (s + 1) → ℝ) (Fin.last s)) = z.1
          rw [Fin.snoc_last, Prod.mk.eta, Λ.apply_symm_apply]
        · exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
      right_inv := fun w => by
        refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
        · change (Λ.symm (Λ (w.1, w.2.2 (Fin.last s)))).1 = w.1
          rw [Λ.symm_apply_apply]
        · change (Fin.snoc (α := fun _ => ℝ) (fun i => w.2.2 i.castSucc)
            (Λ.symm (Λ (w.1, w.2.2 (Fin.last s)))).2 : Fin (s + 1) → ℝ) i = w.2.2 i
          rw [Λ.symm_apply_apply]
          induction i using Fin.lastCases with
          | last => rw [Fin.snoc_last]
          | cast j => rw [Fin.snoc_castSucc] }

end Novikov.WallSurgery.Realization
