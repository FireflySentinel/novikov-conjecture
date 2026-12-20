module

public import Novikov.StableStageRelations

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents Opposite HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u v

private theorem compatibleSections (X : ℤ → Type u)
    (p : ∀ k, X (k+1) → X k) (hp : ∀ k, Function.Surjective (p k))
    (b : ℤ) (a : X b) :
    ∃ v : ∀ k, X k, v b = a ∧ ∀ k, p k (v (k+1)) = v k := by
  let up : ∀ k, b ≤ k → X k → X (k+1) := fun k _ x => (hp k x).choose
  let down : ∀ k, k ≤ b → X k → X (k-1) := fun k _ x => p (k-1) (cast (by simp) x)
  let v := fun k : ℤ => Int.inductionOn' (motive:=X) k b a up down
  refine ⟨v, Int.inductionOn'_self, ?_⟩
  intro k
  by_cases h : b ≤ k
  · unfold v
    rw [Int.inductionOn'_add_one h]
    exact (hp k _).choose_spec
  · obtain ⟨t, rfl⟩ : ∃ t, k = t-1 := ⟨k+1,by omega⟩
    have he : v (t-1) = down t (by omega) (v t) := Int.inductionOn'_sub_one (by omega)
    have hg (i l : ℤ) (e : i=l) : cast (congrArg X e) (v i) = v l := by subst l; rfl
    exact (congrArg (p (t-1)) (hg t (t-1+1) (by omega)).symm).trans he.symm

namespace RationalStableSemiSimplicialData

variable (P : RationalStableSemiSimplicialData.{u}) (M : ModuleCat.{u} ℚ) (j : ℤ)
    (φ : ∀ k n, (P.level k).obj (op ⦋n⦌ₛ) → M)

include φ in
private theorem rawLevelLift (k : ℤ) :
    ∃ g : (P.shiftedLevelChains k).X j ⟶ M,
      ∀ (n : ℕ) (h : (n:ℤ)-k=j) (x : (P.level k).obj (op ⦋n⦌ₛ)),
        g (((P.levelChains k).extendXIso (stableLevelEmbedding k) h).inv
          (Finsupp.single x (1:ℚ))) = φ k n x := by
  by_cases hk : ∃ n : ℕ, (n:ℤ)-k=j
  · obtain ⟨m, hm⟩ := hk
    let l : ((P.level k).obj (op ⦋m⦌ₛ) →₀ ℚ) →ₗ[ℚ] M :=
      Finsupp.lsum (R:=ℚ) ℚ (fun x => LinearMap.toSpanSingleton ℚ _ (φ k m x))
    let e := (P.levelChains k).extendXIso (stableLevelEmbedding k) hm
    refine ⟨e.hom ≫ ModuleCat.ofHom l, ?_⟩
    intro n h x
    have hnm : n=m := by omega
    subst n
    change (e.inv ≫ e.hom ≫ ModuleCat.ofHom l) (Finsupp.single x (1:ℚ)) = _
    have he := e.inv_hom_id_assoc (ModuleCat.ofHom l)
    refine (ConcreteCategory.congr_hom he _).trans ?_
    change l (Finsupp.single x (1:ℚ)) = _
    simp [l,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply]
  · exact ⟨0, fun n h _ => False.elim (hk ⟨n,h⟩)⟩

include φ in
private theorem rawLift :
    ∃ g : P.rawChains.X j ⟶ M, ∀ k n h x, g (P.rawGenerator k n j h x) = φ k n x := by
  choose f hf using rawLevelLift P M j φ
  let E := eval (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) j
  let hc := isColimitOfHasCoproductOfPreservesColimit E P.shiftedLevelChains
  refine ⟨Cofan.IsColimit.desc hc f,?_⟩
  intro k n h x
  have he : (Sigma.ι P.shiftedLevelChains k).f j ≫ Cofan.IsColimit.desc hc f = f k :=
    Cofan.IsColimit.fac hc f k
  exact (ConcreteCategory.congr_hom he
    (((P.levelChains k).extendXIso (stableLevelEmbedding k) h).inv (Finsupp.single x (1:ℚ)))).trans
      (hf k n h x)

end RationalStableSemiSimplicialData

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (d : AdditiveAdjoint C) (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (M : ModuleCat.{max u v} ℚ)

private abbrev stageFunctions (k : ℤ) :=
  ∀ n : ℕ, {f : ProjectiveAd d k ⦋n⦌ₛ → M // f (zeroProjectiveAdAt d z hz k ⦋n⦌ₛ) = 0}

private def stageRestrict (k : ℤ) (f : stageFunctions d z hz M (k+1)) :
    stageFunctions d z hz M k :=
  fun n => ⟨fun x => (f (n+1)).val (coneProjectiveAdAt d z hz x), by
    exact (congrArg (f (n+1)).val (coneProjectiveAdAt_zero d z hz k ⦋n⦌ₛ)).trans
      (f (n+1)).property⟩

private theorem stageRestrict_surjective (k : ℤ) :
    Function.Surjective (stageRestrict d z hz M k) := by
  intro f
  let e (n : ℕ) := coneProjectiveAdAt d z hz (k:=k) (S:=⦋n⦌ₛ)
  have hi (n : ℕ) : Function.Injective (e n) := coneProjectiveAdAt_injective d z hz
  let g : stageFunctions d z hz M (k+1) := by
    intro m
    cases m with
    | zero => exact ⟨fun _ => 0, rfl⟩
    | succ n => exact ⟨Function.extend (e n) (f n).val (fun _ => 0), by
        have he : e n (zeroProjectiveAdAt d z hz k ⦋n⦌ₛ) =
            zeroProjectiveAdAt d z hz (k+1) ⦋n+1⦌ₛ := coneProjectiveAdAt_zero d z hz k _
        rw [← he,(hi n).extend_apply]
        exact (f n).property⟩
  refine ⟨g, ?_⟩
  funext n
  apply Subtype.ext
  funext x
  exact (hi n).extend_apply (f n).val (fun _ => (0 : M)) x

theorem stableStage_extension (k : ℤ) (m : ℕ) (j : ℤ) (h : (m:ℤ)-k=j)
    (f : ProjectiveAd d k ⦋m⦌ₛ → M) (hf : f (zeroProjectiveAdAt d z hz k ⦋m⦌ₛ) = 0) :
    let P := projectiveStableSemiSimplicialDataAt d z hz
    ∃ F : P.stableChains.X j →ₗ[ℚ] M, ∀ A, F (P.stableGenerator k m j h A) = f A := by
  intro P
  let a : stageFunctions d z hz M k := fun n =>
    if e : m = n then e ▸ (⟨f,hf⟩ : {g : ProjectiveAd d k ⦋m⦌ₛ → M //
      g (zeroProjectiveAdAt d z hz k ⦋m⦌ₛ) = 0}) else ⟨fun _ => 0, rfl⟩
  obtain ⟨v, hv, hc⟩ := compatibleSections (stageFunctions d z hz M)
    (stageRestrict d z hz M) (stageRestrict_surjective d z hz M) k a
  obtain ⟨g,hg⟩ := RationalStableSemiSimplicialData.rawLift P M j (fun t n => (v t n).val)
  have hker : P.relationSubmodule j ≤ LinearMap.ker g.hom := by
    have he : P.relationSubmodule j = Submodule.span ℚ (P.relations j) :=
      projectiveStableRelationSubmodule_eq d z hz j
    rw [he, Submodule.span_le]
    rintro x (⟨t,n,A,e,hA,rfl⟩ | ⟨t,n,A,B,e,hAB,rfl⟩)
    · have hzero : A = zeroProjectiveAdAt d z hz t ⦋n⦌ₛ := Subtype.ext hA
      subst A
      change g (P.rawGenerator t n j e _) = 0
      exact (hg t n e (zeroProjectiveAdAt d z hz t ⦋n⦌ₛ)).trans (v t n).property
    · have hcB : B = coneProjectiveAdAt d z hz A := Subtype.ext hAB
      subst B
      change g (P.rawGenerator (t+1) (n+1) j _ _ - P.rawGenerator t n j e A) = 0
      rw [map_sub, sub_eq_zero]
      exact (hg (t+1) (n+1) (by omega) (coneProjectiveAdAt d z hz A)).trans
        ((congrArg (fun w : stageFunctions d z hz M t => (w n).val A) (hc t)).trans
          (hg t n e A).symm)
  refine ⟨(P.relationSubmodule j).liftQ g.hom hker, ?_⟩
  intro A
  change g (P.rawGenerator k m j h A) = f A
  rw [hg, hv]
  simp [a]

end AdditiveAdjoint

end Novikov
