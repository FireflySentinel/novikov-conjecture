module

public import Novikov.WallSurgery.Tori.InteriorSurgery
public import Novikov.WallSurgery.Normal.BelowMiddle

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism SurgeryTube
  Surgery HandleSphere)
open Novikov.TopologicalMicrobundle Novikov.Fibering.Finiteness

universe u v

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {N : ℕ}

theorem normalBordant_of_interiorSteps {P P' : NormalMap.{u} ξ (N + 1)}
    (h : Relation.ReflTransGen InteriorStep P P') : NormalBordant P P' := by
  induction h with
  | refl => exact NormalBordant.self P
  | tail _ hs ih =>
    obtain ⟨q, ⟨S⟩⟩ := hs
    exact ih.trans ⟨S.boundary, S.total, ⟨S.bordism⟩⟩

structure InteriorKillingState (P : NormalMap.{u} ξ (N + 1)) (q : ℕ) {n : ℕ}
    (α : Fin n → SphereDatum P.map q) (A : Finset (Fin n)) where
  result : NormalMap.{u} ξ (N + 1)
  steps : Relation.ReflTransGen InteriorStep P result
  space : Type u
  [topology : TopologicalSpace space]
  incl : C(P.manifold, space)
  side : C(result.manifold, space)
  map : C(space, X)
  map_incl : map.comp incl = P.map
  map_side : map.comp side = result.map
  incl_connected : IsConnectedBelowMap q incl
  side_connected : IsConnectedMap q side
  killed : ∀ m ∈ A, ((α m).push incl map map_incl).IsTrivial

variable (hstep : ∀ (Q : NormalMap.{u} ξ (N + 1)) (q : ℕ), 2 * q ≤ N + 1 →
  ∀ γ : SphereDatum Q.map q, ∃ (Q' : NormalMap.{u} ξ (N + 1)) (S : NormalSurgery Q Q' q),
    γ.Homotopic S.sphere)

include hstep

theorem InteriorKillingState.nonempty_insert {P : NormalMap.{u} ξ (N + 1)} {q : ℕ}
    (hq : 2 * q ≤ N + 1) {n : ℕ} {α : Fin n → SphereDatum P.map q} {A : Finset (Fin n)}
    (st : InteriorKillingState P q α A) (m : Fin n) :
    Nonempty (InteriorKillingState P q α (insert m A)) := by
  obtain ⟨Q, hQ, Z, i, j, Φ, hi, hj, ci, cj, killed⟩ := st
  obtain ⟨γ', hγ'⟩ := exists_homotopic_push cj ((α m).push i Φ hi)
  let γ : SphereDatum Q.map q :=
    ⟨γ'.sphere, γ'.disc, fun z => (γ'.disc_sphere z).trans (DFunLike.congr_fun hj _)⟩
  have hγ : (γ.push j Φ hj).Homotopic ((α m).push i Φ hi) := hγ'
  obtain ⟨Q', S, hγβ⟩ := hstep Q q hq γ
  have hdim : q + S.normalDim = N + 1 := S.tube.dim_eq
  have hβs : ∀ z, S.sphere.sphere z = S.tube.toFun (z, 0) := S.sphere_eq
  have hβd : ∀ x, S.bordism.map (S.trace.coreDisc x) = S.sphere.disc x := S.map_coreDisc
  have hQQ' : Relation.ReflTransGen InteriorStep P Q' := hQ.tail ⟨q, ⟨S⟩⟩
  obtain ⟨D, _, a, b, H, hdesc, ha, hb⟩ := exists_doubleMappingCylinder j (lowerMap S.total)
  have hlow : S.bordism.map.comp (lowerMap S.total) = Q.map := ContinuousMap.ext S.bordism.map_lower
  obtain ⟨Φ', hΦa, hΦb, hΦH⟩ := hdesc Φ S.bordism.map (hj.trans hlow.symm)
  have hai : Φ'.comp (a.comp i) = P.map := by
    rw [← ContinuousMap.comp_assoc, hΦa, hi]
  have hup : Φ'.comp (b.comp (upperMap S.total)) = Q'.map := by
    rw [← ContinuousMap.comp_assoc, hΦb]
    exact ContinuousMap.ext S.bordism.map_upper
  have cup : IsConnectedMap q (upperMap S.total) := fun r hr δ =>
    S.trace.isConnectedMap_upper r (by omega) δ
  have hcore : (S.sphere.push (lowerMap S.total) S.bordism.map hlow).IsTrivial := by
    refine ⟨⟨S.trace.coreDisc, S.trace.continuous_coreDisc⟩, fun z => ?_, ?_⟩
    · change S.trace.coreDisc (sphereToBall z) = S.total.lower (S.sphere.sphere z)
      have h1 : ‖(sphereToBall z).1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
      have h2 : ¬‖(sphereToBall z).1‖ ≤ 1 / 2 := by rw [h1]; norm_num
      have key : ∀ (w : HandleSphere q) (t : unitInterval) (hw) (hw0), w = z → t = 0 →
          S.trace.handle.old ⟨(S.tube.toFun (w, 0), t), hw⟩ = S.trace.handle.old ⟨(S.tube.toFun (z, 0), 0), hw0⟩ := by
        intro w t hw hw0 e₁ e₂
        subst e₁ e₂
        rfl
      rw [SurgeryTrace.coreDisc, dite_eq_right h2, hβs,
        S.trace.lower_eq (S.tube.toFun (z, 0)) (S.trace.mem_complement _ _ (by norm_num))]
      refine key _ _ _ _ (Subtype.ext ?_) (Subtype.ext ?_)
      · change ‖(sphereToBall z).1‖⁻¹ • (sphereToBall z).1 = z.1
        rw [h1, inv_one, one_smul]
        rfl
      · change 5 / 6 * (2 - 2 * ‖(sphereToBall z).1‖) = 0
        rw [h1]
        norm_num
    · have e : S.bordism.map.comp ⟨S.trace.coreDisc, S.trace.continuous_coreDisc⟩ = S.sphere.disc :=
        ContinuousMap.ext hβd
      rw [e]
      exact ContinuousMap.HomotopicRel.refl _
  have hb' : Φ'.comp (b.comp (lowerMap S.total)) = Q.map := by
    rw [← ContinuousMap.comp_assoc, hΦb, hlow]
  have haj : Φ'.comp (a.comp j) = Q.map := by
    rw [← ContinuousMap.comp_assoc, hΦa, hj]
  have key : ((α m).push (a.comp i) Φ' hai).IsTrivial := by
    have h1 : (γ.push (b.comp (lowerMap S.total)) Φ' hb').IsTrivial :=
      (hcore.of_homotopic (hγβ.push_post (lowerMap S.total) S.bordism.map hlow).symm).push_post b Φ' hΦb hb'
    have h2 : (γ.push (b.comp (lowerMap S.total)) Φ' hb').Homotopic (γ.push (a.comp j) Φ' haj) :=
      (γ.homotopic_push_of_homotopy H Φ' haj hb' fun t x =>
        (hΦH t x).trans (DFunLike.congr_fun hj x)).symm
    have h3 : (γ.push (a.comp j) Φ' haj).Homotopic ((α m).push (a.comp i) Φ' hai) :=
      hγ.push_post a Φ' hΦa
    exact h1.of_homotopic (h2.trans h3)
  refine ⟨⟨Q', hQQ', D, a.comp i, b.comp (upperMap S.total), Φ', hai, hup,
    ci.comp (ha q S.trace.isConnectedBelowMap_lower), isConnectedMap_comp cup (hb q cj),
    fun m' hm' => ?_⟩⟩
  rcases Finset.mem_insert.1 hm' with rfl | hm'
  · exact key
  · exact (killed m' hm').push_post a Φ' hΦa hai

theorem exists_interiorSteps_of_killing (P : NormalMap.{u} ξ (N + 1)) {q : ℕ}
    (hq : 2 * q ≤ N + 1) {n : ℕ} (α : Fin n → SphereDatum P.map q) :
    ∃ Q : NormalMap.{u} ξ (N + 1), Relation.ReflTransGen InteriorStep P Q ∧
      ∃ (Z : Type u) (_ : TopologicalSpace Z) (i : C(P.manifold, Z)) (j : C(Q.manifold, Z))
        (Φ : C(Z, X)) (h : Φ.comp i = P.map), Φ.comp j = Q.map ∧ IsConnectedBelowMap q i ∧
        IsConnectedMap q j ∧ ∀ m, ((α m).push i Φ h).IsTrivial := by
  classical
  have key (A : Finset (Fin n)) : Nonempty (InteriorKillingState P q α A) := by
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨⟨P, .refl, P.manifold, ContinuousMap.id _, ContinuousMap.id _, P.map, rfl, rfl,
        isConnectedBelowMap_id q, isConnectedMap_id q,
        fun m hm => absurd hm (Finset.notMem_empty m)⟩⟩
    | insert m A _ ih =>
      obtain ⟨st⟩ := ih
      exact st.nonempty_insert hstep hq m
  obtain ⟨⟨Q, hQ, Z, i, j, Φ, hi, hj, ci, cj, killed⟩⟩ := key Finset.univ
  exact ⟨Q, hQ, Z, inferInstance, i, j, Φ, hi, hj, ci, cj,
    fun m => killed m (Finset.mem_univ m)⟩

theorem exists_interiorSteps_of_generating (Q : NormalMap.{u} ξ (N + 1)) {q : ℕ}
    (hq : 2 * q ≤ N + 1) {n : ℕ} (α : Fin n → SphereDatum Q.map q)
    (hα : IsSphereGenerating Q.map α) :
    ∃ Q' : NormalMap.{u} ξ (N + 1), Relation.ReflTransGen InteriorStep Q Q' ∧
      IsConnectedMap q Q'.map := by
  obtain ⟨Q', hQ, Z, _, i, j, Φ, h, hj, ci, cj, killed⟩ :=
    exists_interiorSteps_of_killing hstep Q hq α
  exact ⟨Q', hQ, hj ▸ isConnectedMap_comp cj (hα Z i Φ h ci killed)⟩

theorem exists_interiorSteps_injective [T2Space X] [CompactSpace X]
    (hX : IsEuclideanNeighborhoodRetract X) (Q : NormalMap.{u} ξ (N + 1)) {q : ℕ} (h2 : 2 ≤ q)
    (hq : 2 * q ≤ N + 1) (hQ : IsConnectedBelowMap q Q.map) :
    ∃ Q' : NormalMap.{u} ξ (N + 1), Relation.ReflTransGen InteriorStep Q Q' ∧
      IsConnectedBelowMap q Q'.map ∧ ∀ x, Injective (FundamentalGroup.map Q'.map x) := by
  rcases h2.eq_or_lt with rfl | h3
  · have hM := isEuclideanNeighborhoodRetract_compactManifold_halfSpace Q.manifold
    obtain ⟨n, α, hα⟩ := exists_isKernelGenerating hM hX Q.map hQ
    obtain ⟨Q', hb, Z, _, i, j, Φ, h, hj, ci, cj, killed⟩ :=
      exists_interiorSteps_of_killing hstep Q hq α
    have hΦ : IsConnectedBelowMap 2 Φ := ci.of_comp (h.symm ▸ hQ)
    have cjb : IsConnectedBelowMap 2 j := fun r hr β => cj r (by omega) β
    refine ⟨Q', hb, hj ▸ cjb.comp hΦ, fun x => ?_⟩
    have h₁ := hα Z i Φ h ci killed (j x)
    have h₂ := injective_fundamentalGroup_of_isConnectedMap cj x
    have e : ∀ (f : C(Q'.manifold, X)), Φ.comp j = f → Injective (FundamentalGroup.map f x) := by
      rintro f rfl a b hab
      have key (g : FundamentalGroup Q'.manifold x) : FundamentalGroup.map (Φ.comp j) x g =
          FundamentalGroup.map Φ (j x) (FundamentalGroup.map j x g) := by
        obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
        have eg : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
          (congrArg FundamentalGroup.fromPath hp).symm
        rw [eg]
        rfl
      rw [key, key] at hab
      exact h₂ (h₁ hab)
    exact e _ hj
  · exact ⟨Q, .refl, hQ, fun x =>
      injective_fundamentalGroup_of_isConnectedMap (fun r hr α => hQ r (by omega) α) x⟩

theorem exists_interiorSteps_of_below [T2Space X] [CompactSpace X]
    (hX : IsEuclideanNeighborhoodRetract X) (Q : NormalMap.{u} ξ (N + 1)) {q : ℕ}
    (hq : 2 * q ≤ N + 1) (hQ : IsConnectedBelowMap q Q.map) :
    ∃ Q' : NormalMap.{u} ξ (N + 1), Relation.ReflTransGen InteriorStep Q Q' ∧
      IsConnectedMap q Q'.map := by
  have hM := isEuclideanNeighborhoodRetract_compactManifold_halfSpace Q.manifold
  match q, hq, hQ with
  | 0, hq, _ =>
    obtain ⟨n, α, hα⟩ := exists_isSphereGenerating_zero hX Q.map
    exact exists_interiorSteps_of_generating hstep Q hq α hα
  | 1, hq, hQ =>
    obtain ⟨n, α, hα⟩ := exists_isSphereGenerating_one hM hX Q.map hQ
    exact exists_interiorSteps_of_generating hstep Q hq α hα
  | q + 2, hq, hQ =>
    obtain ⟨R, hb, hR, hinj⟩ := exists_interiorSteps_injective hstep hX Q (by omega) hq hQ
    have hM' := isEuclideanNeighborhoodRetract_compactManifold_halfSpace R.manifold
    obtain ⟨n, α, hα⟩ := exists_isSphereGenerating_of_two_le hM' hX R.map (by omega) hR hinj
    obtain ⟨Q', hb', hc⟩ := exists_interiorSteps_of_generating hstep R hq α hα
    exact ⟨Q', hb.trans hb', hc⟩

theorem exists_interiorSteps_of_provider [T2Space X] [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] (P : NormalMap.{u} ξ (N + 1)) {d : ℕ}
    (hd : 2 * d ≤ N + 1) :
    ∃ P' : NormalMap.{u} ξ (N + 1), Relation.ReflTransGen InteriorStep P P' ∧
      IsConnectedMap d P'.map := by
  have hX := isEuclideanNeighborhoodRetract_of_finite_cwComplex X
  have : CompactSpace X := compactSpace_of_finite_cwComplex X
  have below : ∀ q ≤ d, ∃ Q : NormalMap.{u} ξ (N + 1), Relation.ReflTransGen InteriorStep P Q ∧
      IsConnectedBelowMap q Q.map := by
    intro q
    induction q with
    | zero => exact fun _ => ⟨P, .refl, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
    | succ q ih =>
      intro hq
      obtain ⟨Q, hb, hQ⟩ := ih (by omega)
      obtain ⟨Q', hb', hc⟩ := exists_interiorSteps_of_below hstep hX Q (by omega) hQ
      exact ⟨Q', hb.trans hb', fun r hr α => hc r (by omega) α⟩
  obtain ⟨Q, hb, hQ⟩ := below d le_rfl
  obtain ⟨Q', hb', hc⟩ := exists_interiorSteps_of_below hstep hX Q hd hQ
  exact ⟨Q', hb.trans hb', hc⟩

end Novikov.WallSurgery.Normal
