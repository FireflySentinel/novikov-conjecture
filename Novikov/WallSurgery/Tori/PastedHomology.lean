module

public import Novikov.WallSurgery.Tori.NormalPasting
public import Novikov.WallSurgery.Tori.FaceRetract
public import Novikov.WallSurgery.Odd.Relations
public import Novikov.WallSurgery.Tori.PastingChain
public import Novikov.WallSurgery.Tori.Signature.ClosureFoldData
public import Novikov.WallSurgery.Odd.HandleMayerVietoris

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (Cover UniversalCover)
open _root_.Novikov.WallSurgery.Odd (offMap handleCoverSumEquiv handleCoverInterEquiv
  coverEquiv_sumMap)
open _root_.Novikov.LefschetzDuality (Collar)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem bijective_homology_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (q : ℕ) :
    Bijective (Homology.map ℤ (⟨e, e.continuous⟩ : C(X, Y)) q) := by
  have h₁ : (Homology.map ℤ (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) q).comp
      (Homology.map ℤ (⟨e, e.continuous⟩ : C(X, Y)) q) = LinearMap.id := by
    rw [← Homology.map_comp, ← Homology.map_id]
    exact congrArg (fun f => Homology.map ℤ f q) (ContinuousMap.ext e.symm_apply_apply)
  have h₂ : (Homology.map ℤ (⟨e, e.continuous⟩ : C(X, Y)) q).comp
      (Homology.map ℤ (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) q) = LinearMap.id := by
    rw [← Homology.map_comp, ← Homology.map_id]
    exact congrArg (fun f => Homology.map ℤ f q) (ContinuousMap.ext e.apply_symm_apply)
  exact ⟨LeftInverse.injective (LinearMap.congr_fun h₁),
    RightInverse.surjective (LinearMap.congr_fun h₂)⟩

theorem bijective_mayerVietoris_of_subsingleton {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ)
    (h₁ : Subsingleton (Homology ℤ (↥(U ∩ V)) (n + 1)))
    (h₀ : Subsingleton (Homology ℤ (↥(U ∩ V)) n)) :
    Bijective fun p : Homology ℤ (↥U) (n + 1) × Homology ℤ (↥V) (n + 1) =>
      Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) (n + 1) p.1 +
        Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)) (n + 1) p.2 := by
  set A := Chains.supportedComplex ℤ U with hA
  set B := Chains.supportedComplex ℤ V with hB
  let s := Subcomplex.shortExact_sum A B
  have z : ∀ m, Subsingleton (Homology ℤ (↥(U ∩ V)) m) →
      ∀ x : (A ⊓ B).complex.Homology m, x = 0 := fun m _ x =>
    (handleCoverInterEquiv U V m).symm.injective (Subsingleton.elim _ _)
  have b : Bijective ((Subcomplex.sumMap A B).homologyMap (n + 1)) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨v, hv⟩ := (s.exact_middle (n + 1) x).1 hx
      rw [← hv, z (n + 1) h₁ v, map_zero]
    · intro x
      exact (s.exact_right n x).1 (z n h₀ _)
  have e : (fun p : Homology ℤ (↥U) (n + 1) × Homology ℤ (↥V) (n + 1) =>
      Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) (n + 1) p.1 +
        Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)) (n + 1) p.2) =
      Excision.coverEquiv ℤ hU hV hcov (n + 1) ∘ (Subcomplex.sumMap A B).homologyMap (n + 1) ∘
        (handleCoverSumEquiv U V (n + 1)).symm :=
    funext fun p => (coverEquiv_sumMap U V hU hV hcov (n + 1) p.1 p.2).symm
  rw [e]
  exact (Excision.coverEquiv ℤ hU hV hcov (n + 1)).bijective.comp
    (b.comp (handleCoverSumEquiv U V (n + 1)).symm.bijective)

section Covers

variable {π : Type} [Group π] {Y : Type*} [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
  (U : UniversalCover π Y)

theorem bijective_coverInclusion_of_deformation (ψ : C(Z, Y)) (A B : Set Z) (hBA : B ⊆ A)
    (D : C(unitInterval × A, A)) (D0 : ∀ a, D (0, a) = a)
    (DB : ∀ t (a : A), a.1 ∈ B → (D (t, a)).1 ∈ B) (D1 : ∀ a, (D (1, a)).1 ∈ B) (q : ℕ) :
    Bijective (Homology.map ℤ (⟨Set.inclusion (preimage_mono hBA), continuous_inclusion _⟩ :
      C(Cover.base U ψ ⁻¹' B, Cover.base U ψ ⁻¹' A)) q) := by
  set i : C(Cover.base U ψ ⁻¹' B, Cover.base U ψ ⁻¹' A) :=
    ⟨Set.inclusion (preimage_mono hBA), continuous_inclusion _⟩ with hi
  have hp : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  let pt : C(Cover.base U ψ ⁻¹' A, A) :=
    ⟨fun x => ⟨Cover.base U ψ x.1, x.2⟩,
      ((Cover.base U ψ).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let H : C(unitInterval × (Cover.base U ψ ⁻¹' A), Y) :=
    ⟨fun p => ψ (D (p.1, pt p.2)).1, ψ.continuous.comp (continuous_subtype_val.comp
      (D.continuous.comp (continuous_fst.prodMk (pt.continuous.comp continuous_snd))))⟩
  let f₀ : C(Cover.base U ψ ⁻¹' A, U.space) :=
    ⟨fun x => Cover.map U ψ x.1, (Cover.map U ψ).continuous.comp continuous_subtype_val⟩
  have H0 : ∀ x, H (0, x) = U.proj (f₀ x) := fun x => by
    change ψ (D (0, pt x)).1 = U.proj x.1.1.2
    rw [D0]
    exact x.1.2
  let G := hp.liftHomotopy H f₀ H0
  have lifts : ∀ p, ψ (D (p.1, pt p.2)).1 = U.proj (G p) := fun p =>
    (congrFun (hp.liftHomotopy_lifts H f₀ H0) p).symm
  let E : C(unitInterval × (Cover.base U ψ ⁻¹' A), Cover.base U ψ ⁻¹' A) :=
    ⟨fun p => ⟨⟨((D (p.1, pt p.2)).1, G p), lifts p⟩, (D (p.1, pt p.2)).2⟩,
      (((continuous_subtype_val.comp (D.continuous.comp (continuous_fst.prodMk
        (pt.continuous.comp continuous_snd)))).prodMk G.continuous).subtype_mk _).subtype_mk _⟩
  have E0 : ∀ x, E (0, x) = x := fun x => by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact congrArg Subtype.val (D0 (pt x))
    · exact hp.liftHomotopy_zero H f₀ H0 x
  let r : C(Cover.base U ψ ⁻¹' A, Cover.base U ψ ⁻¹' B) :=
    ⟨fun x => ⟨(E (1, x)).1, D1 (pt x)⟩,
      (continuous_subtype_val.comp (E.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have right : (ContinuousMap.id _).Homotopic (i.comp r) :=
    ⟨{ toFun := E, continuous_toFun := E.continuous, map_zero_left := E0,
       map_one_left := fun _ => rfl }⟩
  have left : (ContinuousMap.id _).Homotopic (r.comp i) :=
    ⟨{ toFun := fun p => ⟨(E (p.1, i p.2)).1, DB p.1 (pt (i p.2)) p.2.2⟩
       continuous_toFun := (continuous_subtype_val.comp (E.continuous.comp
         (continuous_fst.prodMk (i.continuous.comp continuous_snd)))).subtype_mk _
       map_zero_left := fun x => Subtype.ext ((congrArg Subtype.val (E0 (i x))).trans rfl)
       map_one_left := fun _ => rfl }⟩
  have h₁ : (Homology.map ℤ r q).comp (Homology.map ℤ i q) = LinearMap.id := by
    rw [← Homology.map_comp, ← Homology.map_eq_of_homotopic ℤ left, Homology.map_id]
  have h₂ : (Homology.map ℤ i q).comp (Homology.map ℤ r q) = LinearMap.id := by
    rw [← Homology.map_comp, ← Homology.map_eq_of_homotopic ℤ right, Homology.map_id]
  exact ⟨LeftInverse.injective (LinearMap.congr_fun h₁),
    RightInverse.surjective (LinearMap.congr_fun h₂)⟩

theorem subsingleton_homology_cover_of_inverse [ContractibleSpace U.space] (g : C(Z, Y))
    (j : C(Y, Z)) (hg : (g.comp j).Homotopic (ContinuousMap.id Y))
    (hj : (j.comp g).Homotopic (ContinuousMap.id Z)) (q : ℕ) :
    Subsingleton (Homology ℤ (Cover U g) (q + 1)) := by
  obtain ⟨H⟩ := hg
  obtain ⟨K⟩ := hj
  have hp : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have H1 : ∀ v, H (1, v) = v := H.apply_one
  have H0 : ∀ v, H (0, v) = g (j v) := H.apply_zero
  have K1 : ∀ v, K (1, v) = v := K.apply_one
  have K0 : ∀ v, K (0, v) = j (g v) := K.apply_zero
  let F₁ : C(unitInterval × Cover U g, Y) :=
    ⟨fun p => g (K (unitInterval.symm p.1, Cover.base U g p.2)),
      g.continuous.comp (K.continuous.comp ((unitInterval.continuous_symm.comp
        continuous_fst).prodMk ((Cover.base U g).continuous.comp continuous_snd)))⟩
  have F₁0 : ∀ v, F₁ (0, v) = U.proj (Cover.map U g v) := fun v => by
    change g (K (unitInterval.symm 0, Cover.base U g v)) = U.proj v.1.2
    rw [unitInterval.symm_zero, K1]
    exact v.2
  let G := hp.liftHomotopy F₁ (Cover.map U g) F₁0
  have Gl : ∀ p, g (K (unitInterval.symm p.1, Cover.base U g p.2)) = U.proj (G p) := fun p =>
    (congrFun (hp.liftHomotopy_lifts F₁ (Cover.map U g) F₁0) p).symm
  let Φ₁ : C(unitInterval × Cover U g, Cover U g) :=
    ⟨fun p => ⟨(K (unitInterval.symm p.1, Cover.base U g p.2), G p), Gl p⟩,
      ((K.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((Cover.base U g).continuous.comp continuous_snd))).prodMk G.continuous).subtype_mk _⟩
  let last : C(Cover U g, Cover U g) :=
    Φ₁.comp ⟨fun v => (1, v), continuous_const.prodMk continuous_id⟩
  have first : (ContinuousMap.id (Cover U g)).Homotopic last := by
    refine ⟨{ toFun := Φ₁, continuous_toFun := Φ₁.continuous, map_zero_left := fun v => ?_,
              map_one_left := fun _ => rfl }⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change K (unitInterval.symm 0, Cover.base U g v) = v.1.1
      rw [unitInterval.symm_zero, K1]
      rfl
    · exact hp.liftHomotopy_zero F₁ (Cover.map U g) F₁0 v
  have G1 : ∀ v, U.proj (G (1, v)) = g (j (g (Cover.base U g v))) := fun v => by
    rw [← Gl]
    change g (K (unitInterval.symm 1, Cover.base U g v)) = _
    rw [unitInterval.symm_one, K0]
  let F₂ : C(unitInterval × Cover U g, Y) :=
    ⟨fun p => H (p.1, g (Cover.base U g p.2)), H.continuous.comp (continuous_fst.prodMk
      (g.continuous.comp ((Cover.base U g).continuous.comp continuous_snd)))⟩
  let f₂ : C(Cover U g, U.space) :=
    ⟨fun v => G (1, v), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have F₂0 : ∀ v, F₂ (0, v) = U.proj (f₂ v) := fun v => by
    change H (0, g (Cover.base U g v)) = U.proj (G (1, v))
    rw [H0, G1]
  let E := hp.liftHomotopy F₂ f₂ F₂0
  have El : ∀ p, H (p.1, g (Cover.base U g p.2)) = U.proj (E p) := fun p =>
    (congrFun (hp.liftHomotopy_lifts F₂ f₂ F₂0) p).symm
  let E₁ : C(Cover U g, U.space) :=
    ⟨fun v => E (1, v), E.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have E₁p : ∀ v, U.proj (E₁ v) = g (Cover.base U g v) := fun v => by
    change U.proj (E (1, v)) = _
    rw [← El (1, v), H1]
  let F₃ : C(unitInterval × U.space, Y) :=
    ⟨fun p => H (unitInterval.symm p.1, U.proj p.2), H.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (U.proj.continuous.comp continuous_snd))⟩
  have F₃0 : ∀ v, F₃ (0, v) = U.proj (ContinuousMap.id U.space v) := fun v => by
    change H (unitInterval.symm 0, U.proj v) = U.proj v
    rw [unitInterval.symm_zero, H1]
  let T := hp.liftHomotopy F₃ (ContinuousMap.id U.space) F₃0
  have Tl : ∀ p, H (unitInterval.symm p.1, U.proj p.2) = U.proj (T p) := fun p =>
    (congrFun (hp.liftHomotopy_lifts F₃ (ContinuousMap.id U.space) F₃0) p).symm
  have T1 : ∀ v, g (j (U.proj v)) = U.proj (T (1, v)) := fun v => by
    rw [← Tl (1, v), unitInterval.symm_one, H0]
  let S : C(U.space, Cover U g) :=
    ⟨fun v => ⟨(j (U.proj v), T (1, v)), T1 v⟩,
      ((j.continuous.comp U.proj.continuous).prodMk
        (T.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have factor : last = S.comp E₁ := by
    refine ContinuousMap.ext fun v => Subtype.ext (Prod.ext ?_ ?_)
    · change K (unitInterval.symm 1, Cover.base U g v) = j (U.proj (E₁ v))
      rw [unitInterval.symm_one, K0, E₁p]
    · change G (1, v) = T (1, E₁ v)
      have c₁ : Continuous fun t : unitInterval => T (t, E₁ v) :=
        T.continuous.comp (continuous_id.prodMk continuous_const)
      have c₂ : Continuous fun t : unitInterval => E (unitInterval.symm t, v) :=
        E.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)
      have same : U.proj ∘ (fun t : unitInterval => T (t, E₁ v)) =
          U.proj ∘ fun t : unitInterval => E (unitInterval.symm t, v) := by
        funext t
        change U.proj (T (t, E₁ v)) = U.proj (E (unitInterval.symm t, v))
        rw [← Tl (t, E₁ v), ← El (unitInterval.symm t, v), E₁p]
      have start : T (0, E₁ v) = E (unitInterval.symm 0, v) := by
        rw [unitInterval.symm_zero]
        exact hp.liftHomotopy_zero F₃ (ContinuousMap.id U.space) F₃0 (E₁ v)
      have all := hp.eq_of_comp_eq c₁ c₂ same 0 start
      have at1 := congrFun all 1
      rw [unitInterval.symm_one] at at1
      exact (at1.trans (hp.liftHomotopy_zero F₂ f₂ F₂0 v)).symm
  have : Subsingleton (Homology ℤ U.space (q + 1)) := Chains.subsingleton_of_contractible ℤ q
  have zero : ∀ x : Homology ℤ (Cover U g) (q + 1), x = 0 := fun x => by
    have h : Homology.map ℤ (ContinuousMap.id (Cover U g)) (q + 1) x =
        Homology.map ℤ (S.comp E₁) (q + 1) x := by
      rw [← factor, Homology.map_eq_of_homotopic ℤ first]
    rw [Homology.map_id, Homology.map_comp] at h
    change x = Homology.map ℤ S (q + 1) (Homology.map ℤ E₁ (q + 1) x) at h
    rw [h, Subsingleton.elim (Homology.map ℤ E₁ (q + 1) x) 0, map_zero]
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

def coverRangeHomeomorph (ψ : C(Z, Y)) {X : Type*} [TopologicalSpace X] (j : C(X, Z))
    (hj : IsEmbedding j) (B : Set Z) (hB : range j = B) :
    Cover U (ψ.comp j) ≃ₜ (Cover.base U ψ ⁻¹' B) := by
  let e := hj.toHomeomorph
  have mem : ∀ z : Cover.base U ψ ⁻¹' B, Cover.base U ψ z.1 ∈ range j := fun z => by
    rw [hB]
    exact z.2
  have back : ∀ z : Cover.base U ψ ⁻¹' B,
      j (e.symm ⟨Cover.base U ψ z.1, mem z⟩) = Cover.base U ψ z.1 := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨Cover.base U ψ z.1, mem z⟩)
  let F : Cover U (ψ.comp j) → (Cover.base U ψ ⁻¹' B) := fun x =>
    ⟨⟨(j x.1.1, x.1.2), x.2⟩, hB ▸ mem_range_self x.1.1⟩
  let G : (Cover.base U ψ ⁻¹' B) → Cover U (ψ.comp j) := fun z =>
    ⟨(e.symm ⟨Cover.base U ψ z.1, mem z⟩, Cover.map U ψ z.1), by
      change ψ (j (e.symm ⟨Cover.base U ψ z.1, mem z⟩)) = U.proj (Cover.map U ψ z.1)
      rw [back]
      exact z.1.2⟩
  have Fc : Continuous F := Continuous.subtype_mk (Continuous.subtype_mk
    ((j.continuous.comp (Cover.base U (ψ.comp j)).continuous).prodMk
      (Cover.map U (ψ.comp j)).continuous) fun x => x.2) fun x => (F x).2
  have Gc : Continuous G := Continuous.subtype_mk
    ((e.symm.continuous.comp (((Cover.base U ψ).continuous.comp
      continuous_subtype_val).subtype_mk _)).prodMk
        ((Cover.map U ψ).continuous.comp continuous_subtype_val)) fun z => (G z).2
  exact
    { toFun := F
      invFun := G
      left_inv := fun x => Subtype.ext (Prod.ext (hj.injective (back (F x))) rfl)
      right_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext (back z) rfl))
      continuous_toFun := Fc
      continuous_invFun := Gc }

end Covers

section Neighbourhood

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

theorem exists_neighbourhood_push (A B N : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hN : IsOpen N) (hAB : A ∪ B = univ) (hSN : A ∩ B ⊆ N) (H : C(unitInterval × N, N))
    (H0 : ∀ x, H (0, x) = x) (HS : ∀ t (x : N), x.1 ∈ A ∩ B → H (t, x) = x)
    (H1 : ∀ x, (H (1, x)).1 ∈ A ∩ B) :
    IsOpen (A ∪ N) ∧ ∃ D : C(unitInterval × (A ∪ N : Set X), (A ∪ N : Set X)),
      (∀ x, D (0, x) = x) ∧ (∀ t x, x.1 ∈ A → (D (t, x)).1 ∈ A) ∧ ∀ x, (D (1, x)).1 ∈ A := by
  have compl : (A ∪ N)ᶜ = B ∩ Nᶜ := by
    ext x
    constructor
    · intro h
      refine ⟨?_, fun hx => h (Or.inr hx)⟩
      exact (hAB.symm ▸ mem_univ x : x ∈ A ∪ B).resolve_left fun hx => h (Or.inl hx)
    · rintro ⟨h₁, h₂⟩ (h | h)
      · exact h₂ (hSN ⟨h, h₁⟩)
      · exact h₂ h
  refine ⟨?_, ?_⟩
  · rw [← isClosed_compl_iff, compl]
    exact hB.inter hN.isClosed_compl
  set W : Set X := A ∪ N with hW
  set P : Set (unitInterval × W) := {q | q.2.1 ∈ A} with hP
  set Q : Set (unitInterval × W) := {q | q.2.1 ∈ B} with hQ
  have cv : Continuous fun q : unitInterval × W => q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have PQ : P ∪ Q = univ := eq_univ_of_forall fun q =>
    (hAB.symm ▸ mem_univ q.2.1 : q.2.1 ∈ A ∪ B)
  have inN : ∀ q : Q, q.1.2.1 ∈ N := fun q => by
    rcases q.1.2.2 with h | h
    · exact hSN ⟨h, q.2⟩
    · exact h
  let a : C(P, X) := ⟨fun q => q.1.2.1, cv.comp continuous_subtype_val⟩
  let b : C(Q, X) := ⟨fun q => (H (q.1.1, ⟨q.1.2.1, inN q⟩)).1,
    continuous_subtype_val.comp (H.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((cv.comp continuous_subtype_val).subtype_mk inN)))⟩
  have agree : ∀ q (h₁ : q ∈ P) (h₂ : q ∈ Q), a ⟨q, h₁⟩ = b ⟨q, h₂⟩ := fun q h₁ h₂ =>
    (congrArg Subtype.val (HS q.1 ⟨q.2.1, inN ⟨q, h₂⟩⟩ ⟨h₁, h₂⟩)).symm
  obtain ⟨F, Fa, Fb⟩ := exists_glue_closed P Q (hA.preimage cv) (hB.preimage cv) PQ a b agree
  have inW : ∀ q, F q ∈ W := by
    intro q
    rcases (PQ.symm ▸ mem_univ q : q ∈ P ∪ Q) with h | h
    · rw [Fa q h]
      exact q.2.2
    · rw [Fb q h]
      exact Or.inr (H (q.1, ⟨q.2.1, inN ⟨q, h⟩⟩)).2
  refine ⟨⟨fun q => ⟨F q, inW q⟩, F.continuous.subtype_mk inW⟩, fun x => ?_, fun t x hx => ?_,
    fun x => ?_⟩
  · refine Subtype.ext ?_
    change F (0, x) = x.1
    rcases (PQ.symm ▸ mem_univ ((0 : unitInterval), x) : (0, x) ∈ P ∪ Q) with h | h
    · rw [Fa _ h]
      rfl
    · rw [Fb _ h]
      exact congrArg Subtype.val (H0 ⟨x.1, inN ⟨(0, x), h⟩⟩)
  · change F (t, x) ∈ A
    rw [Fa (t, x) hx]
    exact hx
  · change F (1, x) ∈ A
    rcases (PQ.symm ▸ mem_univ ((1 : unitInterval), x) : (1, x) ∈ P ∪ Q) with h | h
    · rw [Fa _ h]
      exact h
    · rw [Fb _ h]
      exact (H1 ⟨x.1, inN ⟨(1, x), h⟩⟩).1

theorem bijective_homology_of_neighbourhood {π : Type} [Group π] {Y : Type*} [TopologicalSpace Y]
    (U : UniversalCover π Y) [ContractibleSpace U.space] (ψ : C(X, Y)) (A B N : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hN : IsOpen N) (hAB : A ∪ B = univ) (hSN : A ∩ B ⊆ N)
    (H : C(unitInterval × N, N)) (H0 : ∀ x, H (0, x) = x)
    (HS : ∀ t (x : N), x.1 ∈ A ∩ B → H (t, x) = x) (H1 : ∀ x, (H (1, x)).1 ∈ A ∩ B)
    (s₀ : C(S, X)) (s₀e : IsEmbedding s₀) (hs₀ : range s₀ = A ∩ B) (j : C(Y, S))
    (hg : ((ψ.comp s₀).comp j).Homotopic (ContinuousMap.id Y))
    (hj : (j.comp (ψ.comp s₀)).Homotopic (ContinuousMap.id S)) (q : ℕ) (hq : 2 ≤ q) :
    Bijective fun p : Homology ℤ (Cover.base U ψ ⁻¹' A) q ×
        Homology ℤ (Cover.base U ψ ⁻¹' B) q =>
      Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Cover.base U ψ ⁻¹' A, Cover U ψ)) q p.1 +
        Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Cover.base U ψ ⁻¹' B, Cover U ψ)) q p.2 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  obtain ⟨Uo, DA, DA0, DAA, DA1⟩ := exists_neighbourhood_push A B N hA hB hN hAB hSN H H0 HS H1
  have BA : B ∪ A = univ := (union_comm _ _).trans hAB
  obtain ⟨Vo, DB, DB0, DBB, DB1⟩ := exists_neighbourhood_push B A N hB hA hN BA
    (by rwa [inter_comm]) H H0 (fun t x hx => HS t x ⟨hx.2, hx.1⟩)
    (fun x => ⟨(H1 x).2, (H1 x).1⟩)
  set E := Cover.base U ψ with hE
  set EU : Set (Cover U ψ) := E ⁻¹' (A ∪ N) with hEU
  set EV : Set (Cover U ψ) := E ⁻¹' (B ∪ N) with hEV
  have EUo : IsOpen EU := Uo.preimage E.continuous
  have EVo : IsOpen EV := Vo.preimage E.continuous
  have cov : EU ∪ EV = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases (hAB.symm ▸ mem_univ (E x) : E x ∈ A ∪ B) with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  have inter : EU ∩ EV = E ⁻¹' N := by
    change E ⁻¹' (A ∪ N) ∩ E ⁻¹' (B ∪ N) = E ⁻¹' N
    rw [← preimage_inter, ← inter_union_distrib_right, union_eq_self_of_subset_left hSN]
  have SN : A ∩ B ⊆ N := hSN
  have vanish : ∀ i, Subsingleton (Homology ℤ (E ⁻¹' N) (i + 1)) := fun i => by
    have h₁ := subsingleton_homology_cover_of_inverse U (ψ.comp s₀) j hg hj i
    have h₂ : Subsingleton (Homology ℤ (E ⁻¹' (A ∩ B)) (i + 1)) :=
      (bijective_homology_homeomorph (coverRangeHomeomorph U ψ s₀ s₀e (A ∩ B) hs₀)
        (i + 1)).surjective.subsingleton
    exact (bijective_coverInclusion_of_deformation U ψ N (A ∩ B) SN H H0
      (fun t x hx => by rw [HS t x hx]; exact hx) H1 (i + 1)).surjective.subsingleton
  have vanishI : ∀ i, Subsingleton (Homology ℤ (↥(EU ∩ EV)) (i + 1)) := fun i => by
    have := vanish i
    exact (bijective_homology_homeomorph (Homeomorph.setCongr inter) (i + 1)).injective.subsingleton
  have mv := bijective_mayerVietoris_of_subsingleton EU EV EUo EVo cov m (vanishI m)
    (by
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      exact vanishI l)
  have iA := bijective_coverInclusion_of_deformation U ψ (A ∪ N) A subset_union_left DA DA0 DAA
    DA1 (m + 1)
  have iB := bijective_coverInclusion_of_deformation U ψ (B ∪ N) B subset_union_left DB DB0 DBB
    DB1 (m + 1)
  have total := mv.comp (Bijective.prodMap iA iB)
  refine (congrArg Bijective (funext fun p => ?_)).mp total
  change Homology.map ℤ _ (m + 1) (Homology.map ℤ _ (m + 1) p.1) +
    Homology.map ℤ _ (m + 1) (Homology.map ℤ _ (m + 1) p.2) = _
  rw [← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply, ← Homology.map_comp]
  rfl

end Neighbourhood

theorem homotopic_of_snd_eq {Z : Type*} [TopologicalSpace Z] {j : ℕ} (f g : C(Z, Target j n))
    (h : ∀ z, (f z).2 = (g z).2) : f.Homotopic g := by
  have cv : ∀ f : C(Z, Target j n),
      Continuous fun z => ((f z).1 : EuclideanSpace ℝ (Fin j)) := fun f =>
    continuous_subtype_val.comp (continuous_fst.comp f.continuous)
  have mem : ∀ (t : unitInterval) (z : Z), (1 - (t : ℝ)) • ((f z).1 : EuclideanSpace ℝ (Fin j)) +
      (t : ℝ) • ((g z).1 : EuclideanSpace ℝ (Fin j)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin j)) 1 := fun t z =>
    convex_closedBall (0 : EuclideanSpace ℝ (Fin j)) 1 (f z).1.2 (g z).1.2
      (by linarith [t.2.2]) t.2.1 (by ring)
  refine ⟨{ toFun := fun p => (⟨_, mem p.1 p.2⟩, (f p.2).2), continuous_toFun := ?_,
            map_zero_left := fun z => ?_, map_one_left := fun z => ?_ }⟩
  · refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (continuous_snd.comp (f.continuous.comp continuous_snd))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((cv f).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul ((cv g).comp continuous_snd))
  · refine Prod.ext (Subtype.ext ?_) rfl
    change (1 - ((0 : unitInterval) : ℝ)) • ((f z).1 : EuclideanSpace ℝ (Fin j)) +
      ((0 : unitInterval) : ℝ) • ((g z).1 : EuclideanSpace ℝ (Fin j)) = (f z).1
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  · refine Prod.ext (Subtype.ext ?_) (h z)
    change (1 - ((1 : unitInterval) : ℝ)) • ((f z).1 : EuclideanSpace ℝ (Fin j)) +
      ((1 : unitInterval) : ℝ) • ((g z).1 : EuclideanSpace ℝ (Fin j)) = (g z).1
    rw [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]

theorem exists_seam_inverse (y' : StructureRep k n) (g : C(y'.manifold, Target (k + 1) n))
    (hg : ∀ q, (g q).2 = (y'.map q).2) :
    ∃ j : C(Target (k + 1) n, y'.manifold), (g.comp j).Homotopic (ContinuousMap.id _) ∧
      (j.comp g).Homotopic (ContinuousMap.id _) := by
  obtain ⟨e, he⟩ := y'.isHomotopyEquiv
  have disc : ∀ i : ℕ,
      (0 : EuclideanSpace ℝ (Fin i)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin i)) 1 :=
    fun i => mem_closedBall_self zero_le_one
  set ι : C(Target k n, Target (k + 1) n) :=
    ⟨fun z => (⟨0, disc _⟩, z.2), continuous_const.prodMk continuous_snd⟩ with hι
  set κ : C(Target (k + 1) n, Target k n) :=
    ⟨fun z => (⟨0, disc _⟩, z.2), continuous_const.prodMk continuous_snd⟩ with hκ
  have ge : g.Homotopic (ι.comp e.toFun) := homotopic_of_snd_eq _ _ fun q => by
    change (g q).2 = (e.toFun q).2
    rw [he]
    exact hg q
  refine ⟨e.invFun.comp κ, ?_, ?_⟩
  · have h₁ := ge.comp (ContinuousMap.Homotopic.refl (e.invFun.comp κ))
    have h₂ := (ContinuousMap.Homotopic.refl ι).comp
      (e.right_inv.comp (ContinuousMap.Homotopic.refl κ))
    have h₃ : (ι.comp κ).Homotopic (ContinuousMap.id _) :=
      homotopic_of_snd_eq _ _ fun _ => rfl
    exact h₁.trans (h₂.trans h₃)
  · have h₁ := (ContinuousMap.Homotopic.refl (e.invFun.comp κ)).comp ge
    have h₂ : (κ.comp ι).Homotopic (ContinuousMap.id _) := homotopic_of_snd_eq _ _ fun _ => rfl
    have h₃ := (ContinuousMap.Homotopic.refl e.invFun).comp
      (h₂.comp (ContinuousMap.Homotopic.refl e.toFun))
    exact h₁.trans (h₃.trans e.left_inv)

section Side

open _root_.Novikov.WallSurgery.Normal (NormalMap ProjectionBundle)

variable {ξ η : ProjectionBundle (Target (k + 1) n)} {P : NormalMap.{0} ξ (k + 1 + n)}
  {R : NormalMap.{0} η (k + 1 + n)} (S : NormalPastedSide P R)

def NormalPastedSide.liftSpace :
    C((targetCover (k + 1) n).space, (targetCover (k + 1) n).space) :=
  ⟨fun u => ((S.fold ((targetCover (k + 1) n).proj u)).1,
      (u : Disc (k + 1) × (Fin n → ℝ)).2),
    (continuous_fst.comp (S.fold.continuous.comp
      (targetCover (k + 1) n).proj.continuous)).prodMk continuous_snd⟩

theorem NormalPastedSide.proj_liftSpace (u : (targetCover (k + 1) n).space) :
    (targetCover (k + 1) n).proj (S.liftSpace u) = S.fold ((targetCover (k + 1) n).proj u) := by
  refine Prod.ext rfl ?_
  change torusMk ((u : Disc (k + 1) × (Fin n → ℝ))).2 =
    (S.fold ((targetCover (k + 1) n).proj u)).2
  rw [S.torus_fold]
  rfl

theorem NormalPastedSide.liftSpace_smul (g : FreeAbelian n)
    (u : (targetCover (k + 1) n).space) : S.liftSpace (g • u) = g • S.liftSpace u := by
  refine Prod.ext ?_ rfl
  change (S.fold ((targetCover (k + 1) n).proj (g • u))).1 =
    (S.fold ((targetCover (k + 1) n).proj u)).1
  rw [(targetCover (k + 1) n).proj_smul]

theorem NormalPastedSide.map_incl_liftSpace (w : P.manifold)
    (u : (targetCover (k + 1) n).space) (h : P.map w = (targetCover (k + 1) n).proj u) :
    R.map (S.incl w) = (targetCover (k + 1) n).proj (S.liftSpace u) := by
  rw [S.map_incl, S.proj_liftSpace, h]

def NormalPastedSide.coverMap :
    C(Cover (targetCover (k + 1) n) P.map, Cover (targetCover (k + 1) n) R.map) where
  toFun x := ⟨(S.incl x.1.1, S.liftSpace x.1.2), S.map_incl_liftSpace _ _ x.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((S.incl.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (S.liftSpace.continuous.comp (continuous_snd.comp continuous_subtype_val))) _

theorem NormalPastedSide.coverMap_smul (g : FreeAbelian n)
    (x : Cover (targetCover (k + 1) n) P.map) : S.coverMap (g • x) = g • S.coverMap x :=
  Subtype.ext (Prod.ext rfl (S.liftSpace_smul g _))

def NormalPastedSide.coverMapOff (K : Set P.manifold) (L : Set R.manifold)
    (h : ∀ x ∉ K, S.incl x ∉ L) :
    C(Cover (targetCover (k + 1) n) (offMap P.map K),
      Cover (targetCover (k + 1) n) (offMap R.map L)) where
  toFun x := Subtype.mk
    ((Subtype.mk (S.incl x.1.1.1) (h x.1.1.1 x.1.1.2) : ↥Lᶜ), S.liftSpace x.1.2)
    (S.map_incl_liftSpace x.1.1.1 x.1.2 x.2)
  continuous_toFun := Continuous.subtype_mk
    ((Continuous.subtype_mk (S.incl.continuous.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))) fun x => h x.1.1.1 x.1.1.2).prodMk
      (S.liftSpace.continuous.comp (continuous_snd.comp continuous_subtype_val))) _

theorem NormalPastedSide.coverMapOff_smul (K : Set P.manifold) (L : Set R.manifold)
    (h : ∀ x ∉ K, S.incl x ∉ L) (g : FreeAbelian n)
    (x : Cover (targetCover (k + 1) n) (offMap P.map K)) :
    S.coverMapOff K L h (g • x) = g • S.coverMapOff K L h x :=
  Subtype.ext (Prod.ext rfl (S.liftSpace_smul g _))

theorem NormalPastedSide.exists_coverHomeomorph (hi : Injective S.incl) (K : Set P.manifold)
    (L : Set R.manifold) (h : ∀ x ∉ K, S.incl x ∉ L) (B : Set ↥Lᶜ)
    (hAB : ∀ w : ↥Kᶜ, ⟨S.incl w.1, h w.1 w.2⟩ ∈ B)
    (hsurj : ∀ z ∈ B, ∃ w : ↥Kᶜ, S.incl w.1 = z.1) :
    ∃ e : Cover (targetCover (k + 1) n) (offMap P.map K) ≃ₜ
        (Cover.base (targetCover (k + 1) n) (offMap R.map L) ⁻¹' B),
      ∀ x, (e x).1 = S.coverMapOff K L h x := by
  have emb : IsEmbedding S.incl := (S.incl.continuous.isClosedEmbedding hi).isEmbedding
  let j := emb.toHomeomorph
  have mem : ∀ z : Cover.base (targetCover (k + 1) n) (offMap R.map L) ⁻¹' B,
      z.1.1.1.1 ∈ range S.incl := fun z => by
    obtain ⟨w, hw⟩ := hsurj _ z.2
    exact ⟨w.1, hw⟩
  let w : (Cover.base (targetCover (k + 1) n) (offMap R.map L) ⁻¹' B) → P.manifold := fun z =>
    j.symm ⟨z.1.1.1.1, mem z⟩
  have wc : Continuous w := j.symm.continuous.comp
    ((continuous_subtype_val.comp ((Cover.base (targetCover (k + 1) n)
      (offMap R.map L)).continuous.comp continuous_subtype_val)).subtype_mk _)
  have wi : ∀ z, S.incl (w z) = z.1.1.1.1 := fun z =>
    congrArg Subtype.val (j.apply_symm_apply ⟨z.1.1.1.1, mem z⟩)
  have wK : ∀ z, w z ∉ K := fun z => by
    obtain ⟨v, hv⟩ := hsurj _ z.2
    have e : w z = v.1 := hi ((wi z).trans hv.symm)
    exact e ▸ v.2
  let u : (Cover.base (targetCover (k + 1) n) (offMap R.map L) ⁻¹' B) →
      (targetCover (k + 1) n).space := fun z =>
    ((P.map (w z)).1, (z.1.1.2 : Disc (k + 1) × (Fin n → ℝ)).2)
  have uc : Continuous u :=
    (continuous_fst.comp (P.map.continuous.comp wc)).prodMk
      (continuous_snd.comp ((Cover.map (targetCover (k + 1) n)
        (offMap R.map L)).continuous.comp continuous_subtype_val))
  have up : ∀ z, P.map (w z) = (targetCover (k + 1) n).proj (u z) := fun z => by
    refine Prod.ext rfl ?_
    have h1 : R.map z.1.1.1.1 = (targetCover (k + 1) n).proj z.1.1.2 := z.1.2
    rw [← wi z, S.map_incl] at h1
    have h2 := congrArg Prod.snd h1
    rw [S.torus_fold] at h2
    exact h2
  have down : ∀ z, S.liftSpace (u z) = z.1.1.2 := fun z => by
    refine Prod.ext ?_ rfl
    change (S.fold ((targetCover (k + 1) n).proj (u z))).1 =
      (z.1.1.2 : Disc (k + 1) × (Fin n → ℝ)).1
    rw [← up z, ← S.map_incl, wi z]
    exact congrArg Prod.fst z.1.2
  refine ⟨
    { toFun := fun x => ⟨S.coverMapOff K L h x, hAB x.1.1⟩
      invFun := fun z => ⟨(⟨w z, wK z⟩, u z), up z⟩
      left_inv := fun x => ?_
      right_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (wi z)) (down z)))
      continuous_toFun := (S.coverMapOff K L h).continuous.subtype_mk _
      continuous_invFun := ((wc.subtype_mk _).prodMk uc).subtype_mk _ },
    fun _ => rfl⟩
  have e : w ⟨S.coverMapOff K L h x, hAB x.1.1⟩ = x.1.1.1 := hi (wi _)
  refine Subtype.ext (Prod.ext (Subtype.ext e) ?_)
  refine Prod.ext ?_ rfl
  change (P.map (w ⟨S.coverMapOff K L h x, hAB x.1.1⟩)).1 =
    (x.1.2 : Disc (k + 1) × (Fin n → ℝ)).1
  rw [e]
  exact congrArg Prod.fst x.2

end Side

theorem exists_glued_retraction {X X' W S : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace W] [T2Space W] [CompactSpace X] [CompactSpace X'] (L : C(X, W))
    (M : C(X', W)) (hL : Injective L) (hM : Injective M) (face : S → X) (face' : S → X')
    (seam : ∀ w p, L w = M p → ∃ v, w = face v ∧ p = face' v)
    (glue : ∀ v, L (face v) = M (face' v)) (Z : Set W) (N₁ : Set X) (N₂ : Set X')
    (N₁o : IsOpen N₁) (N₂o : IsOpen N₂) (f₁ : range face ⊆ N₁) (f₂ : range face' ⊆ N₂)
    (Z₁ : ∀ w ∈ N₁, L w ∉ Z) (Z₂ : ∀ p ∈ N₂, M p ∉ Z) (H₁ : C(unitInterval × N₁, N₁))
    (H₁0 : ∀ x, H₁ (0, x) = x)
    (H₁f : ∀ (t : unitInterval) (x : N₁), (x : X) ∈ range face → H₁ (t, x) = x)
    (H₁1 : ∀ x, (H₁ (1, x) : X) ∈ range face) (H₂ : C(unitInterval × N₂, N₂))
    (H₂0 : ∀ x, H₂ (0, x) = x)
    (H₂f : ∀ (t : unitInterval) (x : N₂), (x : X') ∈ range face' → H₂ (t, x) = x)
    (H₂1 : ∀ x, (H₂ (1, x) : X') ∈ range face')
    (cover : range L ∪ range M = univ) :
    ∃ N : Set ↥Zᶜ, IsOpen N ∧
      (Subtype.val ⁻¹' range L) ∩ (Subtype.val ⁻¹' range M) ⊆ N ∧
      ∃ H : C(unitInterval × N, N), (∀ x, H (0, x) = x) ∧
        (∀ t (x : N), x.1 ∈ (Subtype.val ⁻¹' range L) ∩ (Subtype.val ⁻¹' range M) →
          H (t, x) = x) ∧
        ∀ x, (H (1, x)).1 ∈ (Subtype.val ⁻¹' range L) ∩ (Subtype.val ⁻¹' range M) := by
  have Le : IsEmbedding L := (L.continuous.isClosedEmbedding hL).isEmbedding
  have Me : IsEmbedding M := (M.continuous.isClosedEmbedding hM).isEmbedding
  let A : Set ↥Zᶜ := Subtype.val ⁻¹' range L
  let B : Set ↥Zᶜ := Subtype.val ⁻¹' range M
  let N : Set ↥Zᶜ := Subtype.val ⁻¹' (L '' N₁ᶜ ∪ M '' N₂ᶜ)ᶜ
  have Ac : IsClosed A := (isCompact_range L.continuous).isClosed.preimage continuous_subtype_val
  have Bc : IsClosed B := (isCompact_range M.continuous).isClosed.preimage continuous_subtype_val
  have No : IsOpen N := by
    refine IsOpen.preimage continuous_subtype_val (IsClosed.union ?_ ?_).isOpen_compl
    · exact (N₁o.isClosed_compl.isCompact.image L.continuous).isClosed
    · exact (N₂o.isClosed_compl.isCompact.image M.continuous).isClosed
  have AB : A ∪ B = univ := eq_univ_of_forall fun x =>
    (cover.symm ▸ mem_univ x.1 : x.1 ∈ range L ∪ range M)
  have SN : A ∩ B ⊆ N := by
    rintro x ⟨⟨w, hw⟩, ⟨p, hp⟩⟩ (⟨w', hw', e⟩ | ⟨p', hp', e⟩)
    · obtain ⟨v, hv, -⟩ := seam w' p (e.trans hp.symm)
      exact hw' (hv ▸ f₁ (mem_range_self v))
    · obtain ⟨v, -, hv⟩ := seam w p' (hw.trans e.symm)
      exact hp' (hv ▸ f₂ (mem_range_self v))
  have inN₁ : ∀ (x : N) (w : X), L w = x.1.1 → w ∈ N₁ := fun x w e => by
    by_contra h
    exact x.2 (Or.inl ⟨w, h, e⟩)
  have inN₂ : ∀ (x : N) (p : X'), M p = x.1.1 → p ∈ N₂ := fun x p e => by
    by_contra h
    exact x.2 (Or.inr ⟨p, h, e⟩)
  have left_mem : ∀ w ∈ N₁, L w ∉ L '' N₁ᶜ ∪ M '' N₂ᶜ := fun w hw => by
    rintro (⟨w', hw', e⟩ | ⟨p, hp, e⟩)
    · exact hw' (hL e ▸ hw)
    · obtain ⟨v, -, hv⟩ := seam w p e.symm
      exact hp (hv ▸ f₂ (mem_range_self v))
  have right_mem : ∀ p ∈ N₂, M p ∉ L '' N₁ᶜ ∪ M '' N₂ᶜ := fun p hp => by
    rintro (⟨w, hw, e⟩ | ⟨p', hp', e⟩)
    · obtain ⟨v, hv, -⟩ := seam w p e
      exact hw (hv ▸ f₁ (mem_range_self v))
    · exact hp' (hM e ▸ hp)
  let e₁ := Le.toHomeomorph
  let e₂ := Me.toHomeomorph
  let QA : Set (unitInterval × N) := {p | p.2.1 ∈ A}
  let QB : Set (unitInterval × N) := {p | p.2.1 ∈ B}
  have cv : Continuous fun p : unitInterval × N => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have cvv : Continuous fun p : unitInterval × N => p.2.1.1 := continuous_subtype_val.comp cv
  let w₁ : QA → N₁ := fun p =>
    ⟨e₁.symm ⟨p.1.2.1.1, p.2⟩, inN₁ p.1.2 _ (congrArg Subtype.val (e₁.apply_symm_apply _))⟩
  let w₂ : QB → N₂ := fun p =>
    ⟨e₂.symm ⟨p.1.2.1.1, p.2⟩, inN₂ p.1.2 _ (congrArg Subtype.val (e₂.apply_symm_apply _))⟩
  have w₁c : Continuous w₁ := (e₁.symm.continuous.comp
    ((cvv.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  have w₂c : Continuous w₂ := (e₂.symm.continuous.comp
    ((cvv.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  have w₁v : ∀ p, L (w₁ p).1 = p.1.2.1.1 := fun p =>
    congrArg Subtype.val (e₁.apply_symm_apply ⟨p.1.2.1.1, p.2⟩)
  have w₂v : ∀ p, M (w₂ p).1 = p.1.2.1.1 := fun p =>
    congrArg Subtype.val (e₂.apply_symm_apply ⟨p.1.2.1.1, p.2⟩)
  let a : C(QA, ↥Zᶜ) :=
    ⟨fun p => ⟨L (H₁ (p.1.1, w₁ p)).1, Z₁ _ (H₁ (p.1.1, w₁ p)).2⟩,
      (L.continuous.comp (continuous_subtype_val.comp (H₁.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk w₁c)))).subtype_mk _⟩
  let b : C(QB, ↥Zᶜ) :=
    ⟨fun p => ⟨M (H₂ (p.1.1, w₂ p)).1, Z₂ _ (H₂ (p.1.1, w₂ p)).2⟩,
      (M.continuous.comp (continuous_subtype_val.comp (H₂.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk w₂c)))).subtype_mk _⟩
  have fix₁ : ∀ p : QA, p.1.2.1 ∈ B → L (H₁ (p.1.1, w₁ p)).1 = p.1.2.1.1 := fun p h => by
    obtain ⟨z, hz⟩ := h
    obtain ⟨v, hv, -⟩ := seam (w₁ p).1 z ((w₁v p).trans hz.symm)
    rw [H₁f p.1.1 (w₁ p) (hv ▸ mem_range_self v)]
    exact w₁v p
  have fix₂ : ∀ p : QB, p.1.2.1 ∈ A → M (H₂ (p.1.1, w₂ p)).1 = p.1.2.1.1 := fun p h => by
    obtain ⟨z, hz⟩ := h
    obtain ⟨v, -, hv⟩ := seam z (w₂ p).1 (hz.trans (w₂v p).symm)
    rw [H₂f p.1.1 (w₂ p) (hv ▸ mem_range_self v)]
    exact w₂v p
  have QAB : QA ∪ QB = univ := eq_univ_of_forall fun p =>
    (AB.symm ▸ mem_univ p.2.1 : p.2.1 ∈ A ∪ B)
  obtain ⟨F, Fa, Fb⟩ := exists_glue_closed QA QB (Ac.preimage cv) (Bc.preimage cv) QAB a b
    fun p h h' => Subtype.ext ((fix₁ ⟨p, h⟩ h').trans (fix₂ ⟨p, h'⟩ h).symm)
  have Fav : ∀ p (h : p ∈ QA), (F p).1 = L (H₁ (p.1, w₁ ⟨p, h⟩)).1 := fun p h =>
    congrArg Subtype.val (Fa p h)
  have Fbv : ∀ p (h : p ∈ QB), (F p).1 = M (H₂ (p.1, w₂ ⟨p, h⟩)).1 := fun p h =>
    congrArg Subtype.val (Fb p h)
  have FN : ∀ p, F p ∈ N := fun p => by
    change (F p).1 ∉ L '' N₁ᶜ ∪ M '' N₂ᶜ
    rcases (QAB.symm ▸ mem_univ p : p ∈ QA ∪ QB) with h | h
    · rw [Fav p h]
      exact left_mem _ (H₁ (p.1, w₁ ⟨p, h⟩)).2
    · rw [Fbv p h]
      exact right_mem _ (H₂ (p.1, w₂ ⟨p, h⟩)).2
  refine ⟨N, No, SN, ⟨fun p => ⟨F p, FN p⟩, F.continuous.subtype_mk FN⟩, fun x => ?_,
    fun t x hx => ?_, fun x => ?_⟩
  · refine Subtype.ext (Subtype.ext ?_)
    change (F (0, x)).1 = x.1.1
    rcases (QAB.symm ▸ mem_univ ((0 : unitInterval), x) : (0, x) ∈ QA ∪ QB) with h | h
    · rw [Fav _ h, H₁0]
      exact w₁v ⟨(0, x), h⟩
    · rw [Fbv _ h, H₂0]
      exact w₂v ⟨(0, x), h⟩
  · refine Subtype.ext (Subtype.ext ?_)
    change (F (t, x)).1 = x.1.1
    rw [Fav (t, x) hx.1]
    exact fix₁ ⟨(t, x), hx.1⟩ hx.2
  · change (F (1, x)).1 ∈ range L ∧ (F (1, x)).1 ∈ range M
    rcases (QAB.symm ▸ mem_univ ((1 : unitInterval), x) : (1, x) ∈ QA ∪ QB) with h | h
    · rw [Fav _ h]
      obtain ⟨v, hv⟩ := H₁1 (w₁ ⟨(1, x), h⟩)
      exact ⟨mem_range_self _, face' v, by rw [← hv, glue]⟩
    · rw [Fbv _ h]
      obtain ⟨v, hv⟩ := H₂1 (w₂ ⟨(1, x), h⟩)
      exact ⟨⟨face v, by rw [← hv, glue]⟩, mem_range_self _⟩

section Seam

open _root_.Novikov.WallSurgery.Normal (NormalMap ProjectionBundle)

variable {ξ ξ' η : ProjectionBundle (Target (k + 1) n)} {P : NormalMap.{0} ξ (k + 1 + n)}
  {P' : NormalMap.{0} ξ' (k + 1 + n)} {R : NormalMap.{0} η (k + 1 + n)}
  (G : NormalPasting P P' R y') {K : Set P.manifold} {K' : Set P'.manifold}

theorem NormalPasting.left_notMem
    (hK' : Disjoint K' ((manifoldModel (k + 1 + n)).boundary P'.manifold))
    (x : P.manifold) (hx : x ∉ K) : G.left.incl x ∉ G.left.incl '' K ∪ G.right.incl '' K' := by
  rintro (⟨z, hz, e⟩ | ⟨z, hz, e⟩)
  · exact hx (G.injective_left e ▸ hz)
  · obtain ⟨q, -, rfl⟩ := (G.eq_iff _ _).1 e.symm
    exact Set.disjoint_left.1 hK' hz (G.face'_mem q)

theorem NormalPasting.right_notMem
    (hK : Disjoint K ((manifoldModel (k + 1 + n)).boundary P.manifold))
    (x : P'.manifold) (hx : x ∉ K') : G.right.incl x ∉ G.left.incl '' K ∪ G.right.incl '' K' := by
  rintro (⟨z, hz, e⟩ | ⟨z, hz, e⟩)
  · obtain ⟨q, rfl, -⟩ := (G.eq_iff _ _).1 e
    exact Set.disjoint_left.1 hK hz (G.face_mem q)
  · exact hx (G.injective_right e ▸ hz)

theorem NormalPasting.bijective_homology_off (hK : IsClosed K) (hK' : IsClosed K')
    (hKb : Disjoint K ((manifoldModel (k + 1 + n)).boundary P.manifold))
    (hK'b : Disjoint K' ((manifoldModel (k + 1 + n)).boundary P'.manifold)) (q : ℕ) (hq : 2 ≤ q) :
    Bijective fun p : Homology ℤ (Cover (targetCover (k + 1) n) (offMap P.map K)) q ×
        Homology ℤ (Cover (targetCover (k + 1) n) (offMap P'.map K')) q =>
      (inducedMap ℤ (G.left.coverMapOff K (G.left.incl '' K ∪ G.right.incl '' K')
        (G.left_notMem hK'b))).homologyMap q p.1 +
      (inducedMap ℤ (G.right.coverMapOff K' (G.left.incl '' K ∪ G.right.incl '' K')
        (G.right_notMem hKb))).homologyMap q p.2 := by
  have faceK : range G.face ⊆ Kᶜ := by
    rintro _ ⟨v, rfl⟩ h
    exact Set.disjoint_left.1 hKb h (G.face_mem v)
  have faceK' : range G.face' ⊆ K'ᶜ := by
    rintro _ ⟨v, rfl⟩ h
    exact Set.disjoint_left.1 hK'b h (G.face'_mem v)
  obtain ⟨N₁, N₁o, f₁, N₁K, H₁, H₁0, H₁f, H₁1⟩ := G.retract _ hK.isOpen_compl faceK
  obtain ⟨N₂, N₂o, f₂, N₂K, H₂, H₂0, H₂f, H₂1⟩ := G.retract' _ hK'.isOpen_compl faceK'
  have glue : ∀ v, G.left.incl (G.face v) = G.right.incl (G.face' v) := fun v =>
    (G.eq_iff _ _).2 ⟨v, rfl, rfl⟩
  have seam : ∀ (w : P.manifold) (p : P'.manifold), G.left.incl w = G.right.incl p →
      ∃ v, w = G.face v ∧ p = G.face' v := fun w p => (G.eq_iff w p).1
  let Z : Set R.manifold := G.left.incl '' K ∪ G.right.incl '' K'
  have Z₁ : ∀ w ∈ N₁, G.left.incl w ∉ Z := fun w hw => G.left_notMem hK'b w (N₁K hw)
  have Z₂ : ∀ p ∈ N₂, G.right.incl p ∉ Z := fun p hp => G.right_notMem hKb p (N₂K hp)
  let A : Set ↥Zᶜ := Subtype.val ⁻¹' range G.left.incl
  let B : Set ↥Zᶜ := Subtype.val ⁻¹' range G.right.incl
  have Ac : IsClosed A :=
    (isCompact_range G.left.incl.continuous).isClosed.preimage continuous_subtype_val
  have Bc : IsClosed B :=
    (isCompact_range G.right.incl.continuous).isClosed.preimage continuous_subtype_val
  have AB : A ∪ B = univ := eq_univ_of_forall fun x =>
    (G.range_union.symm ▸ mem_univ x.1 : x.1 ∈ range G.left.incl ∪ range G.right.incl)
  obtain ⟨N, No, SN, H, H0, HS, H1⟩ := exists_glued_retraction G.left.incl G.right.incl
    G.injective_left G.injective_right G.face G.face' seam glue Z N₁ N₂ N₁o N₂o f₁ f₂ Z₁ Z₂ H₁
    H₁0 H₁f H₁1 H₂ H₂0 H₂f H₂1 G.range_union
  have fc : Continuous G.face := by
    have e : G.face = fun v => G.collar (v, 0) := funext fun v => (G.isSeamCollar.zero v).symm
    rw [e]
    exact G.isSeamCollar.continuous.comp (continuous_id.prodMk continuous_const)
  have fi : Injective G.face := fun v v' e => by
    have h := G.isSeamCollar.injOn (x₁ := (v, 0)) (x₂ := (v', 0))
      (show ((0 : unitInterval) : ℝ) < 1 from zero_lt_one)
      (show ((0 : unitInterval) : ℝ) < 1 from zero_lt_one)
      ((G.isSeamCollar.zero v).trans (e.trans (G.isSeamCollar.zero v').symm))
    exact congrArg Prod.fst h
  let s₀ : C(y'.manifold, ↥Zᶜ) :=
    ⟨fun v => ⟨G.left.incl (G.face v), G.left_notMem hK'b _ (faceK (mem_range_self v))⟩,
      (G.left.incl.continuous.comp fc).subtype_mk _⟩
  have s₀i : Injective s₀ := fun v v' e => fi (G.injective_left (congrArg Subtype.val e))
  have s₀e : IsEmbedding s₀ := (s₀.continuous.isClosedEmbedding s₀i).isEmbedding
  have s₀r : range s₀ = A ∩ B := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨mem_range_self _, G.face' v, (glue v).symm⟩
    · rintro ⟨⟨w, hw⟩, ⟨p, hp⟩⟩
      obtain ⟨v, hv, -⟩ := seam w p (hw.trans hp.symm)
      exact ⟨v, Subtype.ext ((congrArg G.left.incl hv.symm).trans hw)⟩
  let ψ := offMap R.map Z
  have torus : ∀ v, ((ψ.comp s₀) v).2 = (y'.map v).2 := fun v => by
    change (R.map (G.left.incl (G.face v))).2 = _
    rw [G.left.map_incl, G.left.torus_fold]
    exact G.face_torus v
  obtain ⟨j, hg, hj⟩ := exists_seam_inverse y' (ψ.comp s₀) torus
  have : ContractibleSpace (Disc (k + 1)) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (targetCover (k + 1) n).space :=
    inferInstanceAs (ContractibleSpace (Disc (k + 1) × (Fin n → ℝ)))
  have mv := bijective_homology_of_neighbourhood (targetCover (k + 1) n) ψ A B N Ac Bc No AB SN H
    H0 HS H1 s₀ s₀e s₀r j hg hj q hq
  obtain ⟨E₁, E₁v⟩ := G.left.exists_coverHomeomorph G.injective_left K Z (G.left_notMem hK'b) A
    (fun w => mem_range_self _) fun z hz => by
      obtain ⟨w, hw⟩ := hz
      exact ⟨⟨w, fun h => z.2 (Or.inl ⟨w, h, hw⟩)⟩, hw⟩
  obtain ⟨E₂, E₂v⟩ := G.right.exists_coverHomeomorph G.injective_right K' Z (G.right_notMem hKb) B
    (fun w => mem_range_self _) fun z hz => by
      obtain ⟨w, hw⟩ := hz
      exact ⟨⟨w, fun h => z.2 (Or.inr ⟨w, h, hw⟩)⟩, hw⟩
  have total := mv.comp (Bijective.prodMap (bijective_homology_homeomorph E₁ q)
    (bijective_homology_homeomorph E₂ q))
  refine (congrArg Bijective (funext fun p => ?_)).mp total
  have c₁ : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Cover.base (targetCover (k + 1) n) ψ ⁻¹' A, Cover (targetCover (k + 1) n) ψ)).comp
      (⟨E₁, E₁.continuous⟩ : C(_, _)) = G.left.coverMapOff K Z (G.left_notMem hK'b) :=
    ContinuousMap.ext E₁v
  have c₂ : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Cover.base (targetCover (k + 1) n) ψ ⁻¹' B, Cover (targetCover (k + 1) n) ψ)).comp
      (⟨E₂, E₂.continuous⟩ : C(_, _)) = G.right.coverMapOff K' Z (G.right_notMem hKb) :=
    ContinuousMap.ext E₂v
  change Homology.map ℤ _ q (Homology.map ℤ _ q p.1) +
    Homology.map ℤ _ q (Homology.map ℤ _ q p.2) = _
  rw [← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply, ← Homology.map_comp,
    c₁, c₂]

def coverOffEmptyHomeomorph {M : Type*} [TopologicalSpace M]
    (φ : C(M, Target (k + 1) n)) (Z : Set M) (hZ : Z = ∅) :
    Cover (targetCover (k + 1) n) (offMap φ Z) ≃ₜ Cover (targetCover (k + 1) n) φ where
  toFun x := ⟨(x.1.1.1, x.1.2), x.2⟩
  invFun x := ⟨(⟨x.1.1, eq_empty_iff_forall_notMem.1 hZ x.1.1⟩, x.1.2), x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk
    ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
      fun x : Cover (targetCover (k + 1) n) φ => eq_empty_iff_forall_notMem.1 hZ x.1.1).prodMk
      (continuous_snd.comp continuous_subtype_val)) _

theorem NormalPasting.bijective_homology (q : ℕ) (hq : 2 ≤ q) :
    Bijective fun p : Homology ℤ (Cover (targetCover (k + 1) n) P.map) q ×
        Homology ℤ (Cover (targetCover (k + 1) n) P'.map) q =>
      (inducedMap ℤ G.left.coverMap).homologyMap q p.1 +
      (inducedMap ℤ G.right.coverMap).homologyMap q p.2 := by
  have off := G.bijective_homology_off (K := ∅) (K' := ∅) isClosed_empty isClosed_empty
    (empty_disjoint _) (empty_disjoint _) q hq
  have hZ : G.left.incl '' ∅ ∪ G.right.incl '' ∅ = (∅ : Set R.manifold) := by
    rw [image_empty, image_empty, empty_union]
  set eP := coverOffEmptyHomeomorph P.map ∅ rfl with heP
  set eP' := coverOffEmptyHomeomorph P'.map ∅ rfl with heP'
  set eR := coverOffEmptyHomeomorph R.map _ hZ with heR
  have bP := bijective_homology_homeomorph eP q
  have bP' := bijective_homology_homeomorph eP' q
  have bR := bijective_homology_homeomorph eR q
  refine (Bijective.of_comp_iff _ (Bijective.prodMap bP bP')).1 ?_
  refine (congrArg Bijective (funext fun p => ?_)).mp (bR.comp off)
  have c₁ : (⟨eR, eR.continuous⟩ : C(_, _)).comp (G.left.coverMapOff ∅ _
      (G.left_notMem (empty_disjoint _))) =
      G.left.coverMap.comp (⟨eP, eP.continuous⟩ : C(_, _)) := ContinuousMap.ext fun _ => rfl
  have c₂ : (⟨eR, eR.continuous⟩ : C(_, _)).comp (G.right.coverMapOff ∅ _
      (G.right_notMem (empty_disjoint _))) =
      G.right.coverMap.comp (⟨eP', eP'.continuous⟩ : C(_, _)) := ContinuousMap.ext fun _ => rfl
  change Homology.map ℤ _ q (Homology.map ℤ _ q p.1 + Homology.map ℤ _ q p.2) =
    Homology.map ℤ _ q (Homology.map ℤ _ q p.1) + Homology.map ℤ _ q (Homology.map ℤ _ q p.2)
  rw [map_add, ← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply,
    ← Homology.map_comp, c₁, c₂, Homology.map_comp, Homology.map_comp]
  rfl

end Seam

end Novikov.WallSurgery.Tori
