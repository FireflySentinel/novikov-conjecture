module

public import Novikov.WallSurgery.Odd.StablyBasedStabilizeExcision

@[expose] public section

noncomputable section

open Set Function Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd.Stabilize

universe u

theorem exists_glue {X A B Q Z : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Z] [T2Space X] [CompactSpace A] [CompactSpace B]
    (α : C(A, X)) (β : C(B, X)) (au : Q → A) (bl : Q → B) (hα : Injective α) (hβ : Injective β)
    (union : range α ∪ range β = univ)
    (inter : ∀ x y, α x = β y → ∃ q, x = au q ∧ y = bl q) (f₁ : C(A, Z)) (f₂ : C(B, Z))
    (h : ∀ q, f₁ (au q) = f₂ (bl q)) :
    ∃ m : C(X, Z), (∀ x, m (α x) = f₁ x) ∧ ∀ y, m (β y) = f₂ y := by
  let π : C(A ⊕ B, X) := ⟨Sum.elim α β, α.continuous.sumElim β.continuous⟩
  let f : C(A ⊕ B, Z) := ⟨Sum.elim f₁ f₂, f₁.continuous.sumElim f₂.continuous⟩
  have surj : Surjective π := fun x => by
    rcases (union.symm ▸ mem_univ x : x ∈ range α ∪ range β) with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact ⟨Sum.inl a, ha⟩
    · exact ⟨Sum.inr b, hb⟩
  have hq : IsQuotientMap π := π.continuous.isClosedMap.isQuotientMap π.continuous surj
  have fac : FactorsThrough f π := by
    rintro (a | b) (a' | b') e
    · exact congrArg f₁ (hα e)
    · obtain ⟨q, rfl, rfl⟩ := inter a b' e
      exact h q
    · obtain ⟨q, rfl, rfl⟩ := inter a' b e.symm
      exact (h q).symm
    · exact congrArg f₂ (hβ e)
  have key := DFunLike.congr_fun (IsQuotientMap.lift_comp (f := π) hq f fac)
  exact ⟨hq.lift f fac, fun x => key (Sum.inl x), fun y => key (Sum.inr y)⟩

theorem exists_fibreCover {E X Z Γ : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Z] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E] (p : C(E, X))
    (hpg : ∀ (g : Γ) e, p (g • e) = p e) (hp : IsQuotientCoveringMap p Γ) (f : C(Z, X))
    (hf : IsEmbedding f) :
    ∃ pf : C(fibre p hpg (range f), Z), (∀ e, f (pf e) = p e.1) ∧ IsQuotientCoveringMap pf Γ := by
  let h : Z ≃ₜ range f := hf.toHomeomorph
  let pr : C(fibre p hpg (range f), range f) :=
    ⟨fun e => ⟨p e.1, e.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let pf : C(fibre p hpg (range f), Z) :=
    (⟨h.symm, h.symm.continuous⟩ : C(range f, Z)).comp pr
  have spec : ∀ e, f (pf e) = p e.1 := fun e =>
    congrArg Subtype.val (h.apply_symm_apply (pr e))
  have po : IsOpenMap pr := fun W hW => by
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    have e : pr '' (Subtype.val ⁻¹' W') = Subtype.val ⁻¹' (p '' W') := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, hx, rfl⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨⟨x, show p x ∈ range f from h ▸ y.2⟩, hx, Subtype.ext h⟩
    rw [e]
    exact ((show IsOpenMap p from hp.isCoveringMap.isLocalHomeomorph.isOpenMap) W' hW').preimage
      continuous_subtype_val
  have ps : Surjective pr := fun y => by
    obtain ⟨e, he⟩ := hp.surjective y.1
    exact ⟨⟨e, show p e ∈ range f from he ▸ y.2⟩, Subtype.ext he⟩
  have hq : IsQuotientMap pf :=
    (h.symm.isOpenMap.comp po).isQuotientMap pf.continuous (h.symm.surjective.comp ps)
  refine ⟨pf, spec, { toIsQuotientMap := hq
                      continuous_const_smul := fun g => continuous_const_smul g
                      apply_eq_iff_mem_orbit := fun {a b} => ?_
                      disjoint := fun a => ?_ }⟩
  · have e1 : pf a = pf b ↔ p a.1 = p b.1 := by
      rw [← hf.injective.eq_iff, spec, spec]
    rw [e1, hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, congrArg Subtype.val hg⟩
  · obtain ⟨U, hU, hd⟩ := hp.disjoint a.1
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
      fun g hg => ?_⟩
    obtain ⟨x, ⟨y, hy, hyx⟩, hx⟩ := hg
    exact hd g ⟨x.1, ⟨y.1, hy, congrArg Subtype.val hyx⟩, hx⟩

theorem stablyBasedOn_congr {E Γ : Type*} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
    [ContinuousConstSMul Γ E] {L L' : Set E} (e : L = L')
    (hL : ∀ g : Γ, MapsTo (smulC (E := E) Γ g) L L)
    (hL' : ∀ g : Γ, MapsTo (smulC (E := E) Γ g) L' L') {n s : ℕ}
    (h : StablyBasedOn Γ L hL n s) : StablyBasedOn Γ L' hL' n s := by
  subst e
  exact h

theorem stablyBasedOn_transport {E E' Γ Γ' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [Group Γ] [Group Γ'] [MulAction Γ E] [MulAction Γ' E'] [ContinuousConstSMul Γ E]
    [ContinuousConstSMul Γ' E'] (F : E ≃ₜ E') (φ : Γ ≃* Γ')
    (hF : ∀ (g : Γ) e, F (g • e) = φ g • F e) {L : Set E} {L' : Set E'} (hLL : F ⁻¹' L' = L)
    (hL : ∀ g : Γ, MapsTo (smulC (E := E) Γ g) L L)
    (hL' : ∀ g : Γ', MapsTo (smulC (E := E') Γ' g) L' L') {n s : ℕ}
    (h : StablyBasedOn Γ L hL n s) : StablyBasedOn Γ' L' hL' n s := by
  obtain ⟨r, e, v, hv⟩ := h
  let f : C(E, E') := ⟨F, F.continuous⟩
  let f' : C(E', E) := ⟨F.symm, F.symm.continuous⟩
  have m : MapsTo f L L' := fun x hx => by
    rw [← hLL] at hx
    exact hx
  have m' : MapsTo f' L' L := fun x hx => by
    rw [← hLL]
    change F (F.symm x) ∈ L'
    rwa [F.apply_symm_apply]
  let Φ : Relative.Homology ℤ L n →ₗ[ℤ] Relative.Homology ℤ L' n := relMap L L' f m n
  have Φb : Bijective Φ := by
    refine ⟨LeftInverse.injective (g := relMap L' L f' m' n) fun x => ?_,
      RightInverse.surjective (g := relMap L' L f' m' n) fun x => ?_⟩
    · rw [relMap_comp]
      exact relMap_id _ (fun y => F.symm_apply_apply y) _ _ _
    · change relMap L L' f m n (relMap L' L f' m' n x) = x
      rw [relMap_comp]
      exact relMap_id _ (fun y => F.apply_symm_apply y) _ _ _
  have eq : ∀ g x, Φ (deckRep Γ L hL n g x) = deckRep Γ' L' hL' n (φ g) (Φ x) := fun g x => by
    change relMap L L' f m n (relMap L L (smulC Γ g) (hL g) n x) =
      relMap L' L' (smulC Γ' (φ g)) (hL' (φ g)) n (relMap L L' f m n x)
    rw [relMap_comp, relMap_comp]
    exact relMap_congr (ContinuousMap.ext fun y => hF g y) _ _ _ _
  let M : MonoidAlgebra ℤ Γ ≃+* MonoidAlgebra ℤ Γ' := MonoidAlgebra.mapDomainRingEquiv ℤ φ
  have Meq : ∀ a x, Φ ((deckRep Γ L hL n).asAlgebraHom a x) =
      (deckRep Γ' L' hL' n).asAlgebraHom (M a) (Φ x) := fun a x =>
    map_asAlgebraHom _ _ φ.toMonoidHom Φ eq a x
  refine ⟨r, fun i => Φ (e i), fun i j => M (v i j), ?_⟩
  let Ψ : Relative.Homology ℤ L n × (Fin s → MonoidAlgebra ℤ Γ) →
      Relative.Homology ℤ L' n × (Fin s → MonoidAlgebra ℤ Γ') := fun w =>
    (Φ w.1, fun j => M (w.2 j))
  have Ψb : Bijective Ψ :=
    Bijective.prodMap (f := Φ) (g := fun (w : Fin s → MonoidAlgebra ℤ Γ) j => M (w j)) Φb
      (Equiv.arrowCongr (Equiv.refl (Fin s)) M.toEquiv).bijective
  let N : (Fin r → MonoidAlgebra ℤ Γ) ≃ (Fin r → MonoidAlgebra ℤ Γ') :=
    Equiv.arrowCongr (Equiv.refl (Fin r)) M.toEquiv
  have key : (fun a : Fin r → MonoidAlgebra ℤ Γ' =>
      (∑ i, (deckRep Γ' L' hL' n).asAlgebraHom (a i) (Φ (e i)), ∑ i, a i • fun j => M (v i j))) =
      Ψ ∘ (fun a => (∑ i, (deckRep Γ L hL n).asAlgebraHom (a i) (e i), ∑ i, a i • v i)) ∘
        N.symm := by
    funext a
    have ha : ∀ i, M (N.symm a i) = a i := fun i => M.apply_symm_apply (a i)
    refine Prod.ext ?_ (funext fun j => ?_)
    · change (∑ i, (deckRep Γ' L' hL' n).asAlgebraHom (a i) (Φ (e i))) =
        Φ (∑ i, (deckRep Γ L hL n).asAlgebraHom (N.symm a i) (e i))
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Meq, ha]
    · change (∑ i, a i • fun j => M (v i j)) j = M ((∑ i, N.symm a i • v i) j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, ha]
  rw [key]
  exact Ψb.comp (hv.comp N.symm.bijective)

theorem stablyBasedOn_step {X A B Q E Γ : Type u} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Q] [TopologicalSpace E] [T2Space X] [CompactSpace A]
    [CompactSpace B] [Nonempty A] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (p : C(E, X))
    (hp : IsQuotientCoveringMap p Γ) (α : C(A, X)) (β : C(B, X)) (au : C(Q, A)) (bl : C(Q, B))
    {O P : Set X} (hO : IsOpen O) (hP : IsOpen P) (hOP : O ∪ P = univ) (hαO : range α ⊆ O)
    (hβP : range β ⊆ P) (hα : Injective α) (hβ : Injective β)
    (union : range α ∪ range β = univ) (meet : ∀ q, α (au q) = β (bl q))
    (inter : ∀ x y, α x = β y → ∃ q, x = au q ∧ y = bl q) (dO : Deforms O (range α) univ)
    (dP : Deforms P (range β) O) (dC : Deforms (range β ∩ O) (range fun q => α (au q)) univ)
    (m : C(B, A)) (hm : ∀ q, m (bl q) = au q) (LA : Set A) (k : ℕ) (s : ℕ)
    (hvan : ∀ (E' : Type u) [TopologicalSpace E'] [MulAction Γ E'] [ContinuousConstSMul Γ E']
      (p' : C(E', B)), IsQuotientCoveringMap p' Γ →
      Subsingleton (Relative.Homology ℤ (p' ⁻¹' range bl) 1))
    (hbas : ∀ (E' : Type u) [TopologicalSpace E'] [MulAction Γ E'] [ContinuousConstSMul Γ E']
      (p' : C(E', B)), IsQuotientCoveringMap p' Γ →
      ∀ hm' : ∀ g : Γ, MapsTo (smulC (E := E') Γ g) (p' ⁻¹' range bl) (p' ⁻¹' range bl),
      ∃ y : Relative.Homology ℤ (p' ⁻¹' range bl) (k + 1),
        Bijective (Finsupp.linearCombination ℤ fun g : Γ =>
          relMap _ _ (smulC Γ g) (hm' g) (k + 1) y))
    (hinput : ∀ (Ea : Type u) [TopologicalSpace Ea] [MulAction Γ Ea] [ContinuousConstSMul Γ Ea]
      [SimplyConnectedSpace Ea] [LocallyPathConnectedSpace Ea] (pa : C(Ea, A)),
      IsQuotientCoveringMap pa Γ →
      ∀ hA : ∀ g : Γ, MapsTo (smulC (E := Ea) Γ g) (pa ⁻¹' LA) (pa ⁻¹' LA),
      StablyBasedOn Γ (pa ⁻¹' LA) hA (k + 1) (s + 1))
    (hL : ∀ g : Γ, MapsTo (smulC (E := E) Γ g) (p ⁻¹' (α '' LA)) (p ⁻¹' (α '' LA))) :
    StablyBasedOn Γ (p ⁻¹' (α '' LA)) hL (k + 1) s := by
  have hpg : ∀ (g : Γ) e, p (g • e) = p e := fun g e => hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have αe : IsEmbedding α := (α.continuous.isClosedEmbedding hα).isEmbedding
  have βe : IsEmbedding β := (β.continuous.isClosedEmbedding hβ).isEmbedding
  set C : Set X := range fun q => α (au q) with hC
  have hCa : C ⊆ range α := by
    rintro _ ⟨q, rfl⟩
    exact mem_range_self _
  have hCb : C ⊆ range β := by
    rintro _ ⟨q, rfl⟩
    exact ⟨bl q, (meet q).symm⟩
  obtain ⟨pb, pbs, qb⟩ := exists_fibreCover p hpg hp β βe
  obtain ⟨pa, pas, qa⟩ := exists_fibreCover p hpg hp α αe
  have eb : (Subtype.val ⁻¹' (p ⁻¹' C) : Set (fibre p hpg (range β))) = pb ⁻¹' range bl := by
    ext e
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, hβ (((meet q).symm.trans hq).trans (pbs e).symm)⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, (meet q).trans ((congrArg β hq).trans (pbs e))⟩
  have exc := fun n => exists_excisionEquiv p hpg hp.isCoveringMap hO hP hOP hαO hβP hCa hCb dO
    dP dC n
  have van : Subsingleton (Relative.Homology ℤ (p ⁻¹' range α) 1) := by
    obtain ⟨Φ, -⟩ := exc 1
    have h1 : Subsingleton (Relative.Homology ℤ
        (Subtype.val ⁻¹' (p ⁻¹' C) : Set (fibre p hpg (range β))) 1) := by
      rw [eb]
      exact hvan _ pb qb
    exact Φ.symm.injective.subsingleton
  have ne : (p ⁻¹' range α).Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨e, he⟩ := hp.surjective (α a)
    exact ⟨e, a, he.symm⟩
  have : PathConnectedSpace (p ⁻¹' range α : Set E) := pathConnected_of_relative_one ne van
  obtain ⟨g, gα, -⟩ := exists_glue α β au bl hα hβ union inter (ContinuousMap.id A) m
    (fun q => (hm q).symm)
  obtain ⟨r, hr⟩ := exists_liftRetraction (p := p) (K := range α) hp.isCoveringMap (α.comp g)
    (fun x => mem_range_self _) (by
      rintro _ ⟨a, rfl⟩
      change α (g (α a)) = α a
      rw [gα]
      rfl)
  have sc : SimplyConnectedSpace (p ⁻¹' range α : Set E) := by
    refine simply_connected_iff_paths_homotopic'.2 ⟨inferInstance, fun {a b} γ δ => ?_⟩
    have h := (SimplyConnectedSpace.paths_homotopic (γ.map continuous_subtype_val)
      (δ.map continuous_subtype_val)).map r
    have c := h.pathCast (hr a).symm (hr b).symm
    have e : ∀ ε : Path a b,
        ((ε.map continuous_subtype_val).map r.continuous).cast (hr a).symm (hr b).symm = ε :=
      fun ε => Path.ext (funext fun t => hr (ε t))
    rwa [e, e] at c
  have lpc : LocallyPathConnectedSpace (p ⁻¹' range α : Set E) :=
    (IsQuotientMap.of_inverse continuous_subtype_val r.continuous hr).locallyPathConnectedSpace
  have : SimplyConnectedSpace (fibre p hpg (range α)) := sc
  have : LocallyPathConnectedSpace (fibre p hpg (range α)) := lpc
  have hLV : p ⁻¹' (α '' LA) ⊆ p ⁻¹' range α := preimage_mono (image_subset_range _ _)
  have ea : pa ⁻¹' LA = (Subtype.val ⁻¹' (p ⁻¹' (α '' LA)) : Set (fibre p hpg (range α))) := by
    ext e
    constructor
    · intro he
      exact ⟨pa e, he, pas e⟩
    · rintro ⟨a, ha, h⟩
      change pa e ∈ LA
      rwa [← hα (h.trans (pas e).symm)]
  have mA : ∀ g : Γ, MapsTo (smulC (E := fibre p hpg (range α)) Γ g) (pa ⁻¹' LA) (pa ⁻¹' LA) := by
    intro g
    rw [ea]
    exact mapsTo_smulC_fibre p hpg (range α) (α '' LA) g
  have mA' := mapsTo_smulC_fibre p hpg (range α) (α '' LA)
  obtain ⟨n, e, v, hv⟩ := stablyBasedOn_congr ea mA mA'
    (hinput (fibre p hpg (range α)) pa qa mA)
  obtain ⟨i, hi, iinj, jsurj, ji, jex⟩ := split_of_retraction hLV r hr (k + 1)
  set j := relMap (p ⁻¹' (α '' LA)) (p ⁻¹' range α) (ContinuousMap.id E) hLV (k + 1) with hj
  let iF : Relative.Homology ℤ
      (Subtype.val ⁻¹' (p ⁻¹' (α '' LA)) : Set (fibre p hpg (range α))) (k + 1) →ₗ[ℤ]
      Relative.Homology ℤ (p ⁻¹' (α '' LA)) (k + 1) := i
  have mV := mapsTo_smulC_preimage p hpg (range α)
  let ρA := deckRep (E := fibre p hpg (range α)) Γ _ mA' (k + 1)
  let ρE := deckRep (E := E) Γ _ hL (k + 1)
  let ρQ := deckRep (E := E) Γ _ mV (k + 1)
  have ieq : ∀ g x, iF (ρA g x) = ρE g (iF x) := fun g x => by
    change i (ρA g x) = ρE g (i x)
    rw [hi]
    let incV : C((p ⁻¹' range α : Set E), E) := ⟨Subtype.val, continuous_subtype_val⟩
    let gV : C((p ⁻¹' range α : Set E), (p ⁻¹' range α : Set E)) :=
      smulC (E := fibre p hpg (range α)) Γ g
    have mgV : MapsTo gV (Subtype.val ⁻¹' (p ⁻¹' (α '' LA))) (Subtype.val ⁻¹' (p ⁻¹' (α '' LA))) :=
      mA' g
    change relMap _ _ incV (mapsTo_preimage _ _) (k + 1) (relMap _ _ gV mgV (k + 1) x) =
      relMap _ _ (smulC Γ g) (hL g) (k + 1) (relMap _ _ incV (mapsTo_preimage _ _) (k + 1) x)
    exact (relMap_comp gV incV _ _ _ x).trans
      ((relMap_congr (ContinuousMap.ext fun _ => rfl) _ _ _ x).trans
        (relMap_comp incV (smulC (E := E) Γ g) _ _ _ x).symm)
  have jeq : ∀ g x, j (ρE g x) = ρQ g (j x) := fun g x => by
    change relMap _ _ (ContinuousMap.id E) hLV (k + 1)
        (relMap _ _ (smulC (E := E) Γ g) (hL g) (k + 1) x) =
      relMap _ _ (smulC (E := E) Γ g) (mV g) (k + 1)
        (relMap _ _ (ContinuousMap.id E) hLV (k + 1) x)
    exact (relMap_comp (smulC (E := E) Γ g) (ContinuousMap.id E) _ _ _ x).trans
      ((relMap_congr (ContinuousMap.ext fun _ => rfl) _ _ _ x).trans
        (relMap_comp (ContinuousMap.id E) (smulC (E := E) Γ g) _ _ _ x).symm)
  obtain ⟨Φ, Φeq⟩ := exc (k + 1)
  have bas : ∃ y : Relative.Homology ℤ
      (Subtype.val ⁻¹' (p ⁻¹' C) : Set (fibre p hpg (range β))) (k + 1),
      Bijective (Finsupp.linearCombination ℤ fun g : Γ =>
        relMap _ _ (smulC Γ g) (mapsTo_smulC_fibre p hpg (range β) C g) (k + 1) y) := by
    have key : ∀ (S : Set (fibre p hpg (range β))), S = pb ⁻¹' range bl →
        ∀ hS : ∀ g : Γ, MapsTo (smulC (E := fibre p hpg (range β)) Γ g) S S,
        ∃ y : Relative.Homology ℤ S (k + 1), Bijective (Finsupp.linearCombination ℤ fun g : Γ =>
          relMap _ _ (smulC Γ g) (hS g) (k + 1) y) := by
      intro S hS
      subst hS
      exact hbas _ pb qb
    exact key _ eb _
  obtain ⟨y, hy⟩ := bas
  have z : ∀ l : MonoidAlgebra ℤ Γ, ρQ.asAlgebraHom l (Φ y) =
      Φ (Finsupp.linearCombination ℤ (fun g : Γ =>
        relMap _ _ (smulC Γ g) (mapsTo_smulC_fibre p hpg (range β) C g) (k + 1) y) l.coeff) := by
    intro l
    induction l using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, LinearMap.add_apply, ha, hb, MonoidAlgebra.coeff_add, map_add, map_add]
    | single g n =>
      rw [Representation.asAlgebraHom_single, MonoidAlgebra.coeff_single,
        Finsupp.linearCombination_single, map_smul, Φeq]
      rfl
  let : Module (MonoidAlgebra ℤ Γ) (Relative.Homology ℤ
      (Subtype.val ⁻¹' (p ⁻¹' (α '' LA)) : Set (fibre p hpg (range α))) (k + 1)) :=
    Module.compHom _ ρA.asAlgebraHom.toRingHom
  let : Module (MonoidAlgebra ℤ Γ) (Relative.Homology ℤ (p ⁻¹' (α '' LA)) (k + 1)) :=
    Module.compHom _ ρE.asAlgebraHom.toRingHom
  let : Module (MonoidAlgebra ℤ Γ) (Relative.Homology ℤ (p ⁻¹' range α) (k + 1)) :=
    Module.compHom _ ρQ.asAlgebraHom.toRingHom
  have idm : ∀ a : MonoidAlgebra ℤ Γ, MonoidAlgebra.mapDomainRingHom ℤ (MonoidHom.id Γ) a = a :=
    fun a => by
      rw [MonoidAlgebra.mapDomainRingHom_id]
      rfl
  have iL : ∀ (a : MonoidAlgebra ℤ Γ) x, iF (ρA.asAlgebraHom a x) = ρE.asAlgebraHom a (iF x) :=
    fun a x => (map_asAlgebraHom ρA ρE (MonoidHom.id Γ) iF ieq a x).trans
      (congrArg (fun b => ρE.asAlgebraHom b (iF x)) (idm a))
  have jL : ∀ (a : MonoidAlgebra ℤ Γ) x, j (ρE.asAlgebraHom a x) = ρQ.asAlgebraHom a (j x) :=
    fun a x => (map_asAlgebraHom ρE ρQ (MonoidHom.id Γ) j jeq a x).trans
      (congrArg (fun b => ρQ.asAlgebraHom b (j x)) (idm a))
  have yb : Bijective fun l : MonoidAlgebra ℤ Γ => l • Φ y := by
    have e : (fun l : MonoidAlgebra ℤ Γ => l • Φ y) =
        Φ ∘ (Finsupp.linearCombination ℤ fun g : Γ =>
          relMap _ _ (smulC Γ g) (mapsTo_smulC_fibre p hpg (range β) C g) (k + 1) y) ∘
          MonoidAlgebra.coeffEquiv := funext fun l => z l
    rw [e]
    exact Φ.bijective.comp (hy.comp MonoidAlgebra.coeffEquiv.bijective)
  obtain ⟨e', v', h'⟩ := exists_stabilized (R := MonoidAlgebra ℤ Γ)
    { toFun := iF, map_add' := map_add iF, map_smul' := iL }
    { toFun := j, map_add' := map_add j, map_smul' := jL } iinj jsurj ji jex (Φ y) yb e v hv
  exact ⟨n, e', v', h'⟩

end Novikov.WallSurgery.Odd.Stabilize
