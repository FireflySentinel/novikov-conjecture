module

public import Novikov.WallSurgery.Tori.PastedHomology
public import Novikov.WallSurgery.Tori.NormalPasting
public import Novikov.WallSurgery.Normal.OpenCover
public import Novikov.WallSurgery.Normal.BelowMiddle.Homotopy
public import Novikov.WallSurgery.Odd.Homotopy

@[expose] public section

noncomputable section

open Set Function Topology unitInterval
open scoped ContinuousMap

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (IsConnectedMap isConnectedMap_of_openCover
  isConnectedMap_comp isConnectedMap_congr)
open _root_.Novikov.WallSurgery.Odd (isConnectedMap_of_homotopyEquiv)

universe u

theorem isConnectedMap_of_deformationRetract {S W Y : Type u} [TopologicalSpace S]
    [TopologicalSpace W] [TopologicalSpace Y] (φ : C(W, Y)) (i : C(S, W)) (r : C(W, S))
    (h : (ContinuousMap.id W).Homotopic (i.comp r)) (hri : r.comp i = ContinuousMap.id S)
    {k : ℕ} (c : IsConnectedMap k (φ.comp i)) : IsConnectedMap k φ := by
  let e : W ≃ₕ S := ⟨r, i, h.symm, by rw [hri]⟩
  refine isConnectedMap_congr ?_ (isConnectedMap_comp (isConnectedMap_of_homotopyEquiv e k) c)
  exact ((ContinuousMap.Homotopic.refl φ).comp h).symm

theorem isConnectedMap_of_neighbourhoodRetracts {X Y A B S : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace S]
    [T2Space X] [CompactSpace A] [CompactSpace B] [CompactSpace S] [T2Space A]
    (φ : C(X, Y)) (α : C(A, X)) (β : C(B, X)) (hα : Injective α) (hβ : Injective β)
    (hcover : range α ∪ range β = univ) (f : C(S, A)) (g : C(S, B)) (hf : Injective f)
    (heq : ∀ a b, α a = β b ↔ ∃ s, a = f s ∧ b = g s) (U : Set A) (hU : IsOpen U)
    (hfU : range f ⊆ U) (D : C(I × U, U)) (D0 : ∀ x, D (0, x) = x)
    (D1 : ∀ x, (D (1, x)).1 ∈ range f) (Df : ∀ t x, x.1 ∈ range f → D (t, x) = x)
    (V : Set B) (hV : IsOpen V) (hgV : range g ⊆ V) (E : C(I × V, V))
    (E0 : ∀ x, E (0, x) = x) (E1 : ∀ x, (E (1, x)).1 ∈ range g)
    (Eg : ∀ t x, x.1 ∈ range g → E (t, x) = x) (e : S ≃ₕ Y) (he : ∀ s, e s = φ (α (f s)))
    {k : ℕ} (cA : IsConnectedMap k (φ.comp α)) (cB : IsConnectedMap k (φ.comp β)) :
    IsConnectedMap k φ := by
  have hαe : IsEmbedding α := (α.continuous.isClosedEmbedding hα).isEmbedding
  have hβe : IsEmbedding β := (β.continuous.isClosedEmbedding hβ).isEmbedding
  have hfe : IsEmbedding f := (f.continuous.isClosedEmbedding hf).isEmbedding
  have hαc : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hβc : IsClosed (range β) := (isCompact_range β.continuous).isClosed
  have inα (b : B) (h : β b ∈ range α) : b ∈ range g := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨s, -, rfl⟩ := (heq a b).1 ha
    exact mem_range_self s
  have inβ (a : A) (h : α a ∈ range β) : a ∈ range f := by
    obtain ⟨b, hb⟩ := h
    obtain ⟨s, rfl, -⟩ := (heq a b).1 hb.symm
    exact mem_range_self s
  set O : Set X := range α ∪ β '' V with hO
  set P : Set X := range β ∪ α '' U with hP
  have openSide {C D : Type u} [TopologicalSpace C] [TopologicalSpace D] [CompactSpace D]
      (γ : C(C, X)) (δ : C(D, X)) (W : Set D) (hW : IsOpen W)
      (hc : range γ ∪ range δ = univ) (hi : ∀ d, δ d ∈ range γ → d ∈ W) (hδ : Injective δ) :
      IsOpen (range γ ∪ δ '' W) := by
    have h : (range γ ∪ δ '' W)ᶜ = δ '' Wᶜ := by
      ext x
      constructor
      · intro hx
        rcases (hc.symm ▸ mem_univ x : x ∈ range γ ∪ range δ) with h | ⟨d, rfl⟩
        · exact (hx (Or.inl h)).elim
        · exact ⟨d, fun hd => hx (Or.inr ⟨d, hd, rfl⟩), rfl⟩
      · rintro ⟨d, hd, rfl⟩ (h | ⟨d', hd', e'⟩)
        · exact hd (hi d h)
        · exact hd (hδ e' ▸ hd')
    rw [← isClosed_compl_iff, h]
    exact (hW.isClosed_compl.isCompact.image δ.continuous).isClosed
  have hOo : IsOpen O := openSide α β V hV hcover (fun b h => hgV (inα b h)) hβ
  have hPo : IsOpen P := openSide β α U hU (union_comm (range β) (range α) ▸ hcover)
    (fun a h => hfU (inβ a h)) hα
  have glue {Z : Set X} (F : I × Z → X) (h₁ : ContinuousOn F {p | p.2.1 ∈ range α})
      (h₂ : ContinuousOn F {p | p.2.1 ∈ range β}) : Continuous F := by
    have c {T : Set X} (hT : IsClosed T) : IsClosed {p : I × Z | p.2.1 ∈ T} :=
      hT.preimage (continuous_subtype_val.comp continuous_snd)
    have u : {p : I × Z | p.2.1 ∈ range α} ∪ {p | p.2.1 ∈ range β} = univ :=
      eq_univ_of_forall fun p => (hcover.symm ▸ mem_univ p.2.1 : p.2.1 ∈ range α ∪ range β)
    rw [← continuousOn_univ, ← u]
    exact h₁.union_of_isClosed h₂ (c hαc) (c hβc)
  let hA := hαe.toHomeomorph
  let hB := hβe.toHomeomorph
  have mapA (x : X) (h : x ∈ range α) : α (hA.symm ⟨x, h⟩) = x :=
    congrArg Subtype.val (hA.apply_symm_apply ⟨x, h⟩)
  have mapB (x : X) (h : x ∈ range β) : β (hB.symm ⟨x, h⟩) = x :=
    congrArg Subtype.val (hB.apply_symm_apply ⟨x, h⟩)
  have symmA (a : A) (h : α a ∈ range α) : hA.symm ⟨α a, h⟩ = a := hα (mapA _ h)
  have symmB (b : B) (h : β b ∈ range β) : hB.symm ⟨β b, h⟩ = b := hβ (mapB _ h)
  have memV (x : X) (hx : x ∈ O) (h : x ∈ range β) : hB.symm ⟨x, h⟩ ∈ V := by
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact hgV (inα _ ((mapB x h).symm ▸ hx))
    · rwa [symmB]
  have memU (x : X) (hx : x ∈ P) (h : x ∈ range α) : hA.symm ⟨x, h⟩ ∈ U := by
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact hfU (inβ _ ((mapA x h).symm ▸ hx))
    · rwa [symmA]
  let FB (Z : Set X) (hZ : Z ⊆ O) (t : I) (x : Z) (h : x.1 ∈ range β) : X :=
    β (E (t, ⟨hB.symm ⟨x.1, h⟩, memV x.1 (hZ x.2) h⟩)).1
  have contB (Z : Set X) (hZ : Z ⊆ O) :
      Continuous fun p : {p : I × Z | p.2.1 ∈ range β} => FB Z hZ p.1.1 p.1.2 p.2 := by
    refine β.continuous.comp (continuous_subtype_val.comp (E.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
        (hB.symm.continuous.comp (Continuous.subtype_mk ?_ _)) _))))
    exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have fixB (Z : Set X) (hZ : Z ⊆ O) (t : I) (x : Z) (h : x.1 ∈ range β)
      (h' : x.1 ∈ range α) : FB Z hZ t x h = x.1 := by
    have hg : hB.symm ⟨x.1, h⟩ ∈ range g := inα _ ((mapB x.1 h).symm ▸ h')
    change β (E (t, ⟨hB.symm ⟨x.1, h⟩, _⟩)).1 = x.1
    rw [Eg t ⟨_, _⟩ hg]
    exact mapB x.1 h
  have cO : IsConnectedMap k
      (φ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(O, X))) := by
    classical
    let F : I × O → X := fun p =>
      if h : p.2.1 ∈ range β then FB O subset_rfl p.1 p.2 h else p.2.1
    have FA (p : I × O) (h : p.2.1 ∈ range α) : F p = p.2.1 := by
      by_cases h' : p.2.1 ∈ range β
      · exact (dite_eq_left h').trans (fixB O subset_rfl p.1 p.2 h' h)
      · exact dite_eq_right h'
    have FBeq (p : I × O) (h : p.2.1 ∈ range β) : F p = FB O subset_rfl p.1 p.2 h := dite_eq_left h
    have Fc : Continuous F := by
      refine glue F ?_ ?_
      · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p h => FA p h
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (contB O subset_rfl).congr fun p => (FBeq p.1 p.2).symm
    have FO (p : I × O) : F p ∈ O := by
      by_cases h : p.2.1 ∈ range β
      · rw [FBeq p h]
        exact Or.inr ⟨_, (E _).2, rfl⟩
      · rw [show F p = p.2.1 from dite_eq_right h]
        exact p.2.2
    let H : C(I × O, O) := ⟨fun p => ⟨F p, FO p⟩, Fc.subtype_mk _⟩
    have H1 (x : O) : F (1, x) ∈ range α := by
      by_cases h : x.1 ∈ range β
      · rw [FBeq (1, x) h]
        obtain ⟨s, hs⟩ := E1 ⟨_, memV x.1 x.2 h⟩
        exact ⟨f s, (heq _ _).2 ⟨s, rfl, hs.symm⟩⟩
      · rw [show F (1, x) = x.1 from dite_eq_right h]
        exact (hcover.symm ▸ mem_univ x.1 : x.1 ∈ range α ∪ range β).resolve_right h
    let i : C(A, O) := ⟨fun a => ⟨α a, Or.inl (mem_range_self a)⟩, α.continuous.subtype_mk _⟩
    let r : C(O, A) := ⟨fun x => hA.symm ⟨F (1, x), H1 x⟩,
      hA.symm.continuous.comp ((Fc.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
    have H0 (x : O) : H (0, x) = x := by
      refine Subtype.ext ?_
      change F (0, x) = x.1
      by_cases h : x.1 ∈ range β
      · rw [FBeq (0, x) h]
        change β (E (0, ⟨_, memV x.1 x.2 h⟩)).1 = x.1
        rw [E0]
        exact mapB x.1 h
      · exact dite_eq_right h
    refine isConnectedMap_of_deformationRetract _ i r ?_ ?_ cA
    · exact ⟨⟨H, H0, fun x => Subtype.ext (mapA _ (H1 x)).symm⟩⟩
    · refine ContinuousMap.ext fun a => hα ?_
      exact (mapA _ (H1 (i a))).trans (FA (1, i a) (mem_range_self a))
  have cP : IsConnectedMap k
      (φ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X))) := by
    classical
    let FA' (t : I) (x : P) (h : x.1 ∈ range α) : X :=
      α (D (t, ⟨hA.symm ⟨x.1, h⟩, memU x.1 x.2 h⟩)).1
    let F : I × P → X := fun p => if h : p.2.1 ∈ range α then FA' p.1 p.2 h else p.2.1
    have fixA (t : I) (x : P) (h : x.1 ∈ range α) (h' : x.1 ∈ range β) : FA' t x h = x.1 := by
      have hf' : hA.symm ⟨x.1, h⟩ ∈ range f := inβ _ ((mapA x.1 h).symm ▸ h')
      change α (D (t, ⟨hA.symm ⟨x.1, h⟩, _⟩)).1 = x.1
      rw [Df t ⟨_, _⟩ hf']
      exact mapA x.1 h
    have FB' (p : I × P) (h : p.2.1 ∈ range β) : F p = p.2.1 := by
      by_cases h' : p.2.1 ∈ range α
      · exact (dite_eq_left h').trans (fixA p.1 p.2 h' h)
      · exact dite_eq_right h'
    have FAeq (p : I × P) (h : p.2.1 ∈ range α) : F p = FA' p.1 p.2 h := dite_eq_left h
    have Fc : Continuous F := by
      refine glue F ?_ ?_
      · rw [continuousOn_iff_continuous_domRestrict]
        have c : Continuous fun p : {p : I × P | p.2.1 ∈ range α} => FA' p.1.1 p.1.2 p.2 := by
          refine α.continuous.comp (continuous_subtype_val.comp (D.continuous.comp
            ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
              (hA.symm.continuous.comp (Continuous.subtype_mk ?_ _)) _))))
          exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
        exact c.congr fun p => (FAeq p.1 p.2).symm
      · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p h => FB' p h
    have FP (p : I × P) : F p ∈ P := by
      by_cases h : p.2.1 ∈ range α
      · rw [FAeq p h]
        exact Or.inr ⟨_, (D _).2, rfl⟩
      · rw [show F p = p.2.1 from dite_eq_right h]
        exact p.2.2
    let H : C(I × P, P) := ⟨fun p => ⟨F p, FP p⟩, Fc.subtype_mk _⟩
    have H1 (x : P) : F (1, x) ∈ range β := by
      by_cases h : x.1 ∈ range α
      · rw [FAeq (1, x) h]
        obtain ⟨s, hs⟩ := D1 ⟨_, memU x.1 x.2 h⟩
        exact ⟨g s, ((heq _ _).2 ⟨s, hs.symm, rfl⟩).symm⟩
      · rw [show F (1, x) = x.1 from dite_eq_right h]
        exact (hcover.symm ▸ mem_univ x.1 : x.1 ∈ range α ∪ range β).resolve_left h
    let i : C(B, P) := ⟨fun b => ⟨β b, Or.inl (mem_range_self b)⟩, β.continuous.subtype_mk _⟩
    let r : C(P, B) := ⟨fun x => hB.symm ⟨F (1, x), H1 x⟩,
      hB.symm.continuous.comp ((Fc.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
    have H0 (x : P) : H (0, x) = x := by
      refine Subtype.ext ?_
      change F (0, x) = x.1
      by_cases h : x.1 ∈ range α
      · rw [FAeq (0, x) h]
        change α (D (0, ⟨_, memU x.1 x.2 h⟩)).1 = x.1
        rw [D0]
        exact mapA x.1 h
      · exact dite_eq_right h
    refine isConnectedMap_of_deformationRetract _ i r ?_ ?_ cB
    · exact ⟨⟨H, H0, fun x => Subtype.ext (mapB _ (H1 x)).symm⟩⟩
    · refine ContinuousMap.ext fun b => hβ ?_
      exact (mapB _ (H1 (i b))).trans (FB' (1, i b) (mem_range_self b))
  have cI : IsConnectedMap k
      (φ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(O ∩ P), X))) := by
    classical
    let FA' (t : I) (x : ↥(O ∩ P)) (h : x.1 ∈ range α) : X :=
      α (D (t, ⟨hA.symm ⟨x.1, h⟩, memU x.1 x.2.2 h⟩)).1
    let F : I × ↥(O ∩ P) → X := fun p =>
      if h : p.2.1 ∈ range α then FA' p.1 p.2 h
      else if h' : p.2.1 ∈ range β then FB (O ∩ P) inter_subset_left p.1 p.2 h' else p.2.1
    have other (x : X) (h : x ∉ range α) : x ∈ range β :=
      (hcover.symm ▸ mem_univ x : x ∈ range α ∪ range β).resolve_left h
    have FAeq (p : I × ↥(O ∩ P)) (h : p.2.1 ∈ range α) : F p = FA' p.1 p.2 h := dite_eq_left h
    have FBeq (p : I × ↥(O ∩ P)) (h : p.2.1 ∈ range β) :
        F p = FB (O ∩ P) inter_subset_left p.1 p.2 h := by
      by_cases h' : p.2.1 ∈ range α
      · have hf' : hA.symm ⟨p.2.1, h'⟩ ∈ range f := inβ _ ((mapA p.2.1 h').symm ▸ h)
        have a : FA' p.1 p.2 h' = p.2.1 := by
          change α (D (p.1, ⟨hA.symm ⟨p.2.1, h'⟩, _⟩)).1 = p.2.1
          rw [Df p.1 ⟨_, _⟩ hf']
          exact mapA p.2.1 h'
        rw [FAeq p h', a, fixB (O ∩ P) inter_subset_left p.1 p.2 h h']
      · exact (dite_eq_right h').trans (dite_eq_left h)
    have Fc : Continuous F := by
      refine glue F ?_ ?_
      · rw [continuousOn_iff_continuous_domRestrict]
        have c : Continuous fun p : {p : I × ↥(O ∩ P) | p.2.1 ∈ range α} =>
            FA' p.1.1 p.1.2 p.2 := by
          refine α.continuous.comp (continuous_subtype_val.comp (D.continuous.comp
            ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
              (hA.symm.continuous.comp (Continuous.subtype_mk ?_ _)) _))))
          exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
        exact c.congr fun p => (FAeq p.1 p.2).symm
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (contB (O ∩ P) inter_subset_left).congr fun p => (FBeq p.1 p.2).symm
    have FI (p : I × ↥(O ∩ P)) : F p ∈ O ∩ P := by
      by_cases h : p.2.1 ∈ range α
      · rw [FAeq p h]
        exact ⟨Or.inl (mem_range_self _), Or.inr ⟨_, (D _).2, rfl⟩⟩
      · rw [FBeq p (other _ h)]
        exact ⟨Or.inr ⟨_, (E _).2, rfl⟩, Or.inl (mem_range_self _)⟩
    let H : C(I × ↥(O ∩ P), ↥(O ∩ P)) := ⟨fun p => ⟨F p, FI p⟩, Fc.subtype_mk _⟩
    let j : C(S, X) := α.comp f
    have hje : IsEmbedding j := hαe.comp hfe
    have H1 (x : ↥(O ∩ P)) : F (1, x) ∈ range j := by
      by_cases h : x.1 ∈ range α
      · rw [FAeq (1, x) h]
        obtain ⟨s, hs⟩ := D1 ⟨_, memU x.1 x.2.2 h⟩
        exact ⟨s, congrArg α hs⟩
      · rw [FBeq (1, x) (other _ h)]
        obtain ⟨s, hs⟩ := E1 ⟨_, memV x.1 x.2.1 (other _ h)⟩
        exact ⟨s, (heq _ _).2 ⟨s, rfl, hs.symm⟩⟩
    have jI (s : S) : j s ∈ O ∩ P :=
      ⟨Or.inl (mem_range_self _), Or.inr ⟨f s, hfU (mem_range_self s), rfl⟩⟩
    let hS := hje.toHomeomorph
    have mapS (x : X) (h : x ∈ range j) : j (hS.symm ⟨x, h⟩) = x :=
      congrArg Subtype.val (hS.apply_symm_apply ⟨x, h⟩)
    let i : C(S, ↥(O ∩ P)) := ⟨fun s => ⟨j s, jI s⟩, j.continuous.subtype_mk _⟩
    let r : C(↥(O ∩ P), S) := ⟨fun x => hS.symm ⟨F (1, x), H1 x⟩,
      hS.symm.continuous.comp ((Fc.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
    have H0 (x : ↥(O ∩ P)) : H (0, x) = x := by
      refine Subtype.ext ?_
      change F (0, x) = x.1
      by_cases h : x.1 ∈ range α
      · rw [FAeq (0, x) h]
        change α (D (0, ⟨_, memU x.1 x.2.2 h⟩)).1 = x.1
        rw [D0]
        exact mapA x.1 h
      · rw [FBeq (0, x) (other _ h)]
        change β (E (0, ⟨_, memV x.1 x.2.1 (other _ h)⟩)).1 = x.1
        rw [E0]
        exact mapB x.1 (other _ h)
    refine isConnectedMap_of_deformationRetract _ i r ?_ ?_ ?_
    · exact ⟨⟨H, H0, fun x => Subtype.ext (mapS _ (H1 x)).symm⟩⟩
    · refine ContinuousMap.ext fun s => hje.injective ((mapS _ (H1 (i s))).trans ?_)
      change F (1, i s) = j s
      have h : (i s).1 ∈ range α := mem_range_self (f s)
      have hf' : hA.symm ⟨(i s).1, h⟩ ∈ range f := ⟨s, (hα (mapA _ h)).symm⟩
      rw [FAeq (1, i s) h]
      change α (D (1, ⟨hA.symm ⟨(i s).1, h⟩, _⟩)).1 = j s
      rw [Df 1 ⟨_, _⟩ hf']
      exact mapA _ h
    · refine isConnectedMap_congr ?_ (isConnectedMap_of_homotopyEquiv e k)
      rw [show e.toFun = (φ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(O ∩ P), X))).comp i
        from ContinuousMap.ext he]
  have univY : IsConnectedMap k ((Homeomorph.Set.univ Y).symm.toHomotopyEquiv.toFun) :=
    isConnectedMap_of_homotopyEquiv _ k
  have univY' : IsConnectedMap k
      (((Homeomorph.setCongr (univ_inter (univ : Set Y))).trans
        (Homeomorph.Set.univ Y)).symm.toHomotopyEquiv.toFun) :=
    isConnectedMap_of_homotopyEquiv _ k
  refine isConnectedMap_of_openCover φ (V₁ := O) (V₂ := P) (W₁ := univ) (W₂ := univ) hOo hPo
    isOpen_univ isOpen_univ ?_ (union_self _) k _ _ _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (isConnectedMap_comp cO univY) (isConnectedMap_comp cP univY)
    (isConnectedMap_comp cI univY')
  refine eq_univ_of_forall fun x => ?_
  rcases (hcover.symm ▸ mem_univ x : x ∈ range α ∪ range β) with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)

theorem NormalPasting.isConnectedMap {k n : ℕ} {y' : StructureRep k n}
    {ξ ξ' η : _root_.Novikov.WallSurgery.Normal.ProjectionBundle (Target (k + 1) n)}
    {P : _root_.Novikov.WallSurgery.Normal.NormalMap.{0} ξ (k + 1 + n)}
    {P' : _root_.Novikov.WallSurgery.Normal.NormalMap.{0} ξ' (k + 1 + n)}
    {R : _root_.Novikov.WallSurgery.Normal.NormalMap.{0} η (k + 1 + n)}
    (G : NormalPasting P P' R y') {j : ℕ} (h : IsConnectedMap j P.map)
    (h' : IsConnectedMap j P'.map) : IsConnectedMap j R.map := by
  have faceData {M : Type} [TopologicalSpace M] {face : y'.manifold → M}
      {κ : y'.manifold × I → M} (c : Continuous κ) (z : ∀ q, κ (q, 0) = face q)
      (inj : InjOn κ {p | (p.2 : ℝ) < 1}) : Continuous face ∧ Injective face := by
    refine ⟨(c.comp (continuous_id.prodMk continuous_const)).congr z, fun a b e => ?_⟩
    rw [← z, ← z] at e
    have small (q : y'.manifold) : (q, (0 : I)) ∈ {p : y'.manifold × I | (p.2 : ℝ) < 1} :=
      show (0 : ℝ) < 1 from one_pos
    exact congrArg Prod.fst (inj (small a) (small b) e)
  obtain ⟨cf, hf⟩ := faceData G.isSeamCollar.continuous G.isSeamCollar.zero G.isSeamCollar.injOn
  obtain ⟨cg, -⟩ :=
    faceData G.isSeamCollar'.continuous G.isSeamCollar'.zero G.isSeamCollar'.injOn
  let f : C(y'.manifold, P.manifold) := ⟨G.face, cf⟩
  let g : C(y'.manifold, P'.manifold) := ⟨G.face', cg⟩
  obtain ⟨U, hU, hfU, -, D, D0, Df, D1⟩ := G.retract univ isOpen_univ (subset_univ _)
  obtain ⟨V, hV, hgV, -, E, E0, Eg, E1⟩ := G.retract' univ isOpen_univ (subset_univ _)
  let s : C(y'.manifold, Target (k + 1) n) := (R.map.comp G.left.incl).comp f
  obtain ⟨t, ht, ht'⟩ := exists_seam_inverse y' s fun q => by
    change (R.map (G.left.incl (G.face q))).2 = (y'.map q).2
    rw [G.left.map_incl, G.left.torus_fold, G.face_torus]
  let e : y'.manifold ≃ₕ Target (k + 1) n := ⟨s, t, ht', ht⟩
  have side {M : Type} [TopologicalSpace M]
      {Q : C(M, Target (k + 1) n)} {β : C(M, R.manifold)}
      {fold : C(Target (k + 1) n, Target (k + 1) n)}
      (hfold : fold.Homotopic (ContinuousMap.id (Target (k + 1) n)))
      (hmap : ∀ w, R.map (β w) = fold (Q w)) (c : IsConnectedMap j Q) :
      IsConnectedMap j (R.map.comp β) := by
    have e : fold.comp Q = R.map.comp β := ContinuousMap.ext fun w => (hmap w).symm
    refine isConnectedMap_congr ?_ c
    have hh := hfold.comp (ContinuousMap.Homotopic.refl Q)
    rw [e, ContinuousMap.id_comp] at hh
    exact hh.symm
  exact isConnectedMap_of_neighbourhoodRetracts R.map G.left.incl G.right.incl G.injective_left
    G.injective_right G.range_union f g hf G.eq_iff U hU hfU D D0 D1 Df V hV hgV E E0 E1 Eg e
    (fun _ => rfl) (side G.left.homotopic_fold G.left.map_incl h)
    (side G.right.homotopic_fold G.right.map_incl h')

end Novikov.WallSurgery.Tori
