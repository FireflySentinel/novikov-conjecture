module

public import Novikov.WallSurgery.Tori.Basic
public import Novikov.WallSurgery.Tori.Laurent.Filtration
public import Novikov.WallSurgery.Tori.Laurent.Transfer
public import Novikov.WallSurgery.Tori.Laurent.Residue
public import Mathlib.Data.Nat.Choose.Sum
public import Novikov.WallSurgery.LGroup.EvenSignature
public import Novikov.WallSurgery.LGroup.EvenArf
public import Novikov.WallSurgery.LGroup.Functor
public import Novikov.WallSurgery.LGroup.OddTrivialGroup

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall

section Trivial

variable (π π' : Type) [Group π] [Group π']

def trivialOrientedHom : OrientedHom (1 : π →* ℤˣ) (1 : π' →* ℤˣ) := ⟨1, rfl⟩

def wallAuxTrivialMap : (m k : ℕ) → WallLAux π m k →+ WallLAux π' m k
  | 0, k => EvenLGroup.map (k := k) (trivialOrientedHom π π')
  | 1, k => OddLGroup.map (k := k) (trivialOrientedHom π π')
  | m + 2, k => wallAuxTrivialMap m (k + 1)

variable [Subsingleton π]

theorem trivialOrientedHom_comp :
    (trivialOrientedHom π' π).comp (trivialOrientedHom π π') = OrientedHom.id (1 : π →* ℤˣ) := by
  have h : (trivialOrientedHom π' π).toMonoidHom.comp (trivialOrientedHom π π').toMonoidHom =
      MonoidHom.id π := MonoidHom.ext fun _ => Subsingleton.elim _ _
  unfold OrientedHom.comp OrientedHom.id
  congr

theorem wallAuxTrivialMap_injective (m k : ℕ) :
    Function.Injective (wallAuxTrivialMap π π' m k) := by
  induction m, k using WallLAux.induct with
  | case1 k =>
    refine Function.LeftInverse.injective (g := EvenLGroup.map (k := k)
      (trivialOrientedHom π' π)) fun x => ?_
    change EvenLGroup.map _ (EvenLGroup.map _ x) = x
    rw [EvenLGroup.map_map, trivialOrientedHom_comp, EvenLGroup.map_id]
  | case2 k =>
    intro x y _
    exact Subsingleton.elim (α := OddLGroup (1 : π →* ℤˣ) k) x y
  | case3 m k ih => exact ih

theorem finite_and_finrank_le_wallAux (m k : ℕ) :
    Module.Finite ℤ (WallLAux π m k) ∧
      Module.finrank ℤ (WallLAux π m k) ≤ if 4 ∣ m + 2 * k then 1 else 0 := by
  induction m, k using WallLAux.induct with
  | case1 k =>
    change Module.Finite ℤ (EvenLGroup (1 : π →* ℤˣ) k) ∧
      Module.finrank ℤ (EvenLGroup (1 : π →* ℤˣ) k) ≤ if 4 ∣ 0 + 2 * k then 1 else 0
    rcases Nat.even_or_odd k with hk | hk
    · obtain ⟨e, -⟩ := EvenLGroup.exists_addEquiv_int (π := π) (w := 1) (k := k) hk
      have h4 : 4 ∣ 0 + 2 * k := by
        obtain ⟨t, ht⟩ := hk
        omega
      rw [ite_eq_left h4]
      exact ⟨Module.Finite.equiv e.symm.toIntLinearEquiv,
        (e.toIntLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)).le⟩
    · obtain ⟨e, -⟩ := EvenLGroup.exists_addEquiv_zmod_two (π := π) (w := 1) (k := k) hk
      have : Finite (EvenLGroup (1 : π →* ℤˣ) k) := Finite.of_equiv (ZMod 2) e.symm.toEquiv
      refine ⟨Module.Finite.of_finite, ?_⟩
      have h0 : Module.finrank ℤ (EvenLGroup (1 : π →* ℤˣ) k) = 0 :=
        Module.finrank_eq_zero_iff.2 fun x => ⟨2, two_ne_zero, e.injective (by
          rw [map_zsmul, map_zero, two_zsmul]
          exact CharTwo.add_self_eq_zero _)⟩
      rw [h0]
      exact Nat.zero_le _
  | case2 k =>
    have : Subsingleton (WallLAux π 1 k) :=
      inferInstanceAs (Subsingleton (OddLGroup (1 : π →* ℤˣ) k))
    refine ⟨Module.Finite.of_finite, ?_⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  | case3 m k ih =>
    have h : m + 2 + 2 * k = m + 2 * (k + 1) := by omega
    rw [h]
    exact ih

end Trivial

theorem transferRingHom_zero (l : Fin 0 → ℕ) (hl : ∀ i, l i ≠ 0) (a : LaurentRing 0)
    (i j : Fin (∏ i, l i)) : transferRingHom l hl a i j = a := by
  obtain ⟨u, rfl⟩ := finPiFinEquiv.surjective i
  obtain ⟨v, rfl⟩ := finPiFinEquiv.surjective j
  induction a using laurent_induction with
  | zero => rw [map_zero, Matrix.zero_apply]
  | add x y hx hy => rw [map_add, Matrix.add_apply, hx, hy]
  | single g c =>
    rw [transferRingHom_monomial, ite_eq_left (Subsingleton.elim _ _)]
    congr 1
    exact Subsingleton.elim _ _

theorem transfer_zero (l : Fin 0 → ℕ) (hl : ∀ i, l i ≠ 0) (m : ℕ)
    (x : WallL (FreeAbelian 0) m) : transfer l hl m x = x := by
  have : Unique (Fin (∏ i, l i)) := by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    infer_instance
  have key : ∀ (j k : ℕ) (y : WallLAux (FreeAbelian 0) j k),
      (transferRep l hl).lMap j k y = y := by
    intro j k
    induction j, k using WallLAux.induct with
    | case1 k =>
      intro y
      change EvenLGroup (1 : FreeAbelian 0 →* ℤˣ) k at y
      change (transferRep l hl).evenMap k y = y
      induction y using Quot.ind with | _ a =>
      refine EvenLGroup.mk_eq_mk (SimpleHermitianForm.isStablyIsometric_of_isIsometric ?_)
      have h : (transferRep l hl).form a.form =
          a.form.reindex (Equiv.prodUnique (Fin a.rank) (Fin (∏ i, l i))).symm := by
        obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = a.form.exists_ofMatrix.choose := ⟨_, rfl⟩
        have e : a.form = .ofMatrix k ψ := hψ ▸ a.form.exists_ofMatrix.choose_spec
        rw [MatrixRep.form, ← hψ, e, HermitianForm.ofMatrix_reindex]
        congr 1
        refine Matrix.ext fun p q => ?_
        exact transferRingHom_zero l hl _ _ _
      change (((transferRep l hl).form a.form).reindex finProdFinEquiv).IsIsometric a.form
      rw [h]
      exact ((HermitianForm.isIsometric_reindex _ _).trans
        (HermitianForm.isIsometric_reindex _ _)).symm
    | case2 k =>
      intro y
      exact Subsingleton.elim (α := OddLGroup (1 : FreeAbelian 0 →* ℤˣ) k) _ _
    | case3 j k ih => exact ih
  exact key m 0 x

abbrev TransferFiltration (n m : ℕ) :=
  WeightFiltration (WallL (FreeAbelian n) m)
    (fun l : {l : Fin n → ℕ // ∀ i, l i ≠ 0} => transfer l.1 l.2 m)
    (fun l => ⟨fun _ => l.1, fun _ => l.2⟩)

theorem card_filter_card (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun s : Finset (Fin n) => p s.card).card =
      ∑ i ∈ Finset.range (n + 1), n.choose i * (if p i then 1 else 0) := by
  rw [Finset.card_filter, ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun i => if p i then 1 else 0), Finset.card_univ,
    Fintype.card_fin]
  rfl

theorem card_filter_card_succ (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun s : Finset (Fin (n + 1)) => p s.card).card =
      (Finset.univ.filter fun s : Finset (Fin n) => p s.card).card +
        (Finset.univ.filter fun s : Finset (Fin n) => p (s.card + 1)).card := by
  rw [card_filter_card, card_filter_card n, card_filter_card n (fun i => p (i + 1))]
  exact Finset.sum_choose_succ_mul (R := ℕ) (fun i _ => if p i then 1 else 0) n

theorem exists_transferFiltration_of_residue
    (res : ∀ n m : ℕ, ∃ B : WallL (FreeAbelian (n + 1)) (m + 1) →+ WallL (FreeAbelian n) m,
      (∀ c, B c = 0 → ∃ a, inclusion (m + 1) a = c) ∧
        ∀ (l : Fin (n + 1) → ℕ) (hl : ∀ i, l i ≠ 0) (c),
          B (transfer l hl (m + 1) c) = transfer (Fin.init l) (fun _ => hl _) m (B c))
    (inc : ∀ (n m : ℕ) (l : Fin (n + 1) → ℕ) (hl : ∀ i, l i ≠ 0) (a),
      transfer l hl m (inclusion m a) =
        l (Fin.last n) • inclusion m (transfer (Fin.init l) (fun _ => hl _) m a))
    (n m : ℕ) (h : n ≤ m) :
    Module.Finite ℤ (WallL (FreeAbelian n) m) ∧
      Module.finrank ℤ (WallL (FreeAbelian n) m) ≤
        (Finset.univ.filter fun s : Finset (Fin n) => 4 ∣ m - n + s.card).card ∧
      ∃ F : TransferFiltration n m,
        ∃ f : WallL (FreeAbelian n) m →+ WallL PUnit (m - n), f.ker = F.M 1 := by
  induction n generalizing m with
  | zero =>
    obtain ⟨fin, rank⟩ := finite_and_finrank_le_wallAux (FreeAbelian 0) m 0
    refine ⟨fin, rank.trans (le_of_eq ?_), ?_⟩
    · rw [card_filter_card 0 (fun i => 4 ∣ m - 0 + i), Finset.sum_range_one]
      simp
    refine ⟨?_, wallAuxTrivialMap (FreeAbelian 0) PUnit m 0, ?_⟩
    · exact
        { length := 1
          M := fun a => if a = 0 then ⊤ else ⊥
          w := fun a => if a = 0 then 0 else 1
          length_pos := one_pos
          M_zero := ite_eq_left rfl
          M_length := ite_eq_right one_ne_zero
          antitone := fun a b hab => by
            dsimp only
            split_ifs with hb ha
            · exact le_rfl
            · omega
            · exact le_top
            · exact le_rfl
          stable := fun l a x hx => by rwa [transfer_zero]
          graded := fun l a x hx => by
            rw [transfer_zero]
            rcases eq_or_ne a 0 with rfl | ha
            · rw [ite_eq_left rfl, pow_zero, one_nsmul, sub_self]
              exact zero_mem _
            · rw [ite_eq_right ha] at hx ⊢
              rw [AddSubgroup.mem_bot.1 hx, smul_zero, sub_zero]
              exact zero_mem _
          one_le_weight := fun a ha => le_of_eq (ite_eq_right (by omega)).symm }
    · exact (AddMonoidHom.ker_eq_bot_iff _).2
        (wallAuxTrivialMap_injective (FreeAbelian 0) PUnit m 0)
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨finQ, rankQ, FQ, f, hf⟩ := ih m (by omega)
    obtain ⟨finP, rankP, FP, -⟩ := ih (m + 1) (by omega)
    obtain ⟨B, hex, hB⟩ := res n m
    have hex' : ∀ c, B c = 0 → c ∈ (inclusion (n := n) (m + 1)).range := hex
    obtain ⟨fin, rank⟩ := finite_and_finrank_le_of_exact (inclusion (n := n) (m + 1)) B hex'
    have hd : m + 1 - (n + 1) = m - n := by omega
    refine ⟨fin, rank.trans ?_, ?_⟩
    · refine (add_le_add rankQ rankP).trans (le_of_eq ?_)
      rw [hd, card_filter_card_succ n (fun i => 4 ∣ m - n + i)]
      have e : ∀ i, m + 1 - n + i = m - n + (i + 1) := fun i => by omega
      simp only [e]
    let ρ : {l : Fin (n + 1) → ℕ // ∀ i, l i ≠ 0} → {l : Fin n → ℕ // ∀ i, l i ≠ 0} :=
      fun l => ⟨Fin.init l.1, fun _ => l.2 _⟩
    have hB' : ∀ (l : {l : Fin (n + 1) → ℕ // ∀ i, l i ≠ 0}) c,
        B (transfer l.1 l.2 (m + 1) c) = transfer (ρ l).1 (ρ l).2 m (B c) :=
      fun l c => hB l.1 l.2 c
    have inc' : ∀ (l : {l : Fin (n + 1) → ℕ // ∀ i, l i ≠ 0}) a,
        transfer l.1 l.2 (m + 1) (inclusion (m + 1) a) =
          l.1 (Fin.last n) • inclusion (m + 1) (transfer (ρ l).1 (ρ l).2 (m + 1) a) :=
      fun l a => inc n (m + 1) l.1 l.2 a
    let F : TransferFiltration (n + 1) (m + 1) :=
      WeightFiltration.extension (TL := fun l : {l : Fin (n + 1) → ℕ // ∀ i, l i ≠ 0} =>
          transfer l.1 l.2 (m + 1)) (TP := fun l => transfer l.1 l.2 (m + 1))
        (TQ := fun l => transfer l.1 l.2 m) (P := WallL (FreeAbelian n) (m + 1)) (Q := WallL (FreeAbelian n) m)
        (L := WallL (FreeAbelian (n + 1)) (m + 1)) (J := {l : Fin n → ℕ // ∀ i, l i ≠ 0})
        (JL := {l : Fin (n + 1) → ℕ // ∀ i, l i ≠ 0})
        (cL := fun l => ⟨fun _ => l.1, fun _ => l.2⟩)
        (c := fun l => ⟨fun _ => l.1, fun _ => l.2⟩) (inclusion (n := n) (m + 1)) B ρ
        (fun l => l.1 (Fin.last n)) hex' hB' inc' (fun _ => rfl) (fun _ => rfl) FP FQ
    have F1 : F.M 1 = (FQ.M 1).comap B := WeightFiltration.extension_one ..
    refine ⟨F, ?_⟩
    rw [hd]
    refine ⟨f.comp B, ?_⟩
    rw [F1, ← hf]
    exact (AddMonoidHom.comap_ker f B).symm

theorem exists_transferFiltration (n m : ℕ) (h : n ≤ m) :
    Module.Finite ℤ (WallL (FreeAbelian n) m) ∧
      Module.finrank ℤ (WallL (FreeAbelian n) m) ≤
        (Finset.univ.filter fun s : Finset (Fin n) => 4 ∣ m - n + s.card).card ∧
      ∃ F : TransferFiltration n m,
        ∃ f : WallL (FreeAbelian n) m →+ WallL PUnit (m - n), f.ker = F.M 1 :=
  exists_transferFiltration_of_residue exists_residue
    (fun _ m l hl a => transfer_include l hl m a) n m h

theorem finite_and_finrank_le_wallL (n m : ℕ) (h : n ≤ m) :
    Module.Finite ℤ (WallL (FreeAbelian n) m) ∧
      Module.finrank ℤ (WallL (FreeAbelian n) m) ≤
        Fintype.card {s : Finset (Fin n) // n ≤ m + s.card ∧ 4 ∣ m + s.card - n} := by
  obtain ⟨fin, rank, -⟩ := exists_transferFiltration n m h
  refine ⟨fin, rank.trans (le_of_eq ?_)⟩
  rw [Fintype.card_subtype]
  refine congrArg _ (Finset.filter_congr fun s _ => ?_)
  rw [show m + s.card - n = m - n + s.card by omega]
  exact (and_iff_right (by omega)).symm

end Novikov.WallSurgery.Tori
