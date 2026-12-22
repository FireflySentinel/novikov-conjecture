module

public import Novikov.WallSurgery.Tori.AlignParts

@[expose] public section

noncomputable section

open Set Function

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (appendStab)

theorem exists_frameChoice (N r r' s s' σ extra : ℕ) (hN : 0 < N)
    (hσ : σ = s + (N + (r' + s'))) (hextra : extra = N + (r + s))
    (hrank : r' + (s' + extra) = r + σ) :
    ∃ (split : (Fin σ → ℝ) ≃L[ℝ] (Fin s → ℝ) × (Fin (N + (r' + s')) → ℝ))
      (θ : (Fin σ → ℝ) ≃L[ℝ] ((Fin N → ℝ) × (Fin r' → ℝ) × (Fin s' → ℝ)) × (Fin s → ℝ))
      (ι : (Fin extra → ℝ) ≃L[ℝ] (Fin N → ℝ) × (Fin r → ℝ) × (Fin s → ℝ))
      (Λ : (((Fin N → ℝ) × (Fin r' → ℝ) × (Fin s' → ℝ)) × (Fin extra → ℝ)) ≃L[ℝ]
        (Fin N → ℝ) × (Fin r → ℝ) × (Fin σ → ℝ))
      (γa γb : C(unitInterval, ((Fin N → ℝ) × (Fin r → ℝ) × (Fin σ → ℝ)) →L[ℝ]
        (Fin N → ℝ) × (Fin r → ℝ) × (Fin σ → ℝ))),
      (∀ p : (Fin s → ℝ) × (Fin (N + (r' + s')) → ℝ), split.symm p = hσ ▸ appendStab s _ p) ∧
      (∀ e, (θ e).2 = (split e).1) ∧
      (∀ e e', (split e).2 = (split e').2 → (θ e).1 = (θ e').1) ∧
      (∀ z, Λ z = (Frame.idFrame (Fin N → ℝ) (Fin r' → ℝ) (Fin s' → ℝ)).rotInv
        (Frame.idFrame (Fin N → ℝ) (Fin r → ℝ) (Fin s → ℝ)) θ ι 0 z) ∧
      (∀ s₀ c, γa s₀ (γb s₀ c) = c) ∧ (∀ s₀ c, γb s₀ (γa s₀ c) = c) ∧ (∀ c, γa 0 c = c) ∧
      ∀ c, γa 1 c = Λ ((alignJ N r' s' extra).symm ((alignK N r' s' extra r σ hrank).symm c)) := by
  subst hσ hextra
  set split : (Fin (s + (N + (r' + s'))) → ℝ) ≃L[ℝ] (Fin s → ℝ) × (Fin (N + (r' + s')) → ℝ) :=
    (appendStab s (N + (r' + s'))).symm with hsplit
  obtain ⟨ρ, hρ⟩ := exists_reflect_det (N + (r' + s')) (by omega)
  set R : (Fin (s + (N + (r' + s'))) → ℝ) ≃L[ℝ] (Fin (s + (N + (r' + s'))) → ℝ) :=
    split.trans (((ContinuousLinearEquiv.refl ℝ (Fin s → ℝ)).prodCongr ρ).trans split.symm) with hR
  have hRd : LinearMap.det (R.toLinearEquiv : (Fin (s + (N + (r' + s'))) → ℝ) →ₗ[ℝ]
      (Fin (s + (N + (r' + s'))) → ℝ)) = -1 := by
    have e : (R.toLinearEquiv : (Fin (s + (N + (r' + s'))) → ℝ) →ₗ[ℝ]
        (Fin (s + (N + (r' + s'))) → ℝ)) =
        (split.toLinearEquiv.symm : ((Fin s → ℝ) × (Fin (N + (r' + s')) → ℝ)) →ₗ[ℝ]
          (Fin (s + (N + (r' + s'))) → ℝ)) ∘ₗ
          (LinearMap.prodMap LinearMap.id (ρ.toLinearEquiv : (Fin (N + (r' + s')) → ℝ) →ₗ[ℝ]
            (Fin (N + (r' + s')) → ℝ))) ∘ₗ (split.toLinearEquiv.symm.symm :
              (Fin (s + (N + (r' + s'))) → ℝ) →ₗ[ℝ] ((Fin s → ℝ) × (Fin (N + (r' + s')) → ℝ))) :=
      rfl
    rw [e, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul, hρ]
  obtain ⟨φ, -⟩ : ∃ φ : (Fin (N + (r' + s')) → ℝ) ≃L[ℝ]
      (Fin N → ℝ) × (Fin r' → ℝ) × (Fin s' → ℝ), True :=
    ⟨(appendStab N (r' + s')).symm.trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr (appendStab r' s').symm), trivial⟩
  obtain ⟨ι, -⟩ : ∃ ι : (Fin (N + (r + s)) → ℝ) ≃L[ℝ] (Fin N → ℝ) × (Fin r → ℝ) × (Fin s → ℝ),
      True := ⟨(appendStab N (r + s)).symm.trans
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr (appendStab r s).symm), trivial⟩
  set θ₀ : (Fin (s + (N + (r' + s'))) → ℝ) ≃L[ℝ]
      ((Fin N → ℝ) × (Fin r' → ℝ) × (Fin s' → ℝ)) × (Fin s → ℝ) :=
    split.trans ((ContinuousLinearEquiv.prodComm ℝ _ _).trans
      (φ.prodCongr (ContinuousLinearEquiv.refl ℝ _))) with hθ₀
  obtain ⟨θ, hθc, hdet⟩ := Frame.exists_det_pos
    (Frame.idFrame (Fin N → ℝ) (Fin r' → ℝ) (Fin s' → ℝ))
    (Frame.idFrame (Fin N → ℝ) (Fin r → ℝ) (Fin s → ℝ)) θ₀ ι rfl
    ((alignK N r' s' (N + (r + s)) r (s + (N + (r' + s'))) hrank).symm.trans
      (alignJ N r' s' (N + (r + s))).symm) R hRd
  obtain ⟨γa, γb, hab, hba, h0, h1⟩ := exists_path_of_det_pos _ hdet
  have hsR : ∀ e, split (R e) = ((split e).1, ρ (split e).2) := fun e => by
    change split (split.symm ((split e).1, ρ (split e).2)) = _
    rw [split.apply_symm_apply]
  have hθ2 : ∀ e, (θ e).2 = (split e).1 := by
    intro e
    rcases hθc with rfl | rfl
    · rfl
    · change (split (R e)).1 = (split e).1
      rw [hsR]
  have hθ1 : ∀ e e', (split e).2 = (split e').2 → (θ e).1 = (θ e').1 := by
    intro e e' h
    rcases hθc with rfl | rfl
    · exact congrArg φ h
    · change φ (split (R e)).2 = φ (split (R e')).2
      rw [hsR, hsR, h]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (((Fin N → ℝ) × (Fin r' → ℝ) × (Fin s' → ℝ)) ×
        (Fin (N + (r + s)) → ℝ)) ≃L[ℝ]
      (Fin N → ℝ) × (Fin r → ℝ) × (Fin (s + (N + (r' + s'))) → ℝ),
      ∀ z, Λ z = (Frame.idFrame (Fin N → ℝ) (Fin r' → ℝ) (Fin s' → ℝ)).rotInv
        (Frame.idFrame (Fin N → ℝ) (Fin r → ℝ) (Fin s → ℝ)) θ ι 0 z := by
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      ((Frame.idFrame (Fin N → ℝ) (Fin r' → ℝ) (Fin s' → ℝ)).rotInv
        (Frame.idFrame (Fin N → ℝ) (Fin r → ℝ) (Fin s → ℝ)) θ ι 0)
      ((Frame.idFrame (Fin N → ℝ) (Fin r' → ℝ) (Fin s' → ℝ)).rot
        (Frame.idFrame (Fin N → ℝ) (Fin r → ℝ) (Fin s → ℝ)) θ ι 0)
      (fun z => Frame.rot_rotInv _ _ _ _ _ _) fun z => ?_, fun _ => rfl⟩
    obtain ⟨a, b, e⟩ := z
    exact (Frame.rotInv_rot _ _ _ _ _ _ _ _).trans rfl
  exact ⟨split, θ, ι, Λ, γa, γb, fun _ => rfl, hθ2, hθ1, hΛ, hab, hba, h0,
    fun c => (h1 c).trans (by rw [hΛ]; rfl)⟩

end Novikov.WallSurgery.Tori
