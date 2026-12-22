module

public import Novikov.WallSurgery.Tori.AlignLinear

@[expose] public section

noncomputable section

open Set Function

namespace Novikov.WallSurgery.Tori

namespace Frame

variable {E U' V' U V R' R Xt S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U'] [NormedSpace ℝ U']
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R'] [NormedSpace ℝ R']
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup Xt] [NormedSpace ℝ Xt]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  (θ : S ≃L[ℝ] (E × R' × U') × U) (ι : Xt ≃L[ℝ] E × R × U)

theorem rotInv_of_swInv (A : Frame E V' U' (E × R' × U')) (B : Frame E V U (E × R × U))
    (T' : V' →L[ℝ] R') (T : V →L[ℝ] R) (hA : ∀ t v u, A.toFun (t, v, u) = (t, T' v, u))
    (hB : ∀ t w u, B.toFun (t, w, u) = (t, T w, u)) (t : E) (w : V) (e : S) :
    (idFrame E R' U').rotInv (idFrame E R U) θ ι 0
      ((t, T' (A.swInv B θ ι (w, e)).1, (A.swInv B θ ι (w, e)).2.1),
        (A.swInv B θ ι (w, e)).2.2) = (t, T w, e) := by
  have h₁ : ((t, T' (A.swInv B θ ι (w, e)).1, (A.swInv B θ ι (w, e)).2.1),
      (A.swInv B θ ι (w, e)).2.2) = A.ast (t, A.swInv B θ ι (w, e)) := by
    change _ = (A.toFun (t, (A.swInv B θ ι (w, e)).1, (A.swInv B θ ι (w, e)).2.1),
      (A.swInv B θ ι (w, e)).2.2)
    rw [hA]
  have h₂ : A.ast (t, A.swInv B θ ι (w, e)) =
      (idFrame E R' U').rot (idFrame E R U) θ ι 0 (t, T w, e) := by
    rw [← A.rot_zero B θ ι]
    exact rot_std A B θ ι (ContinuousLinearMap.id ℝ E) T' T hA hB 0 t w e
  rw [h₁, h₂, rotInv_rot]
  rfl

theorem rot_rotInv_std {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (A₂ : Frame E₂ V' U' (E × R' × U'))
    (B₂ : Frame E₂ V U (E × R × U)) (δ : E₂ →L[ℝ] E) (T' : V' →L[ℝ] R') (T : V →L[ℝ] R)
    (hA : ∀ t v u, A₂.toFun (t, v, u) = (δ t, T' v, u))
    (hB : ∀ t w u, B₂.toFun (t, w, u) = (δ t, T w, u)) (s : ℝ) (c : (E × R' × U') × Xt) :
    A₂.rot B₂ θ ι s (A₂.rotInv B₂ θ ι 0 c) =
      (idFrame E R' U').rot (idFrame E R U) θ ι s
        ((idFrame E R' U').rotInv (idFrame E R U) θ ι 0 c) := by
  have hrs : ∀ (s : ℝ) (t : E₂) (w : V) (e : S), A₂.rot B₂ θ ι s (t, w, e) =
      (idFrame E R' U').rot (idFrame E R U) θ ι s (δ t, T w, e) := fun s t w e =>
    rot_std A₂ B₂ θ ι δ T' T hA hB s t w e
  obtain ⟨⟨t, w, e⟩, hz⟩ : ∃ z, A₂.rotInv B₂ θ ι 0 c = z := ⟨_, rfl⟩
  have h₁ : A₂.rot B₂ θ ι 0 (t, w, e) = c := by
    rw [← hz, rot_rotInv]
  rw [hrs] at h₁
  have h₂ : (idFrame E R' U').rotInv (idFrame E R U) θ ι 0 c = (δ t, T w, e) := by
    rw [← h₁, rotInv_rot]
    rfl
  rw [hz, hrs, h₂]

theorem rot_rotInv_of_exists {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A₂ : Frame E₂ V' U' (E × R' × U')) (B₂ : Frame E₂ V U (E × R × U)) (T' : V' →L[ℝ] R')
    (T : V →L[ℝ] R) (h : ∃ δ : E₂ →L[ℝ] E, (∀ t v u, A₂.toFun (t, v, u) = (δ t, T' v, u)) ∧
      ∀ t w u, B₂.toFun (t, w, u) = (δ t, T w, u)) (s : ℝ) (c : (E × R' × U') × Xt) :
    A₂.rot B₂ θ ι s (A₂.rotInv B₂ θ ι 0 c) =
      (idFrame E R' U').rot (idFrame E R U) θ ι s
        ((idFrame E R' U').rotInv (idFrame E R U) θ ι 0 c) := by
  obtain ⟨δ, hA, hB⟩ := h
  exact rot_rotInv_std θ ι A₂ B₂ δ T' T hA hB s c

theorem rotInv_pi_div_two {S₁ S₂ E₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : Frame E₂ V' U' (E × R' × U')) (B : Frame E₂ V U (E × R × U)) (split : S ≃L[ℝ] S₁ × S₂) (κ : S₁ ≃L[ℝ] U)
    (hθ : ∀ e, (θ e).2 = κ (split e).1)
    (hθ₁ : ∀ e e', (split e).2 = (split e').2 → (θ e).1 = (θ e').1) (t : E₂) (w : V) (e : S) :
    (idFrame E R' U').rotInv (idFrame E R U) θ ι (Real.pi / 2)
      (A.rot B θ ι (Real.pi / 2) (t, w, e)) =
      ((B.toFun (t, w, κ (split e).1)).1, (B.toFun (t, w, κ (split e).1)).2.1,
        split.symm (κ.symm (B.toFun (t, w, κ (split e).1)).2.2, (split e).2)) := by
  obtain ⟨bb, hbb⟩ : ∃ bb, B.toFun (t, w, κ (split e).1) = bb := ⟨_, rfl⟩
  rw [hbb]
  have h₂ : A.rot B θ ι (Real.pi / 2) (t, w, e) = ((θ e).1, ι.symm bb) := by
    rw [rot_pi_div_two, hθ, hbb]
  obtain ⟨e', he'⟩ : ∃ e', split.symm (κ.symm bb.2.2, (split e).2) = e' := ⟨_, rfl⟩
  have h₃ : (θ e').1 = (θ e).1 := by
    refine hθ₁ _ _ ?_
    rw [← he', split.apply_symm_apply]
  have h₄ : (θ e').2 = bb.2.2 := by
    rw [hθ, ← he', split.apply_symm_apply]
    exact κ.apply_symm_apply _
  have h₅ : (idFrame E R' U').rot (idFrame E R U) θ ι (Real.pi / 2) (bb.1, bb.2.1, e') =
      ((θ e).1, ι.symm bb) := by
    rw [rot_pi_div_two, ← h₃, h₄]
    rfl
  rw [h₂, ← h₅, rotInv_rot, he']
  rfl

theorem apply_collar (A : Frame E V' U' (E × R' × U')) (B : Frame E V U (E × R × U))
    (T' : V' →L[ℝ] R') (T : V →L[ℝ] R) (hA : ∀ t v u, A.toFun (t, v, u) = (t, T' v, u))
    (hB : ∀ t w u, B.toFun (t, w, u) = (t, T w, u))
    (uo : (E × R × S) →L[ℝ] E × R × S) (huo : ∀ z, uo z = z)
    (F : (E × V' × U') →L[ℝ] E × R' × U') (dv δ : E) (hF : ∀ v u, F (dv, v, u) = (δ, T' v, u))
    (Φ : (V × S) →L[ℝ] V' × U' × Xt) (hΦ : Φ = A.swInv B θ ι) (w : V) (e : S) :
    uo ((idFrame E R' U').rotInv (idFrame E R U) θ ι 0
      (F (dv, (Φ (w, e)).1, (Φ (w, e)).2.1), (Φ (w, e)).2.2)) = (δ, T w, e) := by
  rw [huo, hF, hΦ]
  exact rotInv_of_swInv θ ι A B T' T hA hB δ w e

theorem apply_face {S₁ S₂ E₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : Frame E₂ V' U' (E × R' × U')) (B : Frame E₂ V U (E × R × U))
    (split : S ≃L[ℝ] S₁ × S₂) (κ : S₁ ≃L[ℝ] U) (hθ : ∀ e, (θ e).2 = κ (split e).1)
    (hθ₁ : ∀ e e', (split e).2 = (split e').2 → (θ e).1 = (θ e').1)
    (uo : (E × R × S) →L[ℝ] E × R × S) (Φ : (V × S) →L[ℝ] V' × U' × Xt) (t : E₂) (w : V) (e : S)
    (huo : uo ((idFrame E R' U').rotInv (idFrame E R U) θ ι 0 (A.ast (t, Φ (w, e)))) =
      (idFrame E R' U').rotInv (idFrame E R U) θ ι (Real.pi / 2)
        (A.rot B θ ι (Real.pi / 2) (t, w, e)))
    (F : (E × V' × U') →L[ℝ] E × R' × U') (dv : E) (hF : ∀ v u, F (dv, v, u) = A.toFun (t, v, u))
    (b : E × R × U) (hb : B.toFun (t, w, κ (split e).1) = b) :
    uo ((idFrame E R' U').rotInv (idFrame E R U) θ ι 0
      (F (dv, (Φ (w, e)).1, (Φ (w, e)).2.1), (Φ (w, e)).2.2)) =
      (b.1, b.2.1, split.symm (κ.symm b.2.2, (split e).2)) := by
  have h : (F (dv, (Φ (w, e)).1, (Φ (w, e)).2.1), (Φ (w, e)).2.2) = A.ast (t, Φ (w, e)) := by
    rw [hF]
    rfl
  rw [h, huo, ← hb]
  exact rotInv_pi_div_two θ ι A B split κ hθ hθ₁ t w e

end Frame

end Novikov.WallSurgery.Tori
