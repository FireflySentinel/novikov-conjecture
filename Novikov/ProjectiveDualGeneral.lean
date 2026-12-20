module

public import Novikov.SurgeryDualDegree

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def projectiveDoubleDualComponent (n : ℤ) (X : ProjectiveChain (C := C)) (i : ℤ) :
    (projectiveDualChain d n (projectiveDualChain d n X)).X i ≅ X.X i :=
  eqToIso (doubleDualObjectEq d n i X) ≪≫ signedIdentityIso _ (i*(n-i))

theorem orientationSign_doubleDual (n i j : ℤ) (h : j+1=i) :
    orientationSign (i*(n-i))=orientationSign (n-i+1)*orientationSign (n-(n-j)+1)*
      orientationSign (j*(n-j)) := by
  have he : i*(n-i)+2*i = (n-i+1)+(n-(n-j)+1)+j*(n-j) := by
    rw [←h]
    ring
  have hz : orientationSign (2*i)=1 := ite_eq_left ⟨i,by ring⟩
  have hh := congrArg orientationSign he
  rw [orientationSign_add,hz,mul_one,orientationSign_add,orientationSign_add] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
theorem projectiveDoubleDualComponent_comm (n : ℤ) (X : ProjectiveChain (C := C)) (i j : ℤ)
    (h : (ComplexShape.down ℤ).Rel i j) :
    (projectiveDoubleDualComponent d n X i).hom ≫ X.d i j =
      (projectiveDualChain d n (projectiveDualChain d n X)).d i j ≫
        (projectiveDoubleDualComponent d n X j).hom := by
  let a := n-(n-i)
  let b := n-(n-j)
  have ha : a=i := by dsimp [a]; omega
  have hb : b=j := by dsimp [b]; omega
  change (eqToHom (doubleDualObjectEq d n i X) ≫ (orientationSign (i*(n-i)) • 𝟙 _)) ≫ X.d i j =
    (orientationSign (n-i+1) • projectiveAdjoint d
      (orientationSign (n-(n-j)+1) • projectiveAdjoint d (X.d a b))) ≫
        eqToHom (doubleDualObjectEq d n j X) ≫ (orientationSign (j*(n-j)) • 𝟙 _)
  rw [projectiveAdjoint_zsmul,smul_smul]
  simp only [comp_zsmul,zsmul_comp,Category.comp_id,smul_smul]
  rw [← mul_comm (orientationSign (n-i+1)*orientationSign (n-(n-j)+1)) _,← orientationSign_doubleDual n i j h]
  apply congrArg (orientationSign (i*(n-i)) • ·)
  let p₀ := eqToHom (projectiveDualObj_dual d (X.X a))
  let p₁ := eqToHom (congrArg X.X ha)
  let q₀ := eqToHom (projectiveDualObj_dual d (X.X b))
  let q₁ := eqToHom (congrArg X.X hb)
  have hi₀ : eqToHom (doubleDualObjectEq d n i X) = p₀≫p₁ := by
    exact (congrArg eqToHom (Subsingleton.elim _ _)).trans (eqToHom_trans _ _).symm
  have hi₁ : eqToHom (doubleDualObjectEq d n j X) = q₀≫q₁ := by
    exact (congrArg eqToHom (Subsingleton.elim _ _)).trans (eqToHom_trans _ _).symm
  rw [hi₀,hi₁]
  have hd : p₁ ≫ X.d i j = X.d a b ≫ q₁ := by
    have h' : ∀ {a b i j : ℤ} (ha : a=i) (hb : b=j),
        eqToHom (congrArg X.X ha) ≫ X.d i j = X.d a b ≫ eqToHom (congrArg X.X hb) := by
      intro a b i j ha hb
      subst i
      subst j
      simp
    exact h' ha hb
  calc
    _ = p₀≫(p₁≫X.d i j) := Category.assoc _ _ _
    _ = p₀≫(X.d a b≫q₁) := congrArg (fun r => p₀≫r) hd
    _ = (p₀≫X.d a b)≫q₁ := (Category.assoc _ _ _).symm
    _ = (projectiveAdjoint d (projectiveAdjoint d (X.d a b))≫q₀)≫q₁ :=
      congrArg (fun q => q≫q₁) (projectiveAdjoint_involutive_transport d (X.d a b)).symm
    _ = _ := Category.assoc _ _ _

def projectiveDoubleDualIso (n : ℤ) (X : ProjectiveChain (C := C)) :
    projectiveDualChain d n (projectiveDualChain d n X) ≅ X :=
  HomologicalComplex.Hom.isoOfComponents (projectiveDoubleDualComponent d n X)
    (projectiveDoubleDualComponent_comm d n X)

set_option backward.isDefEq.respectTransparency false in
theorem projectiveAdjoint_pairingTranspose {P Q : Karoubi C} (f : projectiveDualObj d P ⟶ Q) :
    projectiveAdjoint d f ≫ eqToHom (projectiveDualObj_dual d P)=pairingTranspose d f := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f,Karoubi.eqToHom_f]
  change d.adj P.X Q.X f.f ≫ d.adj P.X P.X (d.adj P.X P.X P.p) ≫ (𝟙 P.X) =
    d.adj P.X Q.X f.f
  rw [d.adj_adj,Category.comp_id]
  exact Karoubi.comp_p (pairingTranspose d f)

theorem pairingChainMap_symmetricTranspose (X : ProjectiveChain (C := C)) (n : ℤ)
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0)
    (h : gradedTranspose d X n p=p) :
    projectiveDualChainMap d n (pairingChainMap d X n p hp) ≫ (projectiveDoubleDualIso d n X).hom =
      pairingChainMap d X n p hp := by
  apply HomologicalComplex.Hom.ext
  funext i
  let a := n-(n-i)
  have ha : a=i := by dsimp [a]; omega
  let q : GradingIndex n := ⟨(n-i,i),by dsimp; omega⟩
  have hq := congrFun h q
  change orientationSign ((n-i)*i) • pairingTranspose d
    (p ⟨(i,n-i),by dsimp; omega⟩)=p q at hq
  change (projectiveAdjoint d (p ⟨(a,n-i),by dsimp [a]; omega⟩)) ≫
    (eqToHom (doubleDualObjectEq d n i X) ≫ (orientationSign (i*(n-i)) • 𝟙 _))=p q
  rw [comp_zsmul,Category.comp_id,mul_comm i (n-i)]
  have ht : projectiveAdjoint d (p ⟨(a,n-i),by dsimp [a]; omega⟩) ≫
      eqToHom (doubleDualObjectEq d n i X)=pairingTranspose d (p ⟨(i,n-i),by dsimp; omega⟩) := by
    let eq := (projectiveDualObj_dual d (X.X a)).trans (congrArg X.X ha)
    have he : doubleDualObjectEq d n i X=eq := Subsingleton.elim _ _
    rw [he]
    dsimp only [eq]
    have hb : eqToHom ((projectiveDualObj_dual d (X.X a)).trans (congrArg X.X ha)) =
        eqToHom (projectiveDualObj_dual d (X.X a)) ≫ eqToHom (congrArg X.X ha) :=
      (eqToHom_trans _ _).symm
    rw [hb,←Category.assoc]
    rw [projectiveAdjoint_pairingTranspose d (p ⟨(a,n-i),by dsimp [a]; omega⟩)]
    have hcast : ∀ a' (ha' : a'=i) (hn : a'+(n-i)=n),
        pairingTranspose d (p ⟨(a',n-i),hn⟩) ≫ eqToHom (congrArg X.X ha') =
          pairingTranspose d (p ⟨(i,n-i),by dsimp; omega⟩) := by
      intro a' ha' hn
      subst a'
      simp
    exact hcast _ ha _
  rw [comp_zsmul,ht]
  exact hq

theorem symmetricPairing_section_inverse {X : ProjectiveChain (C:=C)} {n : ℤ}
    (p : GradedPairing d X n) (hp : pairingBoundary d X n p=0) (hs : gradedTranspose d X n p=p)
    (s : X ⟶ projectiveDualChain d n X)
    (h : Homotopy (s ≫ pairingChainMap d X n p hp) (𝟙 X)) :
    Nonempty (Homotopy (pairingChainMap d X n p hp ≫ s) (𝟙 _)) := by
  let F := pairingChainMap d X n p hp
  let D := projectiveDualChain d n X
  let E := projectiveDoubleDualIso d n X
  let t : X ⟶ D := E.inv ≫ projectiveDualChainMap d n s
  have hd := projectiveDualChainHomotopy d n h
  rw [projectiveDualChainMap_comp,projectiveDualChainMap_id] at hd
  have he : projectiveDualChainMap d n F ≫ E.hom=F := pairingChainMap_symmetricTranspose d X n p hp hs
  have he' : projectiveDualChainMap d n F=F ≫ E.inv := by
    have hh := congrArg (fun k => k ≫ E.inv) he
    simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using hh
  have hleft : Homotopy (F ≫ t) (𝟙 D) := by
    change Homotopy (F ≫ E.inv ≫ projectiveDualChainMap d n s) (𝟙 D)
    rw [←Category.assoc,←he']
    exact hd
  have hst : Homotopy s t := by
    let h₁ := hleft.compLeft s
    let h₂ := h.compRight t
    rw [Category.comp_id] at h₁
    rw [Category.id_comp,Category.assoc] at h₂
    exact h₁.symm.trans h₂
  exact ⟨(hst.compLeft F).trans hleft⟩

end Novikov.AdditiveAdjoint
