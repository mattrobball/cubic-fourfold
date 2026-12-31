module
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Two first order points in étale charts that project to one vector
of the common family lift simultaneously to their pointed refinement. -/
theorem bigJFixed_overlap_lift {T U X X₁ X₂ D₂ S S₁ : Scheme.{0}} [IsAffine U]
    (i : T ⟶ U) [TauCeti.AlgebraicGeometry.IsFirstOrderThickening i]
    (l : X ⟶ X₁) (m : X ⟶ X₂) (k : X₂ ⟶ D₂) (f : S ⟶ S₁) [Etale l] [Etale k] [Etale f]
    (σ : T ⟶ X) (a : U ⟶ X₁) (b : U ⟶ X₂) (u : U ⟶ S) (r : X ⟶ S)
    (ha : i ≫ a = σ ≫ l) (hb : i ≫ b = σ ≫ m) (hu : i ≫ u = σ ≫ r)
    {Z Z₁ Z₂ : Schemeᵒᵖ ⥤ Type} (G : yoneda.obj X ⟶ Z)
    (g : Z ⟶ yoneda.obj S) (hg : G ≫ g = yoneda.map r)
    (P : Z ⟶ Z₁) (Q : Z ⟶ Z₂) (p : Z₁ ⟶ yoneda.obj S₁)
    (hP : IsPullback P g p (yoneda.map f))
    (A : yoneda.obj X₁ ⟶ Z₁) (B : yoneda.obj D₂ ≅ Z₂)
    (hl : yoneda.map l ≫ A = G ≫ P) (hm : yoneda.map (m ≫ k) ≫ B.hom = G ≫ Q)
    (z : yoneda.obj U ⟶ Z) (hz : z ≫ g = yoneda.map u)
    (h₁ : yoneda.map a ≫ A = z ≫ P) (h₂ : yoneda.map (b ≫ k) ≫ B.hom = z ≫ Q) :
    ∃ w : U ⟶ X, i ≫ w = σ ∧ w ≫ l = a ∧ w ≫ m = b := by
  have ext {Y W : Scheme.{0}} (e : Y ⟶ W) [Etale e] (x y : U ⟶ Y)
      (h : i ≫ x = i ≫ y) (h' : x ≫ e = y ≫ e) : x = y := by
    let _ := TauCeti.AlgebraicGeometry.FormallyEtale.of_etale e
    have H := TauCeti.AlgebraicGeometry.FormallyEtale.existsUnique_lift
      (f := e) i (i ≫ x) (y ≫ e) (by rw [Category.assoc,h'])
    exact H.unique ⟨rfl,h'⟩ ⟨h.symm,rfl⟩
  let _ := TauCeti.AlgebraicGeometry.FormallyEtale.of_etale l
  obtain ⟨w,⟨hi,hw⟩,-⟩ := TauCeti.AlgebraicGeometry.FormallyEtale.existsUnique_lift
    (f := l) i σ a ha.symm
  have he : (yoneda.map w ≫ G) ≫ P = z ≫ P := by
    rw [Category.assoc, ← hl, ← Category.assoc, ← yoneda.map_comp, hw, h₁]
  have hr : w ≫ r = u := by
    apply ext f
    · rw [← Category.assoc,hi,hu]
    · apply yoneda.map_injective
      rw [yoneda.map_comp,yoneda.map_comp,yoneda.map_comp,← hg,← hz,
        ← Category.assoc, Category.assoc _ g,← hP.w,← Category.assoc,he,Category.assoc,hP.w,Category.assoc]
  have H : yoneda.map w ≫ G = z := hP.hom_ext he
    (by rw [Category.assoc,hg,← yoneda.map_comp,hr,hz])
  refine ⟨w,hi,hw,ext k _ _ ?_ ?_⟩
  · rw [← Category.assoc,hi,hb]
  · apply yoneda.map_injective
    apply (cancel_mono B.hom).mp
    rw [Category.assoc,yoneda.map_comp w,Category.assoc,hm,← Category.assoc,H,h₂]
end HodgeAtoms
