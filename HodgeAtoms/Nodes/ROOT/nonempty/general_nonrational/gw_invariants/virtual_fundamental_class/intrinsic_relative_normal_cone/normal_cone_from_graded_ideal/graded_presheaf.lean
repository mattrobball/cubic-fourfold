module
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

open AlgebraicGeometry CategoryTheory Limits Polynomial

section
variable {P : Scheme.{u}}

/-- The presheaf `W ↦ gr_{I(W)}(𝒪_P(W))` on the poset of all affine opens of `P`.
For every inclusion `V ⊆ W`, its restriction map is induced by restriction of sections and
the equality `I(W) · 𝒪_P(V) = I(V)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.graded_presheaf"]
noncomputable def gradedPresheaf (I : P.IdealSheafData) :
    (CategoryTheory.InducedCategory P.Opens
      (fun W : P.affineOpens => (W : P.Opens)))ᵒᵖ ⥤ CommRingCat.{u} where
  obj W := CommRingCat.of (I.ideal ⟨W.unop.1, W.unop.2⟩).AssociatedGraded
  map {W V} f := CommRingCat.ofHom (Ideal.AssociatedGraded.map
    (P.presheaf.map (homOfLE f.unop.hom.down.down).op).hom
    (Ideal.map_le_iff_le_comap.1
      (le_of_eq (I.map_ideal (U := V.unop) (V := W.unop) f.unop.hom.down.down))))
  map_id W := by
    have key : ∀ {B : Type u} [CommRing B] (J : Ideal B) (φ : B →+* B) (hφ : ∀ x, φ x = x)
        (h : J ≤ J.comap φ),
        CommRingCat.ofHom (Ideal.AssociatedGraded.map φ h) = 𝟙 (CommRingCat.of J.AssociatedGraded) := by
      intro B _ J φ hφ h
      obtain rfl : φ = RingHom.id B := RingHom.ext hφ
      refine CommRingCat.hom_ext ?_
      exact Ideal.AssociatedGraded.map_id _
    exact key (I.ideal ⟨W.unop.1, W.unop.2⟩)
      (P.presheaf.map (𝟙 (inducedFunctor
        (fun U : P.affineOpens => (U : P.Opens))).obj W.unop).op).hom
      (fun x => by simp) _
  map_comp f g := by
    have key : ∀ {B B' B'' : Type u} [CommRing B] [CommRing B'] [CommRing B'']
        {J : Ideal B} {J' : Ideal B'} {J'' : Ideal B''} (φ : B →+* B') (ψ : B' →+* B'')
        (χ : B →+* B'') (hχ : ∀ x, χ x = ψ (φ x))
        (h₁ : J ≤ J'.comap φ) (h₂ : J' ≤ J''.comap ψ) (h₃ : J ≤ J''.comap χ),
        CommRingCat.ofHom (Ideal.AssociatedGraded.map χ h₃) =
          (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ h₁) :
            CommRingCat.of J.AssociatedGraded ⟶ CommRingCat.of J'.AssociatedGraded) ≫
          (CommRingCat.ofHom (Ideal.AssociatedGraded.map ψ h₂) :
            CommRingCat.of J'.AssociatedGraded ⟶ CommRingCat.of J''.AssociatedGraded) := by
      intro B B' B'' _ _ _ J J' J'' φ ψ χ hχ h₁ h₂ h₃
      obtain rfl : χ = ψ.comp φ := RingHom.ext hχ
      refine CommRingCat.hom_ext ?_
      exact (Ideal.AssociatedGraded.map_comp _ _ _ _ _).symm
    exact key (P.presheaf.map (homOfLE f.unop.hom.down.down).op).hom
      (P.presheaf.map (homOfLE g.unop.hom.down.down).op).hom
      (P.presheaf.map (homOfLE (f ≫ g).unop.hom.down.down).op).hom
      (by
        intro x
        have hfg : (homOfLE f.unop.hom.down.down).op ≫
            (homOfLE g.unop.hom.down.down).op =
              (homOfLE (f ≫ g).unop.hom.down.down).op := by
          apply Subsingleton.elim
        rw [← hfg]
        simp only [Functor.map_comp]
        rfl) _ _ _


end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
