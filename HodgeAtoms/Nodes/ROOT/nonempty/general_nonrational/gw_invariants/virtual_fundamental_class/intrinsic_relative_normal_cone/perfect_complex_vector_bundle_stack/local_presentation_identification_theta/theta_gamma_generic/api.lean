module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- The inverse of the isomorphism of arrows attached to a square is given by the two sides. -/
theorem arrowIsoOfIsoSquare_inv {C : Type*} [Category* C] {X X' Y Y' : C}
    (u : X ⟶ X') (w : Y ⟶ Y') (a : X ≅ Y) (b : X' ≅ Y') (h : u ≫ b.hom = a.hom ≫ w) :
    (arrowIsoOfIsoSquare u w a b h).inv.left = a.hom ∧
      (arrowIsoOfIsoSquare u w a b h).inv.right = b.hom :=
  ⟨by rfl, by rfl⟩

/-- The two components of the identification of arrows given by a counit are the values of the
counit, after rewriting `G` as `P` followed by `Q`. -/
theorem arrowIsoOfCounit_hom {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {G : A ⥤ C} {P : A ⥤ B} {Q : B ⥤ C} {L : C ⥤ B} (h : G = P ⋙ Q) (ε : Q ⋙ L ⟶ 𝟭 B)
    (a : Arrow A) (hl : IsIso (ε.app (P.obj a.left))) (hr : IsIso (ε.app (P.obj a.right))) :
    (arrowIsoOfCounit h ε a hl hr).hom.left =
        L.map (eqToHom (Functor.congr_obj h a.left)) ≫ ε.app (P.obj a.left) ∧
      (arrowIsoOfCounit h ε a hl hr).hom.right =
        L.map (eqToHom (Functor.congr_obj h a.right)) ≫ ε.app (P.obj a.right) := by
  subst h
  constructor
  · rw [eqToHom_refl, L.map_id]
    exact (Category.id_comp _).symm
  · rw [eqToHom_refl, L.map_id]
    exact (Category.id_comp _).symm

/-- The transposition of the differential of a two-term complex is given by the canonical
identifications of the two terms. -/
theorem transposeDoubleArrowIso_hom {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroObject A] (D : Aᵒᵖ ⥤ B) (a : Arrow A) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
    (transposeDoubleArrowIso D a).hom.left =
        D.map (HomologicalComplex.doubleXIso₁ a.hom h (by decide)).inv.op ∧
      (transposeDoubleArrowIso D a).hom.right =
        D.map (HomologicalComplex.doubleXIso₀ a.hom h).inv.op :=
  ⟨by rfl, by rfl⟩

universe u in
/-- The signed dual of the two-term complex of an arrow is computed by the two-term
identification followed by the transposition of the differential. -/
theorem sheafCochainDualArrowIso_def
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (a : Arrow (SheafOfModules.{u} (ringCatSheaf R)))
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).X i)) :
    sheafCochainDualArrowIso R a hP =
      sheafCochainDualTwoTermIso R _ hP ≪≫
        (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).mapIso
          (transposeDoubleArrowIso
            ((MonoidalClosed.internalHom.flip).obj (SheafOfModules.unit (ringCatSheaf R))) a) := by
  rfl

end HodgeAtoms
