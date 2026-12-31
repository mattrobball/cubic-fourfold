module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_projections
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_beta.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_square

/-! The section, unit and projection squares of a scalar compatible Picard morphism, in the form
used by the general postcomposition of clauses. -/

public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map_comp_eq)

set_option quotPrecheck false in
local notation "RR(" B ")" => (commRingSheafUniverseLift.{1, 0, 0, 1}
  (AlgebraicGeometry.Scheme.bigStructureSheaf B)).obj

section squares
variable {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}

/- Morphisms of a total category are read through its category instance, as in the general
lemmas; the second instance path costs the kernel minutes. -/
attribute [-instance] Pseudofunctor.CoGrothendieck.categoryStruct

theorem normalPostSectionSquare (G : Pic ⟶ Pic') (b : Bool) (z : (totalStack Pic).CoGrothendieck) :
    (map (scalarDomainMorphism (R := RR(Base)) G)).obj
        ((map (scalarSection (R := RR(Base)) (P := Pic) b)).obj z) =
      (map (scalarSection (R := RR(Base)) (P := Pic') b)).obj
        ((map (totalStackMorphism G)).obj z) := rfl

theorem normalPostSigma (G : Pic ⟶ Pic')
    {τ : map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
          (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic)) ⋙ map (totalStackMorphism G) ≅
      map (scalarDomainMorphism (R := RR(Base)) G) ⋙
        map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
          (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic'))}
    (hτ : τ = eqToIso (normalPostProjections (Base := Base) (Fbig := Fbig) G).2.symm)
    (b : Bool) (z : (totalStack Pic).CoGrothendieck) :
    (map (totalStackMorphism G)).map (sectionSigma (Base := Base) b z) ≫
      τ.hom.app
        ((map (scalarSection (R := RR(Base)) (P := Pic) b)).obj z) ≫
      (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
        (scalarProdSnd (RR(Base)) Fbig) (totalStackProj Pic'))).map (eqToIso (normalPostSectionSquare (Base := Base) G b z)).hom =
      sectionSigma (Base := Base) b ((map (totalStackMorphism G)).obj z) := by
  subst hτ
  exact squareIdentity_eq _ (normalPostSectionSquare G b z) rfl (heq_of_eq (sectionSigma_apply _ _))
    (heq_of_eq (normalPostMulSigmaApp G _)) (heq_of_eq (sectionSigma_apply _ _))

theorem normalPostBaseSquare (G : Pic ⟶ Pic') :
    map (totalStackMorphism G) ⋙ map (totalStackProj Pic') = map (totalStackProj Pic) :=
  (map_comp_eq (totalStackMorphism G) (totalStackProj Pic')).symm.trans
    (congrArg map (scalarDomainMorphism_laws (R := RR(Base)) G).1)

end squares

theorem totalStackScalarFunctoriality_fst {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    (L' : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic')
    (G : PicardStackMorphism Pic Pic'
      (fun z => L.monoidal z.as.unop) (fun z => L'.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => L'.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => L'.restrictionMonoidal f))
    (k : PicardStackScalarCompatibility L L' G) :
    (totalStackScalarFunctoriality L L' G k).val.1 = totalStackEquivariance L L' G k := by
  unfold totalStackScalarFunctoriality
  rfl

theorem totalStackScalarFunctoriality_snd {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    (L' : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic')
    (G : PicardStackMorphism Pic Pic'
      (fun z => L.monoidal z.as.unop) (fun z => L'.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => L'.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => L'.restrictionMonoidal f))
    (k : PicardStackScalarCompatibility L L' G) :
    (totalStackScalarFunctoriality L L' G k).val.2 = (totalStackZeroComparison L L' G k).val := by
  unfold totalStackScalarFunctoriality
  rfl

/-- Composition read through the category instance. -/
local infixr:80 " ≫ᶜ " => @CategoryStruct.comp _ Category.toCategoryStruct _ _ _

theorem normalPostEta  {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    (L' : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic')
    (G : PicardStackMorphism Pic Pic'
      (fun z => L.monoidal z.as.unop) (fun z => L'.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => L'.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => L'.restrictionMonoidal f))
    (k : PicardStackScalarCompatibility L L' G)
    {α : map (nativeScalarAction L) ⋙ map (totalStackMorphism G.toStrongTrans) ≅
      map (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans) ⋙ map (nativeScalarAction L')}
    (hα : α = eqToIso (map_comp_eq (nativeScalarAction L) (totalStackMorphism G.toStrongTrans)).symm ≪≫
        coGrothendieckMapIso (totalStackScalarFunctoriality L L' G k).val.1 ≪≫
        eqToIso (map_comp_eq (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans)
          (nativeScalarAction L')))
    (z : (totalStack Pic).CoGrothendieck) :
    Eq (α := @Quiver.Hom (totalStack Pic').CoGrothendieck Category.toCategoryStruct.toQuiver _ _)
      ((map (totalStackMorphism G.toStrongTrans)).map (scalarEta L z) ≫ᶜ
      α.hom.app ((map (scalarSection (R := RR(Base)) (P := Pic) true)).obj z) ≫ᶜ
      (map (nativeScalarAction L')).map (eqToIso (normalPostSectionSquare (Base := Base) G.toStrongTrans true z)).hom)
      (scalarEta L' ((map (totalStackMorphism G.toStrongTrans)).obj z)) :=
  mapSquareUnit_eq (nativeScalarAction L) (totalStackMorphism G.toStrongTrans)
    (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans) (nativeScalarAction L') hα
    (totalStackScalarFunctoriality_fst L L' G k) (normalPostSectionSquare G.toStrongTrans true z)
    (heq_of_eq (normalPostUnitPoint L L' G k z))

end HodgeAtoms.Stack
