module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_zero.point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_zero.transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api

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

/- Morphisms of a total category are read through its category instance, as in the general
lemmas. -/
attribute [-instance] Pseudofunctor.CoGrothendieck.categoryStruct

/-- Composition read through the category instance. -/
local infixr:80 " ≫ᶜ " => @CategoryStruct.comp _ Category.toCategoryStruct _ _ _

theorem normalPostZeta {Base : Scheme.{0}}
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
    {γ : map (scalarZeroSection L) ⋙ map (totalStackMorphism G.toStrongTrans) ≅
      map (scalarZeroSection L')}
    (hγ : γ = eqToIso (map_comp_eq (scalarZeroSection L)
        (totalStackMorphism G.toStrongTrans)).symm ≪≫
      coGrothendieckMapIso (totalStackScalarFunctoriality L L' G k).val.2)
    {ϖ : map (totalStackProj Pic) ≅
      map (totalStackMorphism G.toStrongTrans) ⋙ map (totalStackProj Pic')}
    (hϖ : ϖ = eqToIso (normalPostBaseSquare (Base := Base) G.toStrongTrans).symm)
    (z : (totalStack Pic).CoGrothendieck) :
    Eq (α := @Quiver.Hom (totalStack Pic').CoGrothendieck Category.toCategoryStruct.toQuiver _ _)
      ((map (totalStackMorphism G.toStrongTrans)).map (scalarZeta L z) ≫ᶜ
      γ.hom.app ((map (totalStackProj Pic)).obj z) ≫ᶜ
      (map (scalarZeroSection L')).map (ϖ.hom.app z))
      (α.hom.app ((map (scalarSection (R := RR(Base)) (P := Pic) false)).obj z) ≫ᶜ
      (map (nativeScalarAction L')).map
        (eqToIso (normalPostSectionSquare (Base := Base) G.toStrongTrans false z)).hom ≫ᶜ
      scalarZeta L' ((map (totalStackMorphism G.toStrongTrans)).obj z)) := by
  have key := mapSquareZero_fibre (nativeScalarAction L) (totalStackMorphism G.toStrongTrans)
    (scalarDomainMorphism (R := RR(Base)) G.toStrongTrans) (nativeScalarAction L') hα
    (totalStackScalarFunctoriality_fst L L' G k) hγ (totalStackScalarFunctoriality_snd L L' G k)
    (scalarSection (R := RR(Base)) (P := Pic) false) (totalStackProj Pic)
    (normalPostBaseSquare (Base := Base) G.toStrongTrans) hϖ
    (normalPostSectionSquare G.toStrongTrans false z)
    (f := scalarZeta L z) (t := scalarZeta L' ((map (totalStackMorphism G.toStrongTrans)).obj z))
    (f₀ := ((nativeScalarZero L).hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)
    (g₀ := ((nativeScalarZero L').hom.as.app ⟨op z.base⟩).toNatTrans.app
      (((totalStackMorphism G.toStrongTrans).app ⟨op z.base⟩).toFunctor.obj z.fiber)) 
    (normalPostZeroFibre L L' G k z) (scalarZeta_apply L z) (normalPostZeroTarget L L' G z)
  with_reducible exact key

end HodgeAtoms.Stack
