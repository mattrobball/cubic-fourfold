module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_snd.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_zero.transport.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι cartesianLift)
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map_comp_eq)

set_option quotPrecheck false in
local notation "RR(" B ")" => (commRingSheafUniverseLift.{1, 0, 0, 1}
  (AlgebraicGeometry.Scheme.bigStructureSheaf B)).obj

theorem normalPostZeroFibre {Base : Scheme.{0}}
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
    (z : (totalStack Pic).CoGrothendieck) :
    ((totalStackMorphism G.toStrongTrans).app ⟨op z.base⟩).toFunctor.map
        (((nativeScalarZero L).hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber) ≫
      ((totalStackZeroComparison L L' G k).val.hom.as.app ⟨op z.base⟩).toNatTrans.app
        (((totalStackProj Pic).app ⟨op z.base⟩).toFunctor.obj z.fiber) =
      ((totalStackEquivariance L L' G k).hom.as.app ⟨op z.base⟩).toNatTrans.app
        (((scalarSection (R := RR(Base)) (P := Pic) false).app ⟨op z.base⟩).toFunctor.obj z.fiber) ≫
      (((nativeScalarZero L').hom.as.app ⟨op z.base⟩).toNatTrans.app
      (((totalStackMorphism G.toStrongTrans).app ⟨op z.base⟩).toFunctor.obj z.fiber) :
        ((scalarDomainMorphism (R := RR(Base)) G.toStrongTrans ≫ nativeScalarAction L').app ⟨op z.base⟩).toFunctor.obj (((scalarSection (R := RR(Base)) (P := Pic) false).app ⟨op z.base⟩).toFunctor.obj z.fiber) ⟶
      ((scalarZeroSection L').app ⟨op z.base⟩).toFunctor.obj (((totalStackProj Pic).app ⟨op z.base⟩).toFunctor.obj z.fiber)) := by
  exact totalStackScalarComparison_zero L L' G k ⟨op z.base⟩ z.fiber

theorem normalPostZeroTarget {Base : Scheme.{0}}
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
    (z : (totalStack Pic).CoGrothendieck) :
    (ι (totalStack Pic') z.base).map
      (((nativeScalarZero L').hom.as.app ⟨op z.base⟩).toNatTrans.app
      (((totalStackMorphism G.toStrongTrans).app ⟨op z.base⟩).toFunctor.obj z.fiber) :
        ((scalarDomainMorphism (R := RR(Base)) G.toStrongTrans ≫ nativeScalarAction L').app ⟨op z.base⟩).toFunctor.obj (((scalarSection (R := RR(Base)) (P := Pic) false).app ⟨op z.base⟩).toFunctor.obj z.fiber) ⟶
      ((scalarZeroSection L').app ⟨op z.base⟩).toFunctor.obj (((totalStackProj Pic).app ⟨op z.base⟩).toFunctor.obj z.fiber)) ≍
      scalarZeta L' ((map (totalStackMorphism G.toStrongTrans)).obj z) := by
  refine HEq.trans ?_ (heq_of_eq (scalarZeta_apply L' _).symm)
  exact totalInclusion_map_heq (totalStack Pic') z.base (g' := ((nativeScalarZero L').hom.as.app ⟨op z.base⟩).toNatTrans.app
      (((totalStackMorphism G.toStrongTrans).app ⟨op z.base⟩).toFunctor.obj z.fiber)) rfl rfl HEq.rfl

end HodgeAtoms.Stack
