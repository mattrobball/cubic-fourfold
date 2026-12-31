module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.normal_small_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalSmallPointed.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem normalModuleActionOfTotal_sectionData {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    (trunc : Arrow (SheafOfModules.{1} (ringCatSheaf site.structureSheafAsSmall.{0,1,1}))) :
  let Xover := StackOver.ofSlice F hF hStk
  let X := Xover.X
  let O := site.structureSheafAsSmall.{0,1,1}
  let forgetModules := SheafOfModules.toSheaf (ringCatSheaf O)
  let additiveTrunc := forgetModules.mapArrow.obj trunc
  let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
  let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
  letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  let Q := abelianQuotientStack J additiveTrunc.left additiveTrunc.right additiveTrunc.hom
  let e := cotangentBigFlatSiteEquivalence F
  let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse
  let P := e.functor.op.toPseudofunctor.comp Q
  ∀ (N : StackInGroupoids.{0}) (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    (h : m.functor ⋙ map (totalStackProj P) = map π ⋙ E)
    (R : (N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck) → Prop),
    R m →
  let M := (moduleQuotient_linearPicard O trunc.hom).choose
  let L := (linearPicard_siteEquivalence e
    (cotangentBigFlatSiteEquivalence_inducedTopology F site)
    ⟨_, cotangentBigFlatSiteEquivalence_isSheaf F⟩ O
    (cotangentBigFlatSiteEquivalence_ringIso F site) Q M).choose
  NormalSectionData (normalModuleActionOfTotal F hF hStk site trunc N π m h) L E R := by
  intro Xover X O forgetModules additiveTrunc J Fbig Q e E P N π m h R hr M L
  have : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have : E.IsEquivalence := Functor.isEquivalence_trans
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}) e.inverse
  exact normalSmallPointed_sectionData (X := X) (N := N) (π := π) (b := Xover.toBase) (F := Fbig)
    (P := P) (L := L) (E := E) (m := m) (h := h)
    (hE := Functor.FullyFaithful.ofFullyFaithful E)
    (ht := sliceExtensionTotalComparison_overTests F) R hr


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem normalModuleActionOfTotal_projected {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    (trunc : Arrow (SheafOfModules.{1} (ringCatSheaf site.structureSheafAsSmall.{0,1,1}))) :
  let Xover := StackOver.ofSlice F hF hStk
  let X := Xover.X
  let O := site.structureSheafAsSmall.{0,1,1}
  let forgetModules := SheafOfModules.toSheaf (ringCatSheaf O)
  let additiveTrunc := forgetModules.mapArrow.obj trunc
  let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
  let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
  letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  let Q := abelianQuotientStack J additiveTrunc.left additiveTrunc.right additiveTrunc.hom
  let e := cotangentBigFlatSiteEquivalence F
  let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse
  let P := e.functor.op.toPseudofunctor.comp Q
  ∀ (N : StackInGroupoids.{0}) (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    (h : m.functor ⋙ map (totalStackProj P) = map π ⋙ E),
  let M := (moduleQuotient_linearPicard O trunc.hom).choose
  let L := (linearPicard_siteEquivalence e
    (cotangentBigFlatSiteEquivalence_inducedTopology F site)
    ⟨_, cotangentBigFlatSiteEquivalence_isSheaf F⟩ O
    (cotangentBigFlatSiteEquivalence_ringIso F site) Q M).choose
  NormalProjectedSections π Xover.toBase L E m h (normalModuleActionOfTotal F hF hStk site trunc N π m h) := by
  intro Xover X O forgetModules additiveTrunc J Fbig Q e E P N π m h M L
  have : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have : E.IsEquivalence := Functor.isEquivalence_trans
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}) e.inverse
  exact normalSmallPointed_projected (X := X) (N := N) (π := π) (b := Xover.toBase) (F := Fbig)
    (P := P) (L := L) (E := E) (m := m) (h := h)
    (hE := Functor.FullyFaithful.ofFullyFaithful E)
    (ht := sliceExtensionTotalComparison_overTests F)

end CotangentLocal
end HodgeAtoms.Stack
