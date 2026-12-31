module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.SchemeDerivedStructureSheafUnit
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.def.derived_structure_sheaf_pushforward_unit.api
import Mathlib.CategoryTheory.MorphismProperty.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_unit_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_scheme_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_unit_cover

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- A scheme-level structure-sheaf computation on one étale cover suffices
for the derived unit with all shifted vector bundle coefficients. -/
theorem contractionUnit_single_isIso_of_schemeCover
    {X S : StackInGroupoids.{0}} {W Z : Scheme.{0}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom (schemeStack W) S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hW : IsDeligneMumford (schemeStack W)) (hZ : IsDeligneMumford (schemeStack Z))
    (hP : IsDeligneMumford (twoFibreProductStack f a))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (r : Z ⟶ W) [QuasiCompact r] [QuasiSeparated r]
    (e : Bicategory.Equivalence (schemeStack Z).toSchPseudofunctor
      (twoFibreProductStack f a).toSchPseudofunctor)
    (cell : e.hom ≫ TauCeti.Stack.twoFiberProduct.snd f a ≅ schemeStackMap r)
    (hr : IsIso (Scheme.Modules.derivedStructureSheafUnit r))
    (V : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) V) (n : ℤ) :
    IsIso ((derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj.unit.app
        ((DerivedCategory.singleFunctor _ n).obj V)) := by
  refine contractionUnit_single_isIso f hX hS V hV n ?_
  let O := (DerivedCategory.singleFunctor _ 0).obj
    (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
  refine contractionUnit_isIso_of_etaleCover f a hX hS hW hP hf ha hs O ?_
  let p : StackInGroupoids.Hom (twoFibreProductStack f a) (schemeStack W) :=
    TauCeti.Stack.twoFiberProduct.snd f a
  let adj := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism p hW hP)).derivedAdj
  have := etaleStructureSheafPullback_isIso a hS hW
  exact (NatTrans.isIso_app_iff_of_iso adj.unit
    (asIso (etaleStructureSheafPullback a hS hW))).mpr
      (contractionUnit_isIso_of_schemeChart p r hP hW hZ e cell hr)

end HodgeAtoms.Stack
