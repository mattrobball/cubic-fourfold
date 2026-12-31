module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.SchemeDerivedStructureSheafUnit.etale.unit
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_is_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_structure_unit.api
import StacksFrontier.Homology.AdjunctionSquareDescent
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- On a scheme chart of the target, transport the unit test across an
equivalence of the source over the chart with a scheme contraction. -/
theorem contractionUnit_isIso_of_schemeChart
    {P : StackInGroupoids.{0}} {Z W : Scheme.{0}}
    (p : P.toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor)
    (r : Z ⟶ W) [QuasiCompact r] [QuasiSeparated r]
    (hP : IsDeligneMumford P) (hW : IsDeligneMumford (schemeStack W))
    (hZ : IsDeligneMumford (schemeStack Z))
    (e : Bicategory.Equivalence (schemeStack Z).toSchPseudofunctor P.toSchPseudofunctor)
    (cell : e.hom ≫ p ≅ schemeStackMap r)
    (hr : IsIso (Scheme.Modules.derivedStructureSheafUnit r)) :
    IsIso ((derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism p hW hP)).derivedAdj.unit.app
      ((DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit
        (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor))))) := by
  let A := (DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit
    (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))
  let ap := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism p hW hP)).derivedAdj
  let ar := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism (schemeStackMap r) hW hZ)).derivedAdj
  let F := dmStackDerivedPullback e.hom hP hZ
  have hF : F.IsEquivalence :=
    dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence e hP hZ
  let ae := F.asEquivalence.toAdjunction
  let cmp := dmEtaleDerivedTriangleComparison p e.hom (schemeStackMap r) cell hP hW hZ
  let eqR := Adjunction.rightAdjointUniq ((ap.comp ae).ofNatIsoLeft cmp) ar
  have hr' : IsIso (ar.unit.app A) :=
    isIso_unit_of_derivedStructureSheafPushforwardUnit (schemeStackMap r) hZ hW
      (isIso_derivedStructureSheafPushforwardUnit_schemeStackMap r hZ hW hr)
  have hu := (Stacks.CategoryTheory.Adjunction.isIso_unit_app_iff_of_iso
    (ap.comp ae) ar eqR A).mpr hr'
  exact SchemeEtaleZariski.isIso_unit_app_of_comp ap ae A (by infer_instance) hu

end HodgeAtoms.Stack
