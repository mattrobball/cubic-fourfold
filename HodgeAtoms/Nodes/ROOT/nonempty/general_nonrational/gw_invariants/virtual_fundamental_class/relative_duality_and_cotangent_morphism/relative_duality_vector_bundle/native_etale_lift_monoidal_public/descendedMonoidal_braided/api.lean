module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.braidingOfTensorComparisons
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedSiteQuotientBraided.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.liftOnFlat_braided.api
import StacksFrontier.CategoryTheory.Localization.Monoidal.FunctorBraided

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.preservesBraidingOfTensoratorDescent
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory
attribute [local instance] TauCeti.SheafOfModules.symmetricCategory

attribute [local instance] TauCeti.SheafOfModules.monoidalClosed
open NativeZariskiLiftAssembly

theorem descendedMonoidal_μ_quotient (T : Scheme.{0}) (X Y : (FlatKFlat T).FullSubcategory) :
    letI := zariskiHasDerivedCategory T
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
      derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    let R := (zariskiLiftedCommRingSheaf.{0,1} T).1
    let Mz := SheafOfModules.{1} (ringCatSheaf R)
    letI : MonoidalCategory (CochainComplex T.Modules ℤ) := (SchemeFlatCochain.sourceData T.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex Mz ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    letI : (FlatKFlat T).IsMonoidal := flat_kflat_monoidal_closure T.sheaf
    letI : (FlatKFlatZ T).IsMonoidal := flat_kflat_monoidal_closure R
    letI : HasDerivedCategory.{1} (SheafOfModules.{0} (ringCatSheaf T.sheaf)) := HasDerivedCategory.standard _
    letI : (sourceQ T).Monoidal := SchemeFlatCochain.quotientMonoidal T.sheaf
    letI : (targetQ T).Monoidal := SchemeFlatCochain.quotientMonoidal R
    letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
    letI : (nativeZariskiDerivedLift T).Monoidal := descendedMonoidal T
    Functor.LaxMonoidal.μ (nativeZariskiDerivedLift T)
        ((sourceQ T).obj X) ((sourceQ T).obj Y) =
      ((Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).hom.app X ⊗ₘ
        (Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).hom.app Y) ≫
        Functor.LaxMonoidal.μ (liftOnFlat T ⋙ targetQ T) X Y ≫
        (Localization.Lifting.iso (sourceQ T) (sourceW T)
          (liftOnFlat T ⋙ targetQ T) (nativeZariskiDerivedLift T)).inv.app (X ⊗ Y) ≫
        (nativeZariskiDerivedLift T).map (Functor.OplaxMonoidal.δ (sourceQ T) X Y) := by
  exact descendedMonoidal_μ T X Y

end HodgeAtoms
