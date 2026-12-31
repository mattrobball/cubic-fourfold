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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.descendedMonoidal_braided.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.preservesBraidingOfRingedSiteDescent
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


attribute [local irreducible] nativeZariskiDerivedLift
  derived_symmetric_monoidal_tensor derived_monoidal_structure
  zariskiHasDerivedCategory zariskiLiftedCommRingSheaf
set_option backward.isDefEq.respectTransparency false

/-- The descended monoidal structure on `nativeZariskiDerivedLift T` is braided for the
canonical Koszul symmetric monoidal structures. -/
theorem descendedMonoidal_braided (T : Scheme.{0}) :
    ∀ X Y, @PreservesBraidingAt (DerivedCategory.{1} T.Modules)
      (DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} T).1)))
      _ _ (schemeDerivedMonoidal T)
      (derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0,1} T).1)
      (schemeDerivedSymmetric T).toBraidedCategory
      (derived_symmetric_monoidal_tensor (zariskiLiftedCommRingSheaf.{0,1} T).1).toBraidedCategory
      (nativeZariskiDerivedLift T)
      (NativeZariskiLiftAssembly.descendedMonoidal T) X Y := by
  letI : HasDerivedCategory.{1} (SheafOfModules.{0} (ringCatSheaf T.sheaf)) :=
    HasDerivedCategory.standard _
  letI : MonoidalCategory (CochainComplex T.Modules ℤ) :=
    (SchemeFlatCochain.sourceData T.sheaf).monoidal
  letI : SymmetricCategory (CochainComplex T.Modules ℤ) :=
    TauCeti.koszulSymmetricCategory T.Modules
  letI : (NativeZariskiLiftAssembly.FlatKFlat T).IsMonoidal :=
    flat_kflat_monoidal_closure T.sheaf
  have p := @preservesBraidingOfRingedSiteDescent
    (NativeZariskiLiftAssembly.FlatKFlat T).FullSubcategory (DerivedCategory.{1} T.Modules)
    _ _ (ObjectProperty.fullMonoidalSubcategory (NativeZariskiLiftAssembly.FlatKFlat T))
    (schemeDerivedMonoidal T)
    (ObjectProperty.fullBraidedSubcategory (NativeZariskiLiftAssembly.FlatKFlat T))
    (schemeDerivedSymmetric T).toBraidedCategory
    (NativeZariskiLiftAssembly.sourceQ T) (NativeZariskiLiftAssembly.sourceW T)
    (NativeZariskiLiftAssembly.sourceQ_isLocalization T)
    (SchemeFlatCochain.quotientMonoidal.{0,1} T.sheaf)
    _ _ _ _ _ _ _ (zariskiLiftedCommRingSheaf.{0, 1} T).1 (zariskiHasDerivedCategory T)
    (nativeZariskiDerivedLift T) (NativeZariskiLiftAssembly.liftOnFlat T)
    (NativeZariskiLiftAssembly.liftOnFlat_monoidal T)
    (NativeZariskiLiftAssembly.liftOnFlat_lifting T)
    (NativeZariskiLiftAssembly.descendedMonoidal T)
  have f := p (descendedMonoidal_μ_quotient T)
  have g := f (ringedSiteQuotient_preservesBraiding.{0,1} T.sheaf)
  have lift := liftOnFlat_preservesBraiding T
  have result := g lift
  with_reducible exact result

end HodgeAtoms
