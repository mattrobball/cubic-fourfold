module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.braidingOfTensorComparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.liftOnFlat_braided
public import TauCeti.Algebra.Homology.Monoidal.Braiding

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.liftOnFlat_braided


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
theorem liftOnFlat_preservesBraiding (T : Scheme.{0}) :
    let R := (zariskiLiftedCommRingSheaf.{0,1} T).1
    let Mz := SheafOfModules.{1} (ringCatSheaf R)
    letI : MonoidalCategory (CochainComplex T.Modules ℤ) := (SchemeFlatCochain.sourceData T.sheaf).monoidal
    letI : SymmetricCategory (CochainComplex T.Modules ℤ) := TauCeti.koszulSymmetricCategory T.Modules
    letI : HasCoproducts.{0} Mz := inferInstance
    letI : MonoidalCategory (CochainComplex Mz ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    letI : SymmetricCategory (CochainComplex Mz ℤ) := TauCeti.koszulSymmetricCategory Mz
    letI : (FlatKFlat T).IsMonoidal := flat_kflat_monoidal_closure T.sheaf
    letI : (FlatKFlatZ T).IsMonoidal := flat_kflat_monoidal_closure R
    ∀ X Y, PreservesBraidingAt (liftOnFlat T) (liftOnFlat_monoidal T) X Y := by
  exact (liftOnFlat_braided T).braided

end HodgeAtoms
