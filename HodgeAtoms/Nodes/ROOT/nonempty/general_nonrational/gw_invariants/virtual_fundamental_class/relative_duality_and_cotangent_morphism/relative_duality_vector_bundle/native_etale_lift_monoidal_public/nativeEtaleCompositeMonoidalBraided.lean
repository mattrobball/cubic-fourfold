module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeEtaleCompositeMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.braidingOfTensorComparisons
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiDerivedLift_braided

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

attribute [local irreducible] nativeZariskiDerivedLift
  derived_symmetric_monoidal_tensor derived_monoidal_structure
  zariskiHasDerivedCategory zariskiLiftedCommRingSheaf
set_option backward.isDefEq.respectTransparency false



/-- The braided monoidal structure on the composite native-to-étale derived lift `J[T]`
attached to a canonical monoidal structure. -/
theorem nativeEtaleCompositeMonoidalBraided (T : Scheme.{0})
    (m : NativeZariskiLiftMonoidal T)
    (hCanon : IsCanonicalNativeZariskiLiftMonoidal T m) :
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : SymmetricCategory (DerivedCategory T.Modules) :=
      schemeDerivedSymmetric T
    letI : MonoidalCategory (DerivedCategory.{1} (HodgeAtoms.Stack.DifferentialStackModules (schemeStack T))) := derived_monoidal_structure
      (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack T)))
    letI : SymmetricCategory (DerivedCategory.{1} (HodgeAtoms.Stack.DifferentialStackModules (schemeStack T))) :=
      derived_symmetric_monoidal_tensor
        (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack T)))
    let J := nativeZariskiDerivedLift T ⋙
      ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)
    ∀ X Y, PreservesBraidingAt J (nativeEtaleCompositeMonoidal T m) X Y := by
  letI := zariskiHasDerivedCategory T
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : SymmetricCategory (DerivedCategory T.Modules) :=
    schemeDerivedSymmetric T
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0,1} T).1
  letI : SymmetricCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} T).1))) :=
    derived_symmetric_monoidal_tensor (zariskiLiftedCommRingSheaf.{0,1} T).1
  letI : MonoidalCategory (DerivedCategory.{1} (HodgeAtoms.Stack.DifferentialStackModules (schemeStack T))) := derived_monoidal_structure
    (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack T)))
  letI : SymmetricCategory (DerivedCategory.{1} (HodgeAtoms.Stack.DifferentialStackModules (schemeStack T))) :=
    derived_symmetric_monoidal_tensor
      (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack T)))
  letI : (nativeZariskiDerivedLift T).Braided :=
    { toMonoidal := m, braided := nativeZariskiDerivedLift_braided T m hCanon }
  letI : (ringedToposTotalLeftPullback _ _
      (etaleZariskiRingedToposMorphism T)).Braided :=
    pullback_symmetric_monoidal _ _ (etaleZariskiRingedToposMorphism T)
  have result := (inferInstance : (nativeZariskiDerivedLift T ⋙
    ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)).Braided).braided
  exact result

end HodgeAtoms
