module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.braidingOfTensorComparisons
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.canonical_mu_eq_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.descendedMonoidal_braided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.preservesBraidingOfEqualTensorators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly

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

/-- The canonical monoidal structure on `nativeZariskiDerivedLift T` makes it a braided
functor for the canonical Koszul symmetric monoidal structures. -/
theorem nativeZariskiDerivedLift_braided (T : Scheme.{0})
    (m : NativeZariskiLiftMonoidal T)
    (hCanon : IsCanonicalNativeZariskiLiftMonoidal T m) :
    ∀ X Y, @PreservesBraidingAt (DerivedCategory.{1} T.Modules)
      (DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} T).1)))
      _ _ (schemeDerivedMonoidal T)
      (derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0,1} T).1)
      (schemeDerivedSymmetric T).toBraidedCategory
      (derived_symmetric_monoidal_tensor (zariskiLiftedCommRingSheaf.{0,1} T).1).toBraidedCategory
      (nativeZariskiDerivedLift T)
      m X Y := by
  letI := zariskiHasDerivedCategory T
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : SymmetricCategory (DerivedCategory T.Modules) :=
    schemeDerivedSymmetric T
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : SymmetricCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))) :=
    derived_symmetric_monoidal_tensor (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI := NativeZariskiLiftAssembly.sourceQ_isLocalization T
  letI := Localization.essSurj (NativeZariskiLiftAssembly.sourceQ T)
    (NativeZariskiLiftAssembly.sourceW T)
  have result := preservesBraidingOfEqualTensorators (NativeZariskiLiftAssembly.sourceQ T)
    (nativeZariskiDerivedLift T) m (NativeZariskiLiftAssembly.descendedMonoidal T)
    (fun U V => canonical_μ_eq_descended_μ T m hCanon U.obj V.obj U.property V.property)
    (descendedMonoidal_braided T)
  with_reducible exact result

end HodgeAtoms
