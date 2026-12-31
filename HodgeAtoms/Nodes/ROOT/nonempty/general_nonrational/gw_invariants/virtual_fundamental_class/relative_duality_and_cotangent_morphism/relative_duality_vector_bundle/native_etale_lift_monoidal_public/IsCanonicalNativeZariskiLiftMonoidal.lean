module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeEtaleCompositeMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1









/-- Predicate normalizing a monoidal structure `m` on `nativeZariskiDerivedLift T` so that
its tensor and unit components on flat-term K-flat resolutions agree with the canonical
coefficient-lift tensor and unit comparisons, and so that the composite
`nativeEtaleCompositeMonoidal T m` has unit agreeing with `nativeEtaleStructureSheaf T`. -/
def IsCanonicalNativeZariskiLiftMonoidal (T : Scheme.{0})
    (m : NativeZariskiLiftMonoidal T) : Prop :=
  IsCanonicalNativeZariskiLiftUnit T m ∧ IsCanonicalNativeZariskiLiftTensor T m


end HodgeAtoms
