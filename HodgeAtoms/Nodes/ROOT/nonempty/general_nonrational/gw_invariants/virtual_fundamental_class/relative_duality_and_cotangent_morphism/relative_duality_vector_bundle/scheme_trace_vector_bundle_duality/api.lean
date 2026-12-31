module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPushforwardBaseChange)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- The canonical nodal trace gives vector bundle duality on a prestable family of quasi-compact quasi-separated schemes over an arbitrary base. -/
theorem nodalBundleTraceIso
    {S C : Scheme.{0}}
    (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasRightDerivedPushforward f).choose
    letI : MonoidalClosed (DerivedCategory S.Modules) :=
      derivedSheafMonoidalClosedData S.sheaf
    letI : MonoidalClosed (DerivedCategory C.Modules) :=
      derivedSheafMonoidalClosedData C.sheaf
    let trFam := schemeNodalTraceBaseChange.choose
    let tr := trFam f
    let δ := schemeTraceVectorBundleDualityMorphism f V ω tr
    IsIso δ :=
  schemeTraceVectorBundleDualityIsIso_of_bijective f V hV _
    (fun K hK =>
      (schemeNodalTraceBaseChange.choose_spec.choose_spec.2.1 f).2.2.2.1 K hK)


end HodgeAtoms
