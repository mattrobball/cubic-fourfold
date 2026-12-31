module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import StacksFrontier.CategoryTheory.Monoidal.BraidedFunctorTransport
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedSiteQuotientBraided
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedSiteQuotientBraided

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.braidingOfTensorComparisons

public noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

theorem ringedSiteQuotient_preservesBraiding.{u, w}
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : HasCoproducts.{0} A := inferInstance
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    letI : SymmetricCategory (DerivedCategory A) := derived_symmetric_monoidal_tensor R
    letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
    letI : SymmetricCategory (CochainComplex A ℤ) := TauCeti.koszulSymmetricCategory A
    let S := (SchemeFlatCochain.sourceData R).flatKFlat
    letI : S.IsMonoidal := flat_kflat_monoidal_closure R
    letI : (S.ι ⋙ DerivedCategory.Q (C := A)).Monoidal := SchemeFlatCochain.quotientMonoidal R
    ∀ X Y, PreservesBraidingAt (S.ι ⋙ DerivedCategory.Q (C := A))
      (SchemeFlatCochain.quotientMonoidal R) X Y := by
  exact (ringedSiteQuotientBraided.{u,w} R).braided

end HodgeAtoms
