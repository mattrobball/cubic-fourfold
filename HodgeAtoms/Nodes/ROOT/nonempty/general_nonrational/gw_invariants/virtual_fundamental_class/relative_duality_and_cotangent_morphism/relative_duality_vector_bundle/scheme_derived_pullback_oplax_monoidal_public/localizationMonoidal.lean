module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace SchemeFlatCochain



/-- The monoidal structure on the flat-term K-flat cochain localization through the
homotopy category to the derived category of a ringed site. -/
@[instance_reducible]
def localizationMonoidal {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    letI := (sourceData R).monoidal
    letI : (sourceData R).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R
    letI := derived_monoidal_structure R
    (localizationData R).functor.Monoidal := by
  letI := (sourceData R).monoidal
  letI : (sourceData R).flatKFlat.IsMonoidal := private_decl% (flat_kflat_monoidal_closure R)
  let L := (localizationData R).functor
  let W := (localizationData R).weakEquivalences
  letI : W.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal R)
  letI : L.IsLocalization W := private_decl% (flatCochainLocalization R)
  exact (show (Localization.Monoidal.toMonoidalCategory L W (Iso.refl _)).Monoidal from
    inferInstance)



end SchemeFlatCochain


end HodgeAtoms
