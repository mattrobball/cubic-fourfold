module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u w


/-- Derived tensor with a fixed complex of sheaves of modules has a right adjoint,
the derived internal Hom out of that complex. -/
@[blueprint "derived_sheaf_monoidal_closed"]
theorem derivedSheafMonoidalClosed
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    letI := derived_monoidal_structure R
    Nonempty (MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))) :=
  ⟨derivedSheafMonoidalClosedData R⟩

end HodgeAtoms
