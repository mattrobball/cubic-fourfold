module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.HomotopyCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.SourceTensorData

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace SchemeFlatCochain

/-- The native cochain tensor and flat-term K-flat property over a ringed site. -/
abbrev sourceData {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) :
    SourceTensorData R :=
  let A := SheafOfModules.{u} (ringCatSheaf R)
  { monoidal := HomologicalComplex.monoidalCategory A (ComplexShape.up ℤ)
    monoidal_native := rfl
    flatKFlat := ObjectProperty.inverseImage
      (fun K : HomotopyCategory A (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat K.as ∧ ∀ n, Flat R (K.as.X n))
      (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    flatKFlat_exact := rfl }





end SchemeFlatCochain


end HodgeAtoms
