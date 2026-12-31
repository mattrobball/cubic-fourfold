module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure

public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

/-- The derived tensor unit is isomorphic to the localization of the cochain tensor unit. -/
@[blueprint "derived_monoidal_tensor_unit_iso"]
theorem derivedMonoidalUnit_nonempty_iso :
    letI := derived_monoidal_structure R
    Nonempty ((𝟙_ (DerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R)))) ≅
      DerivedCategory.Q.obj
        (HomologicalComplex.tensorUnit (SheafOfModules.{u} (ringCatSheaf R)) (.up ℤ))) := by
  unfold derived_monoidal_structure
  exact ⟨(DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringCatSheaf R))).app _⟩
