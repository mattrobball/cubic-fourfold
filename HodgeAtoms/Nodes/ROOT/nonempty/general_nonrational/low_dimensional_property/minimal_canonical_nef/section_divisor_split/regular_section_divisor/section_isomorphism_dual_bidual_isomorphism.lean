module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry

universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.dual_bidual_isomorphism"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.dual_bidual_isomorphism»
    (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    ∀ (L : X.Modules) (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L),
      IsIso (TauCeti.doubleDualMap L) := by
  intro mon mc L hL
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L := hL
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X :=
    ⟨L, ⟨inferInstance, inferInstance⟩⟩
  rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso_hom_hom E]
  infer_instance

