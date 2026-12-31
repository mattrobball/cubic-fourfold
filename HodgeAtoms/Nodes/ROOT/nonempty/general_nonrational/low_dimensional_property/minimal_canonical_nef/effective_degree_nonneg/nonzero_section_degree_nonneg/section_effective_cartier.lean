module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.nonzero_section_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.regular_section_effective_cartier_correspondence
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Hironaka.Scheme.Modules.IdealSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier»
    (X : Scheme.{0}) (f : X ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsProper f] [QuasiCompact f]
    (hcurve : Order.krullDim (X : Type) = (1 : WithBot ℕ∞))
    (L : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (s : L.sections) (hs : s.val (Opposite.op ⊤) ≠ 0) :
    CategoryTheory.Mono (L.unitHomEquiv.symm s) ∧
      ∃ (D : X.IdealSheafData), D.IsEffectiveCartierIdeal ∧
      ∃ (e : (@ihom X.Modules (inferInstance)
          (TauCeti.SheafOfModules.monoidalCategory X.sheaf) D.toModules
          ((TauCeti.SheafOfModules.monoidalClosed X.sheaf).closed D.toModules)).obj
            (SheafOfModules.unit X.ringCatSheaf) ≅ L),
        (@ihom.adjunction X.Modules (inferInstance)
          (TauCeti.SheafOfModules.monoidalCategory X.sheaf) D.toModules
          ((TauCeti.SheafOfModules.monoidalClosed X.sheaf).closed D.toModules)).homEquiv
            (SheafOfModules.unit X.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
                (TauCeti.SheafOfModules.monoidalCategory X.sheaf).toMonoidalCategoryStruct
                D.toModules).hom ≫
              (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage
                D.toSubmodule.ι) ≫ e.hom = L.unitHomEquiv.symm s := by
  have hRegular :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.nonzero_section_regular»
      X f hcurve L s hs
  refine ⟨hRegular, ?_⟩
  exact «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.regular_section_effective_cartier_correspondence»
    X f ‹IsIntegral X› ‹IsProper f› ‹QuasiCompact f› hcurve L s
    hRegular
