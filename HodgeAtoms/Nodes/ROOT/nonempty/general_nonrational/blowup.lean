module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The library blow-up, its structure morphism, and its exceptional closed subscheme, together
with the genuine universal property of the blow-up map. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup"]
noncomputable def HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
    (Y : Scheme.{u}) (Z : Y.IdealSheafData) :
    Scheme.{u} × (Z.blowUp ⟶ Y) ×
      (Σ' E : Z.blowUp.IdealSheafData,
        Σ' _hE : E = Z.exceptionalDivisor,
          Σ' _e : E.subscheme ≅ pullback Z.blowUpπ Z.subschemeι,
            IsBlowUp Z Z.blowUpπ) :=
  ⟨Z.blowUp,
    ⟨Z.blowUpπ,
      ⟨Z.exceptionalDivisor,
        ⟨rfl,
          ⟨Z.comapIso Z.blowUpπ,
            AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isBlowUp Z⟩⟩⟩⟩⟩
