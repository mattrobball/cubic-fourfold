module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.FlagModuli

universe u


/-- `F` is finite locally free of constant rank `r`, in the sense of the library's
`FiniteLocallyFreeSheaf.isConstantRank`. -/
def HasConstantRank {T : Scheme.{u}} (F : T.Modules) (r : ℕ) : Prop :=
  ∃ hF : Scheme.Modules.isFiniteLocallyFree T F,
    FiniteLocallyFreeSheaf.isConstantRank T r ⟨F, hF⟩








namespace LinePlaneFlagData






end LinePlaneFlagData












end HodgeAtoms.FlagModuli
