module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_localization

@[expose] public noncomputable section

namespace HodgeAtoms

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
  (M : Type) [AddCommMonoid M] [IsCancelAdd M] (degM : M →+ ℤ) (wt : M →+ ℝ)
  (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)


/-- The localized completed fibre module over the monoid algebra of Novikov monomials. -/
instance seidelFibreLocalizationModule :
    Module (AddMonoidAlgebra ℂ M) (seidelFibreLocalization k Y M degM wt d hwt) :=
  gradedNovikovBulkLocalizationModule ℂ (SeidelFibreCohomology k Y) (seidelFibreGrading k Y)
    M degM wt hwt d


end HodgeAtoms
