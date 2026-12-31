module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization

@[expose] public noncomputable section

namespace HodgeAtoms

variable (R : Type) [CommRing R] (H : Type) [AddCommGroup H] [Module R H]
  (GH : TauCeti.InternalGrading R H ℤ) (M : Type) [AddCommMonoid M] [IsCancelAdd M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)

/-- The additive group structure of the Novikov localization. -/
instance gradedNovikovBulkLocalizationAddCommGroup :
    AddCommGroup (gradedNovikovBulkLocalization R H GH M degM wt d hwt) :=
  letI := gradedNovikovBulkModule R H GH M degM wt d hwt
  (inferInstance : AddCommGroup (LocalizedModule (novikovMonomials R M)
    (gradedNovikovBulkCompletion R H GH M degM wt d)))






end HodgeAtoms
