module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {F X F' X' : StackInGroupoids.{u}}
  (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
  (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
  (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
  (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
  (c : Cell(F', X; g.vcomp i, i'.vcomp f))

/-- The conormal base-change map is the unique map with its defining property, so any map
with that property is it. -/
theorem eq_dmConormalBaseChange_of_isDmConormalBaseChange
    (θ : (dmModulePullback g hF hF').obj (dmConormalModule i hX hF) ⟶
      dmConormalModule i' hX' hF')
    (hθ : IsDmConormalBaseChange hF hX hF' hX' i f g i' c θ) :
    θ = dmConormalBaseChange hF hX hF' hX' i f g i' c := by
  obtain ⟨θ₀, _hθ₀, huniq⟩ := existsUnique_isDmConormalBaseChange hF hX hF' hX' i f g i' c
  exact (huniq θ hθ).trans (huniq (dmConormalBaseChange hF hX hF' hX' i f g i' c)
    (dmConormalBaseChange_spec hF hX hF' hX' i f g i' c)).symm

/-- A conormal base-change map is an isomorphism exactly when the canonical one is. -/
theorem isIso_iff_isIso_dmConormalBaseChange
    (θ : (dmModulePullback g hF hF').obj (dmConormalModule i hX hF) ⟶
      dmConormalModule i' hX' hF')
    (hθ : IsDmConormalBaseChange hF hX hF' hX' i f g i' c θ) :
    IsIso θ ↔ IsIso (dmConormalBaseChange hF hX hF' hX' i f g i' c) := by
  rw [eq_dmConormalBaseChange_of_isDmConormalBaseChange hF hX hF' hX' i f g i' c θ hθ]

end HodgeAtoms
