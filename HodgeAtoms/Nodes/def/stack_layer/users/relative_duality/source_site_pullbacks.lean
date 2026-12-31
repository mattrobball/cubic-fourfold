module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# The small étale site of a stack has pullbacks

New-layer restatement (over all schemes of a universe `u`, no base) of the old
`etaleSite_hasPullbacks` (stated there for Deligne--Mumford stacks over `Spec ℂ` at universe 0;
nothing in it uses the complex numbers, and the proof uses no Deligne--Mumford hypothesis).
-/

@[expose] public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For every pseudofunctor `X` on all schemes (in particular every Deligne--Mumford stack), the
small étale site `X_et` has pullbacks. -/
@[blueprint "def.stack_layer.users.relative_duality.source_site_pullbacks"]
theorem etaleSite_hasPullbacks (X : SchPseudofunctor.{u}) :
    HasPullbacks (AlgebraicSpaceEtaleObject X) := by
  have : ∀ {U₁ U₂ W : AlgebraicSpaceEtaleObject X}
      (a : U₁ ⟶ W) (b : U₂ ⟶ W), HasLimit (cospan a b) := by
    intro U₁ U₂ W a b
    obtain ⟨P, p₁, p₂, h, hlim, _⟩ := underlyingPresheafOverlapPullback X U₁ U₂ W a b
    exact HasLimit.mk ⟨PullbackCone.mk p₁ p₂ h, hlim⟩
  exact @hasPullbacks_of_hasLimit_cospan _ _ (fun {U₁ U₂ W} a b => this a b)

end HodgeAtoms.Stack
