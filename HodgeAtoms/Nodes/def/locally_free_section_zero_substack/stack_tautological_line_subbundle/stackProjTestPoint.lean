module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section StackTautologicalEtale

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {ρ : ℕ} (hF_et : EtaleModuleHasRank F_et ρ)

/-! ### Part 5: The tautological line subbundle `𝒪(-1) ⊂ p^* F` and `𝒪(1) = 𝒪(-1)^∨` on `P_Y(F)` -/

/-- The underlying test object `T → Y` of a test-scheme point `y` of `P_Y(F_et)`. -/
def stackProjTestPoint
    (y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck) :
    Y.X.toSchPseudofunctor.CoGrothendieck :=
  (Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F_et hF_et).left).obj y

end StackTautologicalEtale

end HodgeAtoms.Stack
