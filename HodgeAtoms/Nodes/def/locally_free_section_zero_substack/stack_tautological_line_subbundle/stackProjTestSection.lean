module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestPoint
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSection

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

/-- The section of `P_T → T` carried by a test-scheme point `y` of `P_Y(F_et)`. -/
def stackProjTestSection
    (y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck) :
    { s : y.base ⟶ Scheme.Modules.projectiveBundle
        ((dualQuasicoherent (projectiveBundleTestModule hY F_et hF_et
          (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y)))).obj : y.base.Modules) //
      s ≫ Scheme.Modules.projectiveBundleπ _ = 𝟙 y.base } :=
  stackProjectiveBundleSection Y hY F_et hF_et y

end StackTautologicalEtale

end HodgeAtoms.Stack
