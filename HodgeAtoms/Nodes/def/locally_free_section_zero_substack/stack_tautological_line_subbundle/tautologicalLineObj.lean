module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalLine
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestSection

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

/-- The scheme pullback of `L = 𝒪(-1)` at a test-scheme point `y = (T → Y, s)` of `P_Y(F_et)`:
the pullback `s^* 𝒪_{P_T}(-1)` along the section component `s`. -/
def tautologicalLineObj
    (y : (stackProjectiveBundleStack Y hY F_et hF_et).X.toSchPseudofunctor.CoGrothendieck) :
    FiniteLocallyFreeSheaf y.base :=
  let E := projectiveBundleTestModule hY F_et hF_et
    (projectiveBundlePoint (stackProjTestPoint Y hY F_et hF_et y))
  (FiniteLocallyFreeSheaf.pullback (stackProjTestSection Y hY F_et hF_et y).1).obj
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine (dualQuasicoherent E)))

end StackTautologicalEtale

end HodgeAtoms.Stack
