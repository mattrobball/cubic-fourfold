module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalLineObj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section StackTautological

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)

/-- At a test-scheme point `y = (T → Y, s)` of `P_Y(F)`, the scheme-level tautological
inclusion `s^* 𝒪_{P_T}(-1) ⟶ F.pullback x` obtained by pulling back `schemeTautologicalIncl`
along `s` and identifying `s^* π^* E_x ≅ E_x ≅ F.pullback x` via the base-change-compatible
comparison isomorphism. -/
def tautologicalInclAtPoint
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).obj ⟶
      (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)).obj :=
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
  let x := stackProjTestPoint Y hY F_et hF_et y
  let E := projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint x)
  let s := stackProjTestSection Y hY F_et hF_et y
  let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : y.base.Modules)
  eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s.1 _) ≫
    (Scheme.Modules.pullback s.1).map (schemeTautologicalIncl E) ≫
    (Scheme.Modules.pullbackComp s.1 π).hom.app E.obj ≫
    (Scheme.Modules.pullbackCongr s.2).hom.app E.obj ≫
    (Scheme.Modules.pullbackId y.base).hom.app E.obj ≫
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).hom.hom

end StackTautological

end HodgeAtoms.Stack
