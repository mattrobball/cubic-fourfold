module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)

/-- At a test point of the total space, the graph quotient is the composite of the
identity-pullback map, the dual test-module comparison, and the dual graph inclusion
determined by the universal section. -/
@[blueprint "HodgeAtoms.Stack.projectiveCompletionGraphQuot_formula"]
theorem projectiveCompletionGraphQuot_formula
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck) :
    let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
    let F := projectiveCompletionBundle X E
    let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
    let Fₑ := stackFiniteLocallyFree_toEtale F
    let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
    let D := projectiveBundleTestModule hX Fₑ hFₑ (projectiveBundlePoint x)
    let sBig := (E.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (bundle.universal.1 (op v))
    let sTop : Γ((E.pullback x).obj, ⊤) :=
      ((Scheme.Modules.pullbackId v.base).hom.app (E.pullback x).obj).val.app (op ⊤) sBig
    let O_T : FiniteLocallyFreeSheaf x.base :=
      (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
    let eHom : O_T ⟶ E.pullback x :=
      ObjectProperty.homMk
        ((InvertibleSheaf.trivialObjIsoUnit x.base).hom ≫
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop)
    let graphIncl : O_T ⟶ E.pullback x ⊞ O_T := biprod.lift eHom (𝟙 O_T)
    let testToF₀ := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF x
    projectiveCompletionGraphQuot X hX E hE bundle v =
      (Scheme.Modules.pullbackId v.base).hom.app (dualQuasicoherent D).obj ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map testToF₀.inv.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom := by
  rfl

end ProjectiveCompletionData

end HodgeAtoms.Stack
