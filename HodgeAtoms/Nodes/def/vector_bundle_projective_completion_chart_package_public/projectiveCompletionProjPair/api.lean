module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)

/-- The coordinate morphism `b : L ⟶ q^* E` is the tautological inclusion followed by the
pullback of the first projection `E ⊕ 𝒪_X ⟶ E`. -/
theorem projectiveCompletionCoordB_eq :
    projectiveCompletionCoordB X hX E hE =
      (projectiveCompletionTaut X hX E hE).inclusion ≫
        stackFiniteLocallyFree_pullbackMap (projectiveCompletionProjPair X hX E hE).2.left
          (stackFiniteLocallyFree_biprod_fst E (stackFiniteLocallyFree_unit X.X)) := by
  rfl

/-- The first coordinate at a test point of the projective completion is the tautological
inclusion composed with the second biproduct projection, by definition. -/
theorem projectiveCompletionCoordAAtPoint_eq
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck) :
    projectiveCompletionCoordAAtPoint X hX E hE y =
      tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
          (stackFiniteLocallyFree_biprod_unit_rank E hE) y ≫
        (biprod.snd :
          (projectiveCompletionBundle X E).pullback
            (stackProjTestPoint X hX
              (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
              (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
                (stackFiniteLocallyFree_biprod_unit_rank E hE)) y) ⟶
          (stackFiniteLocallyFree_unit X.X).pullback _).hom := by rfl

end HodgeAtoms.Stack
