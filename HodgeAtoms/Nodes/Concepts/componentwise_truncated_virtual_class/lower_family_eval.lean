module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_stable_evaluation
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_evaluation

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

/-- For a nonempty equivariant Deligne-Mumford stack, evaluation at every stable pair and
every second pullback for the chosen comparisons in a given degree are bijective. -/
theorem existsUnique_class_of_lowerFamily_eval {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (v : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X)) :
    (∀ a, Function.Bijective
        (fun x : edidinGrahamEquivariantChowGroup (X.comparisons v) => x.val a)) ∧
      ∀ a b, Function.Bijective ((X.comparisons v).sndPullback a b) := by
  classical
  obtain ⟨hf, hsnd, htri⟩ := Classical.choose_spec
    (equivariantChow_stableEvaluation r X.stack X.action X.isDM v) hX
  have hevalC : ∀ a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension,
      Function.Bijective
        (fun x : edidinGrahamEquivariantChowGroup
          (Classical.choose (equivariantChow_stableEvaluation r X.stack X.action X.isDM v)) =>
            x.val a) :=
    fun a => edidinGrahamEquivariantChow_evaluation_bijective _ hf hsnd htri a
  have hsndC : ∀ a b : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension,
      Function.Bijective
        ((Classical.choose (equivariantChow_stableEvaluation r X.stack X.action X.isDM v)).sndPullback
          a b) :=
    hsnd
  have hedd : edidinGrahamEquivariantChowGroup (X.comparisons v) =
      edidinGrahamEquivariantChowGroup
        (Classical.choose (equivariantChow_stableEvaluation r X.stack X.action X.isDM v)) :=
    rfl
  have hsndEq : ∀ a b : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension,
      (X.comparisons v).sndPullback a b =
        (Classical.choose (equivariantChow_stableEvaluation r X.stack X.action X.isDM v)).sndPullback
          a b :=
    fun a b => rfl
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · rw [hedd]
    exact hevalC a
  · rw [hsndEq a b]
    exact hsndC a b

end HodgeAtoms
