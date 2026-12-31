module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

/-- The Chern operations of a line bundle are 1 plus its first Chern operation. -/
@[blueprint "qchern3_part3_e_line_bundle_formula"]
theorem chernOperationsPart3ELineBundleFormula
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let HasRank {X : StackOver B} (E : StackFiniteLocallyFreeModule X.X) (n : ℕ) :=
      ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = n
    ∀ (Y : StackOver B) (hY : IsSeparatedDMFiniteType Y)
      (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L],
      ((∃ E : StackFiniteLocallyFreeModule Y.X,
          HasRank E 1 ∧ Nonempty (stackFiniteLocallyFree_toEtale E ≅ L)) ∧
        (∀ (E : StackFiniteLocallyFreeModule Y.X) (hE : HasRank E 1),
          Nonempty (stackFiniteLocallyFree_toEtale E ≅ L) →
          let cL := chernOperationsDMStacks Y hY E 1 hE
          ∀ (m : ℤ) (γ : rationalChowGroup Y.X m),
            cL 1 m γ = firstChernChowOperation Y hY L m γ ∧
            ∀ j : ℕ, 2 ≤ j → cL j m γ = 0)) := by
  intro B HasRank Y hY L hL
  refine ⟨stackFiniteLocallyFree_ofEtale_rank_one hY.1 L, ?_⟩
  rintro E hE ⟨e⟩
  exact chernOperationsDMStacks_rank_one Y hY E hE L e

end HodgeAtoms.Stack
