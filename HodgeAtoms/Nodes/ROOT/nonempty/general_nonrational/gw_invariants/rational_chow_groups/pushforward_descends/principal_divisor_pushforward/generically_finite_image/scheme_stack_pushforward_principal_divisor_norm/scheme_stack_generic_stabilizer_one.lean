module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.api.genericStabilizerOrder_eq_choose
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- For a scheme `S` over a field `K`, any integral closed substack of its associated scheme
stack has generic stabilizer order `1`. -/
@[blueprint "generically_finite_image.scheme_stack_generic_stabilizer_one"]
theorem schemeStack_genericStabilizerOrder_one {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    (W : IntegralClosedSubstack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))) :
    genericStabilizerOrder
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
        W = 1 := by
  let X := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))
  have hAut (L : Type u) [Field L] [IsAlgClosed L]
      (x : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩) :
      Subsingleton (Aut x) := by
    constructor
    intro a b
    apply Aut.ext
    apply Iso.ext
    apply ObjectProperty.hom_ext
    exact Discrete.hom_eq (X := _) (Y := _)
  have hspec := genericStabilizerOrder_existsUnique X W
  obtain ⟨n, hpred, hunique⟩ := hspec
  rcases hpred with ⟨U, i, f, himm, hcompat, hdense, hcard⟩
  have hpOne :
      ∃ (U : StackOver (Spec (.of K)))
        (i : StackOver.Hom U (W.W.toStackOver X))
        (f : dmFiniteTypeProperStacks.points U.X → dmFiniteTypeProperStacks.points W.W.toStack),
        dmStackOpenImmersion (W.W.toStackOver X) U i ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) U.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme U.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (Pseudofunctor.StrongTrans.vcomp t i.left) s) ∧
          @DenseRange (dmFiniteTypeProperStacks.points W.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
            (dmFiniteTypeProperStacks.points U.X) f ∧
          ∀ (L : Type u) [Field L] [IsAlgClosed L]
            (x : U.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩),
            Finite (Aut ((i.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x)) ∧
              Nat.card (Aut ((i.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x)) = 1 := by
    refine ⟨U, i, f, himm, hcompat, hdense, ?_⟩
    intro L hL hAlg x
    let y := (i.left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x
    have hAuto : Subsingleton (Aut y) := hAut L y
    refine ⟨(hcard L x).1, ?_⟩
    exact (Nat.card_eq_one_iff_unique).2 ⟨hAuto, inferInstance⟩
  have hOne : n = 1 := by
    exact (hunique 1 hpOne).symm
  have horder : genericStabilizerOrder X W = n := by
    rw [genericStabilizerOrder_eq_choose X W]
    exact hunique _ (Classical.choose_spec (genericStabilizerOrder_existsUnique X W).exists)
  exact horder.trans hOne

end HodgeAtoms.Stack
