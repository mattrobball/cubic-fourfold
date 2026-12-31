module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For stacks represented by schemes, each coherence equation compares morphisms in a
discrete fibre. -/
@[blueprint "cone_represented_comparisons_coherent"]
theorem representedComparisonsCoherent {S U W : Scheme.{u}}
    (q : StackInGroupoids.Hom (schemeStack W) (schemeStack U))
    (p : StackInGroupoids.Hom (schemeStack U) (schemeStack S))
    (e : StackInGroupoids.Hom (schemeStack U) (schemeStack W))
    (a : actionDomain (schemeStack U) (schemeStack W) q p ⟶ (schemeStack W).toSchPseudofunctor) :
    ∀ eOver aOver unitIso zeroIso assocIso restrictSection,
      coherentComparisons (schemeStack U) (schemeStack W) q p e eOver a aOver
        unitIso zeroIso assocIso restrictSection := by
  intro eOver aOver unitIso zeroIso assocIso restrictSection
  exact ⟨fun T z => Discrete.hom_eq, fun T z => Discrete.hom_eq,
    fun T s t z => Discrete.hom_eq, fun T s z => Discrete.hom_eq,
    fun T s z => Discrete.hom_eq,
    fun T => actionFunctorPentagon_thin _ _ (fun _ _ => Discrete.hom_eq),
    fun {T T'} f s z => Discrete.hom_eq, fun {T T'} f z => Discrete.hom_eq,
    fun {T T'} f z => Discrete.hom_eq, fun {T T'} f s t z => Discrete.hom_eq⟩

end HodgeAtoms.Cones
