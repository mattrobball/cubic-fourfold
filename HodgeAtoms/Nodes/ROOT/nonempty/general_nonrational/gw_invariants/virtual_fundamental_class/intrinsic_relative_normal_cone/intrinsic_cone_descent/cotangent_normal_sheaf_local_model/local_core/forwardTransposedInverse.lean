module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

/-- A strong transformation of pseudofunctors into `Cat` whose every component
functor is an equivalence has a quasi-inverse strong transformation, with
invertible unit and counit comparisons. -/
theorem exists_strongTrans_comp_iso_id_of_app_isEquivalence {B : Type*} [Bicategory B]
    {F G : Pseudofunctor B Cat.{1,2}} (η : F ⟶ G)
    [∀ a, (η.app a).toFunctor.IsEquivalence] :
    ∃ β : G ⟶ F, Nonempty (β ≫ η ≅ 𝟙 G) ∧ Nonempty (η ≫ β ≅ 𝟙 F) :=
  ⟨η.equivalenceOfIsEquivalence.inv, ⟨η.equivalenceOfIsEquivalence.counit⟩,
    ⟨η.equivalenceOfIsEquivalence.unit.symm⟩⟩

end HodgeAtoms.Stack.CotangentLocal
