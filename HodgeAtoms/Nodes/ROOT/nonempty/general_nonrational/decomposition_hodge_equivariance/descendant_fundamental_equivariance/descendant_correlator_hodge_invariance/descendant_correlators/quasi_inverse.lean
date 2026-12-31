module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

universe u v w

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A strong transformation between pseudofunctors to `Cat` whose component functors
are equivalences has a quasi-inverse strong transformation, with invertible
composites in both directions. -/
theorem existsStrongTransQuasiInverse_of_app_isEquivalence
    {B : Type u} [Bicategory B] {F G : B ⥤ᵖ Cat.{v, w}} (η : F ⟶ G)
    [∀ a, (η.app a).toFunctor.IsEquivalence] :
    ∃ ηinv : G ⟶ F, Nonempty (η ≫ ηinv ≅ 𝟙 F) ∧ Nonempty (ηinv ≫ η ≅ 𝟙 G) :=
  ⟨η.equivalenceOfIsEquivalence.inv,
    ⟨η.equivalenceOfIsEquivalence.unit.symm⟩,
    ⟨η.equivalenceOfIsEquivalence.counit⟩⟩

end HodgeAtoms.Stack
