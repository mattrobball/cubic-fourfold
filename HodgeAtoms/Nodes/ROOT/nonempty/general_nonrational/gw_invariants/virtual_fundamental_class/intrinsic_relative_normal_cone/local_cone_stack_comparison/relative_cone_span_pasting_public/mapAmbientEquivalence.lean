module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

@[expose] public section

open CategoryTheory Bicategory
open scoped Bicategory

namespace HodgeAtoms.Stack

variable {B : Type*} [Bicategory B] {F₀ F₁ F₂ G H : B}





/-- Pseudofunctorial transport of an ambient equivalence with its given inverse. -/
def mapAmbientEquivalence {C : Type*} [Bicategory C] (P : B ⥤ᵖ C)
    {F G : B} (e : F ≌ G) : P.obj F ≌ P.obj G :=
  let map := P.toPrelaxFunctor.mapFunctor _ _
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := P.map e.hom) (g := P.map e.inv)
    ((P.mapId F).symm ≪≫ map.mapIso e.unit ≪≫ P.mapComp e.hom e.inv)
    ((P.mapComp e.inv e.hom).symm ≪≫ (P.toPrelaxFunctor.mapFunctor _ _).mapIso e.counit ≪≫ P.mapId G)


end HodgeAtoms.Stack
