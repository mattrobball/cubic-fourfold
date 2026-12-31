module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import TauCeti.CategoryTheory.Monoidal.Epi

public section

open CategoryTheory
open scoped MonoidalCategory

namespace HodgeAtoms

/-- Evaluate a twisted object after applying the counit of an adjunction. -/
@[blueprint "adjunction_twist_evaluation"]
def adjunctionTwistEvaluation
    {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalClosed A]
    {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) (V P : A) :
    L.obj (R.obj (V ⊗ P)) ⊗ (ihom P).obj (𝟙_ A) ⟶ V :=
  let Pdual := (ihom P).obj (𝟙_ A)
  let ev := (ihom.ev P).app (𝟙_ A)
  (adj.counit.app (V ⊗ P) ▷ Pdual) ≫ (α_ V P Pdual).hom ≫ (V ◁ ev) ≫ (ρ_ V).hom

/-- If the counit of the adjunction at `V ⊗ P` is an epimorphism and the evaluation
`P ⊗ P^∨ → 𝟙_` is an isomorphism, then the twisted evaluation is an epimorphism: it is the
composite of the whiskered counit with isomorphisms. -/
theorem adjunctionTwistEvaluation_epi_of_counit_epi
    {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalClosed A] [BraidedCategory A]
    {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) (V P : A)
    [Epi (adj.counit.app (V ⊗ P))]
    [IsIso ((ihom.ev P).app (𝟙_ A))] :
    Epi (adjunctionTwistEvaluation adj V P) := by
  have h : Epi ((adj.counit.app (V ⊗ P) ▷ (ihom P).obj (𝟙_ A)) ≫
      (α_ V P ((ihom P).obj (𝟙_ A))).hom ≫ (V ◁ (ihom.ev P).app (𝟙_ A)) ≫
        (ρ_ V).hom) := by
    infer_instance
  exact h

end HodgeAtoms
