module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Category.Quiv

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

variable {T : Type*} [Category* T]
  {F G : LocallyDiscrete Tᵒᵖ ⥤ᵖ Cat} {α β : F ⟶ G}
  (σ : α ≅ β)

/-- Realize one component of a strong-transformation isomorphism in the total category. -/
def totalModificationComponent (a : F.CoGrothendieck) : (map α).obj a ≅ (map β).obj a :=
  (ι G a.base).mapIso
    ((CategoryTheory.Cat.Hom.toNatIso
      (CategoryTheory.Pseudofunctor.StrongTrans.isoApp σ ⟨op a.base⟩)).app a.fiber)


end HodgeAtoms.Stack
