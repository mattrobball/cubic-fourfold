module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

public section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- If the total functors of two strong transformations are isomorphic by an isomorphism lying
over identities of the base, the two strong transformations are isomorphic. -/
theorem strongTransIso_of_mapIso {C : Type*} [Category C]
    {F H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (α β : F ⟶ H)
    (η : Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β)
    (hbase : ∀ x : F.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget H).map (η.hom.app x) = 𝟙 x.base) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := F) (G := H)) α β) := by
  obtain ⟨i, _hi⟩ := exists_strongTransIso_of_total α β η (fun x => hbase x)
  exact ⟨i⟩

end HodgeAtoms.Stack
