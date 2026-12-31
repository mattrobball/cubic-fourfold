module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Grp.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_type_sheafification

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

/-- A morphism of abelian-group presheaves that becomes an isomorphism after sheafification is
locally surjective. -/
@[blueprint "addCommGrp_forget_preservesSheafification_locally_surjective"]
theorem addCommGrp_forget_preservesSheafification_locally_surjective
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    [HasWeakSheafify J AddCommGrpCat.{w}] {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    (f : P ⟶ Q) (hf : J.W f) : Presheaf.IsLocallySurjective J f := by
  let hW := (abelianSheafification_of_typeSheafification J).2
  exact hf.isLocallySurjective

end HodgeAtoms.Stack
