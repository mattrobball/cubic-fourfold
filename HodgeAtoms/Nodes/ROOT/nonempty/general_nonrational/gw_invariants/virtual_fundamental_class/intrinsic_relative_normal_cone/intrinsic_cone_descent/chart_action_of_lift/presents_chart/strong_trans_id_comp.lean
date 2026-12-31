module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Cat
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift

/-!
# Composition of transformations of `Cat`-valued pseudofunctors with the identity
-/

public section

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ v u

namespace HodgeAtoms.Stack

/-- Composition with the identity on the left does not change a transformation of pseudofunctors
with values in categories. -/
theorem catStrongTrans_id_comp {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵖ Cat.{v, u}}
    (α : F ⟶ G) : 𝟙 F ≫ α = α := by
  refine strongTrans_ext_heq (fun _ => rfl) (fun f => heq_of_eq (Iso.ext (Cat.Hom₂.ext ?_)))
  ext x
  change 𝟙 _ ≫ (α.app _).toFunctor.map (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫
    (α.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ = _
  simp

end HodgeAtoms.Stack
