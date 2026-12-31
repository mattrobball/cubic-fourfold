module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.evaluation_aligned
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- Cancel the presentations of two test schemes after matching the coordinates. -/
theorem mixedChartCoordinate_cancel {S : Scheme.{0}} {V W U X Z : Over S}
    {B : Scheme.{0}} (m : V ⟶ W) (a : V.left ≅ B) (b : W.left ≅ B)
    (hm : m.left ≫ b.hom = a.hom) (u : V ⟶ U) (v : W ⟶ U)
    (r : B ⟶ U.left) (hu : u.left = a.hom ≫ r) (hv : v.left = b.hom ≫ r)
    (f : V ⟶ X) (g : W ⟶ X) (hf : f = m ≫ g) (c : U ⊗ X ⟶ Z)
    (z w : B ⟶ Z.left) (hz : (CartesianMonoidalCategory.lift u f ≫ c).left = a.hom ≫ z)
    (hw : (CartesianMonoidalCategory.lift v g).left ≫ c.left = b.hom ≫ w) :
    z = w := by
  have humv : u = m ≫ v := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, hu, hv, ← CategoryTheory.Category.assoc, hm]
  have hz' := hz
  rw [humv, hf, ← CartesianMonoidalCategory.comp_lift, Over.comp_left, Over.comp_left,
    CategoryTheory.Category.assoc] at hz'
  apply (CategoryTheory.cancel_epi a.hom).mp
  calc a.hom ≫ z = m.left ≫ ((CartesianMonoidalCategory.lift v g).left ≫ c.left) := hz'.symm
    _ = m.left ≫ (b.hom ≫ w) := by rw [hw]
    _ = a.hom ≫ w := by rw [← CategoryTheory.Category.assoc, hm]

end HodgeAtoms.Stack
