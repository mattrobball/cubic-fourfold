module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack_public.NormalConeFactors_pullback

/-!
# The normal-cone quotient substack `[C_{U/P}/T_{P/S}|_U]`

Over an arbitrary site, take the full subpseudofunctor of `[B/A]` on the
quotient objects whose maps to `B` admit a natural lift through `j`.
For a normal cone, the site is the slice over the base scheme and `j`
comes from the inclusion of the normal cone into the ambient cone. The
full-subpseudofunctor construction supplies its canonical strong inclusion
into `[B/A]`, while `NormalConeFactors` retains arbitrary universes for the
coefficient sheaves and the presheaf receiving the lift.
-/

public section

universe z w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack






/-- The canonical strong inclusion of the normal-cone quotient substack
into `[B/A]`. -/
noncomputable def normalConeQuotientSubstackIncl
    {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w})
    (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z)
    (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T)) :
    Pseudofunctor.StrongTrans
      (normalConeQuotientSubstack J A B d Hval jval)
      (abelianQuotientStack J A B d) :=
  letI : (normalConeObjectProperty J A B d Hval jval).IsClosedUnderMapObj :=
    ⟨fun {_ _ x} hx f =>
      (normalConeObjectProperty_prop J A B d Hval jval _ _).mpr
        (NormalConeFactors_pullback J A B d Hval jval f.as.unop x
          ((normalConeObjectProperty_prop J A B d Hval jval _ _).mp hx))⟩
  (normalConeObjectProperty J A B d Hval jval).ι

end HodgeAtoms.Stack

end
