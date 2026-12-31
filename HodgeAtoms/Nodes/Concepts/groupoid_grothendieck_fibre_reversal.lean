module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ u₁ u₂

set_option backward.isDefEq.respectTransparency false

/-- In a groupoid-valued pseudofunctor, reversing the test arrow
and inverting its fibre component changes a contravariant diagram
of evaluations into an ordinary diagram in the fibred category. -/
@[blueprint "groupoid_grothendieck_fibre_reversal"]
def groupoidGrothendieckFibreReversal {C : Type u₁} [Category.{v₁} C]
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v₂,u₂})
    (hP : ∀ x : Cᵒᵖ, IsGroupoid (P.obj ⟨x⟩)) :
    P.Grothendieckᵒᵖ ⥤ P.CoGrothendieck := by
  letI (x : Cᵒᵖ) : IsGroupoid (P.obj ⟨x⟩) := hP x
  refine { obj := fun x => ⟨x.unop.base.unop, x.unop.fiber⟩
           map := fun f => ⟨f.unop.base.unop, inv f.unop.fiber⟩
           map_id := ?_, map_comp := ?_ }
  · intro x
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    let e := (Cat.Hom.toNatIso (P.mapId ⟨x.unop.base⟩)).app x.unop.fiber
    change inv e.hom = e.inv ≫ eqToHom rfl
    simp
  · intro x y z f g
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    let e := (Cat.Hom.toNatIso (P.mapComp g.unop.base.toLoc f.unop.base.toLoc)).app z.unop.fiber
    let M := (P.map f.unop.base.toLoc).toFunctor
    change inv (e.hom ≫ M.map g.unop.fiber ≫ f.unop.fiber) =
      (inv f.unop.fiber ≫ M.map (inv g.unop.fiber) ≫ e.inv) ≫ eqToHom rfl
    simp [IsIso.inv_comp, Category.assoc]

end HodgeAtoms
