module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs

public section
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- Two objects of the universal curve with a common marked model and
the same section on that model are isomorphic. -/
@[blueprint "HodgeAtoms.Stack.insertion_section_iso"]
theorem insertion_section_iso {n : ℕ} {W : Scheme.{0}} (x y : Curve n W)
    {A : MarkedCurveFamily W n} (a : A ≅ familyOf x.obj) (b : A ≅ familyOf y.obj)
    (s : yoneda.obj W ⟶ A.space.left.obj)
    (ha : s ≫ a.hom.1.left.hom = x.val.section_.hom)
    (hb : s ≫ b.hom.1.left.hom = y.val.section_.hom) :
    Nonempty (x ≅ y) := by
  let F := (markedCurveFamilies n).obj ⟨op W⟩
  let i : (ShrinkHoms.inverse F).obj x.obj ≅ (ShrinkHoms.inverse F).obj y.obj :=
    ObjectProperty.isoMk _ (Core.isoMk (a.symm ≪≫ b))
  let j : x.obj ≅ y.obj := (ShrinkHoms.functor F).mapIso i
  refine ⟨Functor.Elements.isoMk j ?_⟩
  apply SplitEpi.ext
  change x.val.section_ ≫ (familyHom j.hom).left = y.val.section_
  ext1
  have hj : (familyHom j.hom).left.hom = a.inv.1.left.hom ≫ b.hom.1.left.hom := by
    change (((ShrinkHoms.inverse F).map ((ShrinkHoms.functor F).map i.hom)).hom.iso.hom.1.left).hom = _
    rw [shrinkHoms_inverse_map_functor_map]
    rfl
  have hi : a.hom.1.left.hom ≫ a.inv.1.left.hom = 𝟙 _ :=
    congrArg (fun f => f.1.left.hom) a.hom_inv_id
  change x.val.section_.hom ≫ (familyHom j.hom).left.hom = y.val.section_.hom
  rw [hj, ← ha, Category.assoc, ← Category.assoc a.hom.1.left.hom, hi, Category.id_comp, hb]

end HodgeAtoms.Stack
