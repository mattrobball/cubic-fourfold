module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_iso

public section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe v u v' u' w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

open TauCeti.SheafOfModules (ringCatSheaf)

/-- Scalar comparisons for objects labelled by sections of a module.
The restriction maps and the labels are fixed, including at zero. -/
structure ChartScalarFamily
    (LP : StructureSheafLinearPicardStack J O P)
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (N : SheafOfModules.{w} (ringCatSheaf O))
    (x : ∀ U : C, N.val.obj (op U) → P.obj ⟨op U⟩)
    (ρ : ∀ {U V : C} (f : V ⟶ U) (b : N.val.obj (op U)) (b' : N.val.obj (op V)),
      b' = N.val.map f.op b → (x V b' ⟶ (P.map f.op.toLoc).toFunctor.obj (x U b))) where
  scale : ∀ U (s : O.obj.obj (op U)) (b c : N.val.obj (op U)),
    c = (show (ringCatSheaf O).obj.obj (op U) from s) • b → ((LP.scalar U s).obj (x U b) ≅ x U c)
  origin : ∀ U, x U 0 ≅ (LP.monoidal U).tensorUnit
  zero : ∀ U b h, (scale U 0 b 0 h).hom ≫ (origin U).hom = (LP.scalarZero U).hom.app (x U b)
  mul : ∀ U s t b c d h k l,
    (scale U (s * t) b d l).hom = (LP.scalarMul U s t).hom.app (x U b) ≫
      (LP.scalar U s).map (scale U t b c h).hom ≫ (scale U s c d k).hom
  restrict : ∀ {U V} (f : V ⟶ U) s b c b' c' hb hc h h',
    (LP.scalar V (O.obj.map f.op s)).map (ρ f b b' hb) ≫
      (LP.scalarRestriction f s).inv.app (x U b) ≫ (P.map f.op.toLoc).toFunctor.map (scale U s b c h).hom =
    (scale V (O.obj.map f.op s) b' c' h').hom ≫ ρ f c c' hc

end HodgeAtoms.Stack
