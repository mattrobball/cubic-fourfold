module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.coherent_action_vertical_isomorphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Every vertical modification of equivariant maps is invertible as soon as
the acted-on fibres are groupoids, including the comparisons on noninvertible
maps of base schemes. -/
@[blueprint "coherent_equivariant_map_fibre_groupoid"]
theorem coherentEquivariantMapFibreGroupoid {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (Q : Mod (Over S) G.X) :
    IsGroupoid (CoherentEquivariantMaps G A Q) where
  all_isIso {x y} m := by
    let π := Pseudofunctor.Grothendieck.forget A.action
    let L := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj π
    let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u,u})
    let modification : x.val ⟶ y.val := Functor.Fiber.fiberInclusion.map m
    have lift : L.IsHomLift (𝟙 b) modification := m.property
    have (l : SchemeActionLabels G Q) : IsIso (modification.app l) := by
      let U := l.base.base.unop
      have hlabel : b.obj l = (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U) := rfl
      have hx := (Functor.congr_obj x.property l).trans hlabel
      have hy := (Functor.congr_obj y.property l).trans hlabel
      apply coherentActionVerticalIsomorphism A U (hF (op U)) (modification.app l) hx hy
      have hv := NatTrans.congr_app (IsHomLift.fac' L (𝟙 b) modification) l
      change (modification.app l).base = _ at hv
      simpa only [NatTrans.comp_app, NatTrans.id_app, eqToHom_app, Category.id_comp,
        eqToHom_trans] using hv
    have : IsIso modification := NatIso.isIso_of_isIso_app modification
    exact ⟨⟨⟨inv modification, inferInstance⟩, Functor.Fiber.hom_ext (IsIso.hom_inv_id modification),
      Functor.Fiber.hom_ext (IsIso.inv_hom_id modification)⟩⟩

end HodgeAtoms.Stack
