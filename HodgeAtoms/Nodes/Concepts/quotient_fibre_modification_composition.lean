module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_action_label_categories
import HodgeAtoms.Nodes.Concepts.strict_cogrothendieck_projected_composition
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] torsorTotalSpace schemeActionLabelsMap

/-- The fibre modification on a composite quotient arrow is the composite
of the two actual modifications, with the labelled point transported along
the functor law for the composite map of torsors. -/
@[blueprint "quotient_fibre_modification_composition"]
theorem quotientFibreModificationComposition {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {x y z : StackActionQuotientTotal G A} (m : x ⟶ y) (n : y ⟶ z) :
    let u := (torsorTotalSpace G).map m.base
    let v := (torsorTotalSpace G).map n.base
    let c := (torsorTotalSpace G).map (m.base ≫ n.base)
    let L := schemeActionLabelCategories G
    let h : L.map c = L.map u ≫ L.map v :=
      (congrArg L.map ((torsorTotalSpace G).map_comp m.base n.base)).trans (L.map_comp u v)
    ∀ l : SchemeActionLabels G ((torsorTotalSpace G).obj x.base),
      (Functor.Fiber.fiberInclusion.map (Pseudofunctor.CoGrothendieck.Hom.fiber (m ≫ n))).app l =
        (Functor.Fiber.fiberInclusion.map m.fiber).app l ≫
        (Functor.Fiber.fiberInclusion.map n.fiber).app ((schemeActionLabelsMap G u).obj l) ≫
        eqToHom (congrArg (fun (a : L.obj ((torsorTotalSpace G).obj x.base) ⟶
          L.obj ((torsorTotalSpace G).obj z.base)) => z.fiber.val.obj (a.toFunctor.obj l)) h.symm) := by
  intro u v c L h l
  let J := (torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A
  let inc : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj x.base) ⥤ _ :=
    Functor.Fiber.fiberInclusion
  let e := inc ⋙ (evaluation _ _).obj l
  exact strictCoGrothendieckProjectedComposition J m n e

end HodgeAtoms.Stack
