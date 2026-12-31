module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_canonical.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.evaluation.base
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.evaluation.transport

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v u u' w'

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A comparison with the value at a label of the image of an object under equivariant
postcomposition is a comparison with the image of the value. The projection of the comparison to
another category and its equations with endomorphisms are the same. -/
theorem totalMap_label_transport {S : Scheme.{u}} (G : Grp (Over S))
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H} (q : A.action ⟶ B.action)
    {D : Type u'} [Category.{v} D] (K : B.action.Grothendieck ⥤ D)
    {D' : Type w'} [Category.{v} D'] (K' : D ⥤ D')
    (y : StackActionQuotientTotal G A)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) {z : D}
    (χ : z ⟶ K.obj (((stackActionQuotientTotalMap G q).obj y).fiber.val.obj l)) :
    ∃ χ' : z ⟶ K.obj ((Pseudofunctor.Grothendieck.map q).obj (y.fiber.val.obj l)),
      HEq (K'.map χ') (K'.map χ) ∧
      ∀ (φ : y ⟶ y) (r : z ⟶ z),
        (∀ a : l ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map
            ((stackActionQuotientTotalMap G q).map φ).base)).obj l,
          r ≫ χ ≫ K.map ((Functor.Fiber.fiberInclusion.map
              ((stackActionQuotientTotalMap G q).map φ).fiber).app l) =
            χ ≫ K.map (((stackActionQuotientTotalMap G q).obj y).fiber.val.map a)) →
        ∀ a : l ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map φ.base)).obj l,
          r ≫ χ' ≫ K.map ((Pseudofunctor.Grothendieck.map q).map
              ((Functor.Fiber.fiberInclusion.map φ.fiber).app l)) =
            χ' ≫ K.map ((Pseudofunctor.Grothendieck.map q).map (y.fiber.val.map a)) := by
  have e := stackActionQuotientTotalMap_obj_val G q y l
  refine ⟨χ ≫ eqToHom (congrArg K.obj e),
    posttransport_map_heq K' χ (congrArg K.obj e), fun φ r h a => ?_⟩
  exact transport_label_equation K e
    (stackActionQuotientTotalMap_obj_val G q y
      ((schemeActionLabelsMap G ((torsorTotalSpace G).map φ.base)).obj l))
    (stackActionQuotientTotalMap_fiber_app G q φ l)
    (stackActionQuotientTotalMap_obj_map G q y a) r χ (h a)

end HodgeAtoms.Stack
