module

public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import all HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_canonical.api


public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_cocone_post_component {S : Scheme.{0}} {H : Grp (Over S)}
    {F J : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj H) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj H) J}
    (α : A.action ⟶ B.action)
    {v w : StackActionQuotientTotal H A} (g : v ⟶ w)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj v.base))
    {D : Type*} [Category* D] (K : B.action.Grothendieck ⥤ D)
    {x y : D} (d : x ⟶ y)
    (k : y ⟶ K.obj (((stackActionQuotientTotalMap H α).obj v).fiber.val.obj l))
    (k' : y ⟶ K.obj ((Pseudofunctor.Grothendieck.map α).obj (v.fiber.val.obj l)))
    (hk : HEq k k') :
    HEq (d ≫ k ≫ K.map ((Functor.Fiber.fiberInclusion.map
      ((stackActionQuotientTotalMap H α).map g).fiber).app l))
    (d ≫ k' ≫ K.map ((Pseudofunctor.Grothendieck.map α).map
      ((Functor.Fiber.fiberInclusion.map g.fiber).app l))) := by
  have aux : ∀ {a b a' b' : B.action.Grothendieck} (_ : a = a') (_ : b = b')
      (i : y ⟶ K.obj a) (j : y ⟶ K.obj a') (_ : HEq i j)
      (f : a ⟶ b) (g : a' ⟶ b') (_ : HEq f g),
      HEq (d ≫ i ≫ K.map f) (d ≫ j ≫ K.map g) := by
    rintro a b _ _ rfl rfl i j hij f g hfg
    rw [eq_of_heq hij, eq_of_heq hfg]
  let r := (schemeActionLabelsMap H ((torsorTotalSpace H).map g.base)).obj l
  exact aux (stackActionQuotientTotalMap_obj_val H α v l)
    (stackActionQuotientTotalMap_obj_val H α w r) k k' hk _ _
    (stackActionQuotientTotalMap_fiber_app H α g l)

end HodgeAtoms.Stack
