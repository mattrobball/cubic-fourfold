module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_canonical.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_post_component.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_cocone_post_square {S : Scheme.{0}} {H : Grp (Over S)}
    {F J : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj H) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj H) J}
    (α : A.action ⟶ B.action)
    {v w : StackActionQuotientTotal H A} (g : v ⟶ w)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj v.base))
    {D : Type*} [Category* D] (K : B.action.Grothendieck ⥤ D)
    {x y : D} (d : x ⟶ y)
    (r : SchemeActionLabels H ((torsorTotalSpace H).obj w.base))
    (a : r ⟶ (schemeActionLabelsMap H ((torsorTotalSpace H).map g.base)).obj l)
    (i : x ⟶ K.obj (((stackActionQuotientTotalMap H α).obj w).fiber.val.obj r))
    (k : y ⟶ K.obj (((stackActionQuotientTotalMap H α).obj v).fiber.val.obj l))
    (h : i ≫ K.map (((stackActionQuotientTotalMap H α).obj w).fiber.val.map a) =
      d ≫ k ≫ K.map ((Functor.Fiber.fiberInclusion.map
      ((stackActionQuotientTotalMap H α).map g).fiber).app l)) :
    let L := Pseudofunctor.Grothendieck.map α ⋙ K
    (i ≫ eqToHom (congrArg K.obj (stackActionQuotientTotalMap_obj_val H α w r))) ≫
      L.map (w.fiber.val.map a) =
    d ≫ (k ≫ eqToHom (congrArg K.obj (stackActionQuotientTotalMap_obj_val H α v l))) ≫
      L.map ((Functor.Fiber.fiberInclusion.map g.fiber).app l) := by
  intro L
  have aux : ∀ {p q p' q' : B.action.Grothendieck} (hp : p = p') (_ : q = q')
      (j : x ⟶ K.obj p) (f : p ⟶ q) (f' : p' ⟶ q') (_ : HEq f f'),
      HEq (j ≫ K.map f) ((j ≫ eqToHom (congrArg K.obj hp)) ≫ K.map f') := by
    rintro p q _ _ rfl rfl j f f' hf
    simp only [eq_of_heq hf, eqToHom_refl, Category.comp_id]
    exact HEq.rfl
  let r' := (schemeActionLabelsMap H ((torsorTotalSpace H).map g.base)).obj l
  have left := aux (stackActionQuotientTotalMap_obj_val H α w r)
    (stackActionQuotientTotalMap_obj_val H α w r') i _ _
    (stackActionQuotientTotalMap_obj_map H α w a)
  have right := contact_cocone_post_component α g l K d k
    (k ≫ eqToHom (congrArg K.obj (stackActionQuotientTotalMap_obj_val H α v l)))
    (comp_eqToHom_heq _ _).symm
  exact eq_of_heq (left.symm.trans ((heq_of_eq h).trans right))

end HodgeAtoms.Stack
