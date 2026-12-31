module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.grothendieck_iso

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

namespace Stack

universe u

/-- The fibre of the image of an object under an equivariant total map is given by postcomposing
the equivariant map functor. -/
theorem totalMap_obj_fiber_eq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (c : A.action ⟶ B.action)
    (y : StackActionQuotientTotal G A) :
    ((stackActionQuotientTotalMap G c).obj y).fiber =
      (coherentEquivariantMapsPostcomp G c ((torsorTotalSpace G).obj y.base)).obj y.fiber := by
  dsimp only [stackActionQuotientTotalMap, Pseudofunctor.CoGrothendieck.map]
  simp only [Pseudofunctor.mapNatTrans_app, Functor.toPseudofunctor'_map, Functor.id_map,
    Functor.whiskerLeft_app, Functor.op_obj, Opposite.unop_op]
  dsimp only [Quiver.Hom.toLoc]
  rw [coherentEquivariantMapsFunctorMap_app_toFunctor]

/-- Evaluating the fibre functor of an equivariant total map at a labelled point applies the
induced Grothendieck map. -/
theorem totalMap_obj_fiber_obj {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (c : A.action ⟶ B.action)
    (y : StackActionQuotientTotal G A)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    ((stackActionQuotientTotalMap G c).obj y).fiber.val.obj l =
      (Pseudofunctor.Grothendieck.map c).obj (y.fiber.val.obj l) := by
  rw [totalMap_obj_fiber_eq G c y]
  rfl

/-- On morphisms of labelled points, the fibre functor of an equivariant total map is
heterogeneously equal to applying the induced Grothendieck map. -/
theorem totalMap_obj_fiber_map_heq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (c : A.action ⟶ B.action)
    (y : StackActionQuotientTotal G A)
    {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : l ⟶ l') :
    HEq (((stackActionQuotientTotalMap G c).obj y).fiber.val.map a)
      ((Pseudofunctor.Grothendieck.map c).map (y.fiber.val.map a)) := by
  have hMap : ∀ {F1 F2 : CoherentEquivariantMaps G B ((torsorTotalSpace G).obj y.base)}
      (h : F1 = F2), HEq (F1.val.map a) (F2.val.map a) := by
    rintro F1 _ rfl
    exact HEq.rfl
  exact (hMap (totalMap_obj_fiber_eq G c y)).trans HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the fibre component of an equivariant total map on a morphism at a labelled point
is heterogeneously equal to applying the induced Grothendieck map. -/
theorem totalMap_map_fiber_app_heq {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}
    (c : A.action ⟶ B.action)
    {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)) :
    HEq ((Functor.Fiber.fiberInclusion.map ((stackActionQuotientTotalMap G c).map m).fiber).app l)
      ((Pseudofunctor.Grothendieck.map c).map
        ((Functor.Fiber.fiberInclusion.map m.fiber).app l)) := by
  have hComp : ∀ {F1 F2 : CoherentEquivariantMaps G B ((torsorTotalSpace G).obj y.base)}
      (h : F1 = F2) {X : B.action.Grothendieck} (φ : X ⟶ F1.val.obj l),
      HEq (φ ≫ (Functor.Fiber.fiberInclusion.map (eqToHom h)).app l) φ := by
    rintro F1 _ rfl X φ
    rw [eqToHom_refl, Functor.Fiber.fiberInclusion.map_id, NatTrans.id_app]
    exact heq_of_eq (Category.comp_id φ)
  have hApp : ∀ {F1 F2 : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj y.base) ⥤
        CoherentEquivariantMaps G B ((torsorTotalSpace G).obj y.base)}
      (hF : F1 = F2),
      HEq ((Functor.Fiber.fiberInclusion.map (F1.map m.fiber)).app l)
        ((Functor.Fiber.fiberInclusion.map (F2.map m.fiber)).app l) := by
    rintro F1 _ rfl
    exact HEq.rfl
  dsimp only [stackActionQuotientTotalMap]
  rw [Pseudofunctor.CoGrothendieck.map_map_fiber, Functor.map_comp, NatTrans.comp_app,
    Pseudofunctor.mapNatTrans_naturality]
  obtain ⟨h, hh⟩ := idCat_isoMapOfCommSq_hom_app
    (CommSq.mk ((Functor.whiskerLeft (torsorTotalSpace G).op
      (coherentEquivariantMapsFunctorMap G c)).naturality m.base.op)).toLoc y'.fiber
  rw [hh]
  refine (hComp h _).trans ?_
  have hF : (((𝟭 Cat).toPseudofunctor'.mapNatTrans
        (Functor.whiskerLeft (torsorTotalSpace G).op
          (coherentEquivariantMapsFunctorMap G c))).app ⟨op y.base⟩).toFunctor =
      coherentEquivariantMapsPostcomp G c ((torsorTotalSpace G).obj y.base) := by
    simp only [Pseudofunctor.mapNatTrans_app, Functor.toPseudofunctor'_map, Functor.id_map,
      Functor.whiskerLeft_app, Functor.op_obj, Opposite.unop_op]
    dsimp only [Quiver.Hom.toLoc]
    exact coherentEquivariantMapsFunctorMap_app_toFunctor G c (op ((torsorTotalSpace G).obj y.base))
  exact (hApp hF).trans HEq.rfl

end Stack

end HodgeAtoms

end
