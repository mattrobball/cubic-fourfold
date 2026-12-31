module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.evaluation.total_map

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v u u' w'

/-- Transport an intertwining equation from a composite functor `E ⋙ F` to the
functor `E` itself, over arbitrary functors: the comparison for the composite
satisfies the equation for `E` after applying `Pseudofunctor.Grothendieck.map`. -/
theorem compare_intertwines_step {S : Scheme.{u}} (G : Grp (Over S))
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H} (q : A.action ⟶ B.action)
    {D : Type u'} [Category.{v} D] (K : B.action.Grothendieck ⥤ D)
    {D' : Type w'} [Category.{v} D'] (K' : D ⥤ D')
    {T : Type*} [Category* T] (E : T ⥤ StackActionQuotientTotal G A) (t : T)
    {z : D} (l : SchemeActionLabels G ((torsorTotalSpace G).obj (E.obj t).base))
    (χ : z ⟶ K.obj (((E ⋙ stackActionQuotientTotalMap G q).obj t).fiber.val.obj l))
    (r : ∀ _m : t ⟶ t, z ⟶ z)
    (hm : ∀ (m : t ⟶ t)
      (a : l ⟶ (schemeActionLabelsMap G
          ((torsorTotalSpace G).map ((E ⋙ stackActionQuotientTotalMap G q).map m).base)).obj l),
      r m ≫ χ ≫ K.map ((Functor.Fiber.fiberInclusion.map
            ((E ⋙ stackActionQuotientTotalMap G q).map m).fiber).app l) =
        χ ≫ K.map (((E ⋙ stackActionQuotientTotalMap G q).obj t).fiber.val.map a)) :
    ∃ χ' : z ⟶ K.obj ((Pseudofunctor.Grothendieck.map q).obj ((E.obj t).fiber.val.obj l)),
      HEq (K'.map χ') (K'.map χ) ∧
      ∀ (m : t ⟶ t)
        (a : l ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (E.map m).base)).obj l),
        r m ≫ χ' ≫ K.map ((Pseudofunctor.Grothendieck.map q).map
            ((Functor.Fiber.fiberInclusion.map (E.map m).fiber).app l)) =
          χ' ≫ K.map ((Pseudofunctor.Grothendieck.map q).map ((E.obj t).fiber.val.map a)) := by
  obtain ⟨χ', hb', hm'⟩ := totalMap_label_transport G q K K' (E.obj t) l χ
  exact ⟨χ', hb', fun m a => hm' (E.map m) (r m) (hm m) a⟩

end HodgeAtoms.Stack
