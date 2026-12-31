module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift

/-! # Composites in the total category of the action quotient, at a label

The fibre part of a composite is computed for the total category of an arbitrary strict diagram and
then read at a labelled point; nothing about the concrete diagram is unfolded. -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v₁ v₂ u₁ u₂ v₃ u₃

/-- Fibre part of the image of a composite in the total category of a strict diagram, seen through
a functor `Φ` out of the first fibre; `x` is any name of the image of the second fibre part. -/
private theorem strictTotal_map_comp_fiber {C : Type u₃} [Category.{v₃} C]
    (K : Cᵒᵖ ⥤ Cat.{v₂, u₂}) {T : Type u₁} [Category.{v₁} T]
    (J : T ⥤ (strictPseudofunctor K).CoGrothendieck) {t₁ t₂ t₃ : T} (m₁ : t₁ ⟶ t₂) (m₂ : t₂ ⟶ t₃)
    {Z : Type*} [Category* Z] (Φ : K.obj (op (J.obj t₁).base) ⥤ Z)
    (x) (hx : x = Φ.map ((K.map (J.map m₁).base.op).toFunctor.map (J.map m₂).fiber)) (e) :
    Φ.map (J.map (m₁ ≫ m₂)).fiber = Φ.map (J.map m₁).fiber ≫ x ≫ eqToHom e := by
  subst hx
  exact strictPseudofunctor_map_comp_fiber K (J.map m₁) (J.map m₂) (J.map (m₁ ≫ m₂))
    (J.map_comp m₁ m₂) Φ e

/-- For a functor `J` into the total category of the action quotient, the fibre part of the image
of a composite at a label is the composite of the fibre parts, the second one taken at the
transported label. -/
@[blueprint "stack_action_quotient_total_comp_label"]
theorem stackActionQuotientTotal_map_comp_label {S : Scheme.{u}} {H : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj H) F} {T : Type u₁} [Category.{v₁} T]
    (J : T ⥤ StackActionQuotientTotal H B) {Z : Type u₂} [Category.{v₂} Z]
    (Ψ : B.action.Grothendieck ⥤ Z) {t₁ t₂ t₃ : T} (m₁ : t₁ ⟶ t₂) (m₂ : t₂ ⟶ t₃)
    (l : SchemeActionLabels H ((torsorTotalSpace H).obj (J.obj t₁).base))
    (hl : (schemeActionLabelsMap H ((torsorTotalSpace H).map (J.map m₂).base)).obj
        ((schemeActionLabelsMap H ((torsorTotalSpace H).map (J.map m₁).base)).obj l) =
      (schemeActionLabelsMap H ((torsorTotalSpace H).map (J.map (m₁ ≫ m₂)).base)).obj l) :
    Ψ.map ((Functor.Fiber.fiberInclusion.map (J.map (m₁ ≫ m₂)).fiber).app l) =
      Ψ.map ((Functor.Fiber.fiberInclusion.map (J.map m₁).fiber).app l) ≫
        Ψ.map ((Functor.Fiber.fiberInclusion.map (J.map m₂).fiber).app
          ((schemeActionLabelsMap H ((torsorTotalSpace H).map (J.map m₁).base)).obj l)) ≫
        eqToHom (congrArg (fun p => Ψ.obj ((J.obj t₃).fiber.val.obj p)) hl) :=
  strictTotal_map_comp_fiber ((torsorTotalSpace H).op ⋙ coherentEquivariantMapsFunctor H B)
    J m₁ m₂ (Functor.Fiber.fiberInclusion ⋙ (evaluation _ _).obj l ⋙ Ψ)
    (Ψ.map ((Functor.Fiber.fiberInclusion.map (J.map m₂).fiber).app
      ((schemeActionLabelsMap H ((torsorTotalSpace H).map (J.map m₁).base)).obj l))) rfl
    (congrArg (fun p => Ψ.obj ((J.obj t₃).fiber.val.obj p)) hl)

end HodgeAtoms.Stack
