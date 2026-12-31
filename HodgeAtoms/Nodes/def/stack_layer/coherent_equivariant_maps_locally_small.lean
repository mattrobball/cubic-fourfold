module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

/-- The category of coherent equivariant maps from a fixed scheme with action to a coherent
action on groupoid fibers is locally small in the universe of scheme morphisms: a morphism
is determined by its component at the identity labelled point. -/
@[blueprint "coherent_equivariant_maps_locally_small"]
theorem coherentEquivariantMaps_locallySmall {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (Q : Mod (Over S) G.X) :
    LocallySmall.{u} (CoherentEquivariantMaps G A Q) := by
  constructor
  intro x y
  set o : SchemeActionLabels G Q :=
    ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op Q.X), ⟨⟨𝟙 Q.X⟩⟩⟩ with ho
  refine small_of_injective (f := fun α : x ⟶ y =>
    (Functor.Fiber.fiberInclusion.map α).app o) ?_
  intro α β h
  set α' := Functor.Fiber.fiberInclusion.map α with hα'
  set β' := Functor.Fiber.fiberInclusion.map β with hβ'
  have h' : α'.app o = β'.app o := h
  let π := Pseudofunctor.Grothendieck.forget A.action
  let L := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj π
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
  have : L.IsHomLift (𝟙 b) α' := α.property
  have : L.IsHomLift (𝟙 b) β' := β.property
  have hp := (IsHomLift.fac' L (𝟙 b) α').trans (IsHomLift.fac' L (𝟙 b) β').symm
  have hb : ∀ p : SchemeActionLabels G Q, (α'.app p).base = (β'.app p).base := fun p =>
    congrArg (fun t => NatTrans.app t p) hp
  apply Functor.Fiber.hom_ext
  refine NatTrans.ext (funext fun p => ?_)
  obtain ⟨⟨b₀, f₀⟩, pt⟩ := p
  have hθ : Nonempty (o ⟶ ⟨⟨b₀, f₀⟩, pt⟩) := by
    refine ⟨⟨⟨pt.down.as.op, (1 : (yonedaGrp.obj G).obj b₀)⟩, Discrete.eqToHom ?_⟩⟩
    change (1 : b₀.unop ⟶ G.X) • (pt.down.as ≫ 𝟙 Q.X) = pt.down.as
    simp only [one_smul]
    exact Category.comp_id _
  obtain ⟨θ⟩ := hθ
  have hn : x.val.map θ ≫ α'.app ⟨⟨b₀, f₀⟩, pt⟩ =
      x.val.map θ ≫ β'.app ⟨⟨b₀, f₀⟩, pt⟩ :=
    (α'.naturality θ).trans ((congrArg (· ≫ y.val.map θ) h').trans (β'.naturality θ).symm)
  have : IsGroupoid (A.action.obj ⟨(x.val.obj ⟨⟨b₀, f₀⟩, pt⟩).base⟩) :=
    HodgeAtoms.action_fiber_isGroupoid A hF (x.val.obj ⟨⟨b₀, f₀⟩, pt⟩).base
  exact HodgeAtoms.groth_cancel (x.val.map θ) _ _ (hb ⟨⟨b₀, f₀⟩, pt⟩) hn

end HodgeAtoms.Stack
