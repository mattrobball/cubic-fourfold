module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.represented_stack_identity_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.def.chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.instIsHomLiftCoGrothendieckOverTotalProjIdValHomEqObj
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local instance] CategoryTheory.uliftCategory

/-- Given the mark of the classified torsor at the identity of B, every
test of B gives a natural arrow to that torsor over the actual test map. -/
@[blueprint "classified_torsor_test_arrow"]
def classifiedTorsorTestArrow {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom]
    {B : Over S} (t : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (b : StackInGroupoids.Hom (schemeStack B.left) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (mark : (b.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom t)) :
    let D := (schemeStack B.left).toSchPseudofunctor
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let L := map b ⋙ sliceExtensionTotalComparison H
    {u : L ⟶ (Functor.const D.CoGrothendieck).obj (⟨B, t⟩ : H.CoGrothendieck) //
      ∀ x, (totalProj H).IsHomLift (show x.base ⟶ B.left from x.fiber.down.as) (u.app x)} := by
  intro D H L
  let pt : D.CoGrothendieck := ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
  let terminal := representedStackIdentityTerminal B.left
  let k (x : D.CoGrothendieck) : x ⟶ pt := terminal.val.from x
  have wk {x y : D.CoGrothendieck} (f : x ⟶ y) : f ≫ k y = k x := terminal.val.hom_ext _ _
  let m : L.obj pt ⟶ (⟨B, t⟩ : H.CoGrothendieck) := mark.hom.1
  let u : L ⟶ (Functor.const D.CoGrothendieck).obj (⟨B, t⟩ : H.CoGrothendieck) :=
    { app := fun x => L.map (k x) ≫ m
      naturality := by
        intro x y f
        change L.map f ≫ L.map (k y) ≫ m = (L.map (k x) ≫ m) ≫ 𝟙 _
        rw [← Category.assoc, ← L.map_comp, wk, Category.comp_id] }
  refine ⟨u, ?_⟩
  intro x
  let a := (map b).map (k x)
  have hfiber : (totalProj H).IsHomLift (𝟙 x.base) a.fiber.1 := a.fiber.2
  have first : (totalProj H).IsHomLift (show x.base ⟶ B.left from x.fiber.down.as) (L.map (k x)) := by
    rw [← terminal.property x]
    exact IsHomLift.comp_lift_id_left (totalProj H) a.base _ a.fiber.1
  have last : (totalProj H).IsHomLift (𝟙 B.left) m := mark.hom.2
  exact IsHomLift.comp_lift_id_right (totalProj H) x.fiber.down.as (L.map (k x)) m

end HodgeAtoms.Stack
