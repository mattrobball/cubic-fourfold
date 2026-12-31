module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.instIsHomLiftCoGrothendieckOverTotalProjIdValHomEqObj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map mapCompIso)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] quotientSlice stackActionQuotientSlicePresentation

/-- On the total category of the mixed stage the equivariant map's actual
torsor and the classified torsor agree naturally over each underlying test. -/
@[blueprint "mixed_stage_torsor_total_comparison"]
theorem mixedStageTorsorTotalComparison {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {B : StackOver S} (b : StackOver.Hom B (quotientStackOver G.X (Over.mk (𝟙 S)))) :
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let l := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left b.left
    let r := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left b.left
    let c := sliceExtensionTotalComparison P.1
    ∃ e : map l ⋙ c ⋙ P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
        map r ⋙ map b.left ⋙ sliceExtensionTotalComparison H,
      ∀ x, (totalProj H).IsHomLift (𝟙 x.base) (e.hom.app x) := by
  intro P H q l r c
  obtain ⟨i, hi⟩ := stackActionQuotientForgetTorsorMarking G X A
  let cell := twoFibreProductComm.{u, u + 1} q.left b.left
  let j := NatIso.ofComponents (totalModificationComponent cell)
    (fun f => totalModificationComponent_naturality cell f)
  let θ := (mapCompIso l q.left).symm ≪≫ j ≪≫ mapCompIso r b.left
  let t := sliceExtensionTotalComparison H
  let e := Functor.isoWhiskerLeft (map l) i.symm ≪≫ Functor.isoWhiskerRight θ t
  refine ⟨e, ?_⟩
  intro x
  let y := (map l).obj x
  let z := (c.obj y).base
  let p := Pseudofunctor.CoGrothendieck.forget H
  have : p.IsHomLift (𝟙 z) (i.app y).hom := hi y
  have : p.IsHomLift (𝟙 z) (i.inv.app y) := IsHomLift.lift_id_inv p z (i.app y)
  have hy : z.left = x.base := y.fiber.2
  have left : (totalProj H).IsHomLift (𝟙 x.base) (i.inv.app y) := by
    rw [← hy]
    let m := i.inv.app y
    apply IsHomLift.of_fac' (totalProj H) _ _ (congrArg Over.left (IsHomLift.domain_eq p (𝟙 z) m))
      (congrArg Over.left (IsHomLift.codomain_eq p (𝟙 z) m))
    change (Over.forget S).map (p.map m) = _
    rw [IsHomLift.fac' p (𝟙 z) m]
    simp
  let a := θ.hom.app x
  have base : a.base = 𝟙 x.base := by
    change 𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base = 𝟙 x.base
    simp
  have hfiber : (totalProj H).IsHomLift (𝟙 x.base) a.fiber.1 := a.fiber.2
  have right : (totalProj H).IsHomLift (𝟙 x.base) (t.map a) := by
    rw [← base]
    exact IsHomLift.comp_lift_id_left (totalProj H) a.base _ a.fiber.1
  exact IsHomLift.comp_of_lift_id (totalProj H) x.base (i.inv.app y) (t.map a)

end HodgeAtoms.Stack
