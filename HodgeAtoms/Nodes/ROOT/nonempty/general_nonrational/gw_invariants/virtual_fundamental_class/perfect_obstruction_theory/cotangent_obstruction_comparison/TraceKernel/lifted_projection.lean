module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_compare
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))

theorem traceKernel_lifted_projection {X : AlgSpace.{u}} {T : Scheme.{u}}
    (π : X ⟶ AlgSpace.ofScheme.obj T) (A : Charts X)
    {Q : StackInGroupoids.{u}} (r : StackInGroupoids.Hom (ofAlgSpace X) Q)
    (s : StackInGroupoids.Hom Q (schemeStack T))
    (e : Cell(ofAlgSpace X, schemeStack T; r.vcomp s, algebraicSpaceStackMap π)) :
    let d := schemeChartToBase A (algebraicSpaceStackMap π)
    Nonempty (Cell(schemeStack A.U, schemeStack T; (A.toX.vcomp r).vcomp s, schemeStackMap d)) := by
  intro d
  have heq : A.toX.vcomp (algebraicSpaceStackMap π) = schemeStackMap d := by
    apply strongTrans_eq_of_pt
    intro S x
    obtain ⟨⟨y⟩⟩ := x
    have hmap : yoneda.map d =
        homOfStrongTrans (A.toX.vcomp (algebraicSpaceStackMap π)) :=
      yoneda.map_preimage _
    have hpt := congrArg (fun k => k.app (op S) y) hmap
    exact hpt.symm
  exact ⟨Pseudofunctor.StrongTrans.associator A.toX r s ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) A.toX e ≪≫ eqToIso heq⟩

end HodgeAtoms.Stack
