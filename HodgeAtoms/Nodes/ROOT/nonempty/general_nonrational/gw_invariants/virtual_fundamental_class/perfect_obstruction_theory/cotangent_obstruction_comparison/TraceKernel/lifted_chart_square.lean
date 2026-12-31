module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))

theorem traceKernel_lifted_chart_square {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.hom)
    (A : Charts X) :
    let invB := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let A' := invB.choose.functor.obj A
    let c := invB.choose_spec.choose_spec.choose_spec.choose
    let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
    Nonempty (Cell(schemeStack A.U, ofAlgSpace X'; A.toX.vcomp (algebraicSpaceStackMap j), (schemeStackMap jA).vcomp A'.toX)) := by
  intro invB A' c jA
  let v := invB.choose_spec.choose
  let v' := invB.choose_spec.choose_spec.choose
  have hv := invB.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hv' := invB.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hc := invB.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hjA : AlgSpace.ofScheme.map jA = A.chart.inv ≫ c.app A ≫ A'.chart.hom :=
    AlgSpace.ofScheme.map_preimage _
  have hmain : A.chart.inv ≫ v.app A ≫ j =
      AlgSpace.ofScheme.map jA ≫ A'.chart.inv ≫ v'.app A' := by
    rw [hjA]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [(hc A).w]
  refine ⟨eqToIso (strongTrans_eq_of_pt (P := X'.obj) fun T x => ?_)⟩
  have hsec := congrArg (fun t => t.hom.app (op T) (pt (yoneda.obj A.U) x)) hmain
  have hpt : (homOfStrongTrans (A.toX.vcomp (algebraicSpaceStackMap j))).app (op T)
        (pt (yoneda.obj A.U) x) =
      (homOfStrongTrans ((schemeStackMap jA).vcomp A'.toX)).app (op T)
        (pt (yoneda.obj A.U) x) := by
    change ((A.chart.inv.hom ≫ homOfStrongTrans A.object.v) ≫ j.hom).app (op T)
        (pt (yoneda.obj A.U) x) =
      (yoneda.map jA ≫ (A'.chart.inv.hom ≫ homOfStrongTrans A'.object.v)).app (op T)
        (pt (yoneda.obj A.U) x)
    rw [← hv A, ← hv' A', ← AlgSpace.ofScheme_map_hom]
    exact hsec
  exact hpt

end HodgeAtoms.Stack
