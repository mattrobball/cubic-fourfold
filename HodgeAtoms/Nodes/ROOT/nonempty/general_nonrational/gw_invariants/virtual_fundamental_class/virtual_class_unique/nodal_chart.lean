module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lifted_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chartwise.common_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.prestable_sections
public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

theorem projection_cell_nodal_chart
    {M : StackOver (Spec (.of ℂ))} {U B : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M.X)
    (p p' : St M.X ⟶ St B)
    (δ : (π ≫ p : St U ⟶ St B) ≅ π ≫ p')
    (hB : IsAlgebraicStack B)
    (C : NodalSchemeChart π) (s : C.base ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s]
    (hp : ∀ (k : Type) [Field k] [IsAlgClosed k],
      let T : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec (.of k))⟩
      ∀ (x y : (St U).obj T)
        (a : (π.app T).toFunctor.obj x ⟶ (π.app T).toFunctor.obj y),
        (p.app T).toFunctor.map a ≫ (δ.hom.as.app T).toNatTrans.app y =
          (δ.hom.as.app T).toNatTrans.app x ≫ (p'.app T).toFunctor.map a)
    (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x y : (St U).obj T)
    (a : (π.app T).toFunctor.obj x ≅ (π.app T).toFunctor.obj y)
    (t : (St (schemeStack C.base)).obj T)
    (e : (π.app T).toFunctor.obj y ≅ (C.toBase.app T).toFunctor.obj t) :
    (p.app T).toFunctor.map a.hom ≫ (δ.hom.as.app T).toNatTrans.app y =
      (δ.hom.as.app T).toNatTrans.app x ≫ (p'.app T).toFunctor.map a.hom := by
  obtain ⟨c, hc⟩ := projection_cell_transfer C.cartesian.comm p p' δ
  let := C.prestable
  refine projection_cell_lifted C.cartesian p p' δ T ?_ x y a t e
  intro z w i
  apply (hc T z w i).mp
  revert i
  rw [eq_schemePt_objEquiv (V := C.curve) T.as z, eq_schemePt_objEquiv (V := C.curve) T.as w]
  intro i
  refine prestable_chart_cell_spread hB s C.family (C.toBase ≫ p) (C.toBase ≫ p') c
    ?_ _ _ ?_ i
  · intro k hk ha u v L j
    exact (hc L (schemePt u) (schemePt v) j).mpr (hp k _ _ _)
  · rw [schemeStackMap_obj_schemePt, schemeStackMap_obj_schemePt] at i
    exact eq_of_hom_schemePt i

end HodgeAtoms.Stack
