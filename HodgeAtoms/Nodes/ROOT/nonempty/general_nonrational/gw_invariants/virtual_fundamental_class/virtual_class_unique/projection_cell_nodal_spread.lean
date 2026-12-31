module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.nodal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.finite_type_atlas_local_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.nodal_chart_local_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projection_cell_local_image
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- For a morphism from a DM stack to a separated finite type complex DM stack admitting affine nodal scheme charts, suppose a cell comparing two composites to an algebraic stack is natural over all arrows between projected geometric points. Then this holds over all test schemes. -/
theorem projection_cell_nodal_spread
    {M : StackOver (Spec (.of ℂ))} {U B : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M.X)
    (p p' : St M.X ⟶ St B)
    (δ : (π ≫ p : St U ⟶ St B) ≅ π ≫ p')
    (hM : IsSeparatedDMFiniteType M) (hU : IsDeligneMumford U) (hB : IsAlgebraicStack B)
    (hc : hasAffineNodalSchemeCharts π)
    (hp : ∀ (k : Type) [Field k] [IsAlgClosed k],
      let T : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec (.of k))⟩
      ∀ (x y : (St U).obj T)
        (a : (π.app T).toFunctor.obj x ⟶ (π.app T).toFunctor.obj y),
        (p.app T).toFunctor.map a ≫ (δ.hom.as.app T).toNatTrans.app y =
          (δ.hom.as.app T).toNatTrans.app x ≫ (p'.app T).toFunctor.map a) :
    ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x y : (St U).obj T)
        (a : (π.app T).toFunctor.obj x ⟶ (π.app T).toFunctor.obj y),
        (p.app T).toFunctor.map a ≫ (δ.hom.as.app T).toNatTrans.app y =
          (δ.hom.as.app T).toNatTrans.app x ≫ (p'.app T).toFunctor.map a := by
  let P := fun (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St M.X).obj T) =>
      ∀ (x y : (St U).obj T) (a : (π.app T).toFunctor.obj x ⟶ (π.app T).toFunctor.obj y),
        ((π.app T).toFunctor.obj y ≅ z) →
        (p.app T).toFunctor.map a ≫ (δ.hom.as.app T).toNatTrans.app y =
          (δ.hom.as.app T).toNatTrans.app x ≫ (p'.app T).toFunctor.map a
  have hl := projection_cell_local_image π p p' δ
  obtain ⟨_, A, _, hf⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).mp hM.2.2
  have hall : ∀ T z, P T z := by
    refine finite_type_atlas_local_image A P hl (nodal_chart_local_image π hc A hf P hl ?_)
    intro C s hs T z t i x y a j
    exact projection_cell_nodal_chart π p p' δ hB C s hp T x y (asIso a) t (j ≪≫ i)
  intro T x y a
  exact hall T _ x y a (Iso.refl _)

end HodgeAtoms.Stack
