module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {C M : StackOver S}
variable {π : StackInGroupoids.Hom C.X M.X}
variable {actC : DmStackGroupAction (G := G) C.X C.toBase}
variable {actM : DmStackGroupAction (G := G) M.X M.toBase}
variable (m : EquivariantDmStackMorphism C.X M.X C.toBase M.toBase π actC actM)

variable (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
variable (hGC : IsDeligneMumford (groupSchemeActionProduct G C).X)
variable (hGM : IsDeligneMumford (groupSchemeActionProduct G M).X)
variable (sq : DmActionCartesianSquares m)
variable (K : DerivedCategory.{u + 1} (DifferentialStackModules C.X))

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

/-- Push a specified comparison on the coefficient to the base. Its defining
square uses the actual mates for projection and action and holds on the full product. -/
@[blueprint "dm_action_direct_image_marker"]
def dmActionDirectImageMarker
    (l : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor G C) hC hGC).obj K ≅
      (dmStackDerivedPullback actC.smul hC hGC).obj K)
    [IsIso (nodalCartesianDerivedComparison sq.projection hC hM hGC hGM K)]
    [IsIso (nodalCartesianDerivedComparison sq.action hC hM hGC hGM K)] :
    let Rπ := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hC)
    let Rπ' := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism m.onProduct hGM hGC)
    {j : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor G M) hM hGM).obj
          (Rπ.obj K) ≅ (dmStackDerivedPullback actM.smul hM hGM).obj (Rπ.obj K) //
      j.hom ≫ nodalCartesianDerivedComparison sq.action hC hM hGC hGM K =
        nodalCartesianDerivedComparison sq.projection hC hM hGC hGM K ≫ Rπ'.map l.hom} := by
  let Rπ' := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism m.onProduct hGM hGC)
  let cp := nodalCartesianDerivedComparison sq.projection hC hM hGC hGM K
  let ca := nodalCartesianDerivedComparison sq.action hC hM hGC hGM K
  exact ⟨asIso cp ≪≫ Rπ'.mapIso l ≪≫ (asIso ca).symm, by simp [cp, ca, Rπ']⟩

end HodgeAtoms
