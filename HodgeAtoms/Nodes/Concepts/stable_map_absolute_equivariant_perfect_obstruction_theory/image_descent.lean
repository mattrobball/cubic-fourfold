module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.strict_triple
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.strict_cocycle
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.strict_unit
public import HodgeAtoms.Nodes.Concepts.dm_action_direct_image_marker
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

local notation "Sq[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The marked direct image of a descent satisfies both action laws
if the multiplication vertex comparison is monic and the image is quasi-coherent. -/
theorem exists_directImageDescent
    (hZ : IsDeligneMumford (tripDom (G := G) C.toBase))
    (hW : IsDeligneMumford (tripDom (G := G) M.toBase))
    (D : EquivariantActionGroupoidDescent S G hC actC K hGC
      (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _))
    (cy : actM.faceDrop.vcomp actM.smul = (actM.assoc.vcomp actM.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor G M))
    [IsIso (nodalCartesianDerivedComparison sq.projection hC hM hGC hGM K)]
    [IsIso (nodalCartesianDerivedComparison sq.action hC hM hGC hGM K)]
    (hm : ∀ (r : StackInGroupoids.Hom (tripDom (G := G) C.toBase) (tripDom (G := G) M.toBase))
      (V : Sq[(tripDom (G := G) C.toBase).toSchPseudofunctor;
        actC.mulWhisker.vcomp actC.smul, r; π, actM.mulWhisker.vcomp actM.smul]),
      Mono (nodalCartesianDerivedComparison V hC hM hZ hW K))
    (hq : IsDmSmallQcoh hM
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hC)).obj K)) :
    ∃ E : EquivariantActionGroupoidDescent S G hM actM
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hC)).obj K)
        hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      E.descentIso = (dmActionDirectImageMarker m hC hM hGC hGM sq K D.descentIso).val := by
  let z := dmActionDirectImageMarker m hC hM hGC hGM sq K D.descentIso
  refine ⟨{ quasicoherent := hq, descentIso := z.val, faceDropAction := cy,
            descentCocycle := ?_, descentUnit := ?_ }, rfl⟩
  · have hd := D.descentCocycle
    dsimp only at hd ⊢
    rw [actionGroupoidCocycleIso_eq] at hd ⊢
    obtain ⟨r, t₀, hv, d₀, d₁, d₂, t₁, t₂⟩ := m.exists_strictTripleMap
    exact nodalCartesianDerivedComparison_strictCocycle sq.projection sq.action
      sq.projection_cell sq.action_cell d₀ t₀ d₁ t₁ d₂ t₂ hv
      actC.faceDrop_snd actM.faceDrop_snd rfl rfl actC.mulWhisker_snd actM.mulWhisker_snd rfl rfl
      D.faceDropAction.symm cy.symm actC.mul_smul.symm actM.mul_smul.symm
      hC hM hGC hGM hZ hW K D.descentIso z.val z.property (hm r) hd
  · have hd := D.descentUnit
    dsimp only at hd ⊢
    rw [actionGroupoidUnitIso_eq] at hd ⊢
    exact nodalCartesianDerivedComparison_strictUnit sq.projection sq.action
      sq.projection_cell sq.action_cell m.unitMap_onProduct
      actC.unitMap_snd actC.one_smul actM.unitMap_snd actM.one_smul
      hC hM hGC hGM K D.descentIso z.val z.property hd

end HodgeAtoms
