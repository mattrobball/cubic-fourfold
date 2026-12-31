module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.line_cocycle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.strict_triple
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.derived_reduction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)

variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {C M : StackOver S}
variable {π : StackInGroupoids.Hom C.X M.X}
variable {actC : DmStackGroupAction (G := G) C.X C.toBase}
variable {actM : DmStackGroupAction (G := G) M.X M.toBase}

/-- The dualizing line of an equivariant nodal curve, placed in degree minus
one, descends to the action groupoid. Its descent isomorphism is the one
determined by the line comparisons along the projection and action squares. -/
theorem nodalShiftedLineDescent_exists
    (m : EquivariantDmStackMorphism C.X M.X C.toBase M.toBase π actC actM)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hGC : IsDeligneMumford (groupSchemeActionProduct G C).X)
    (hGM : IsDeligneMumford (groupSchemeActionProduct G M).X)
    (hZ : IsDeligneMumford (tripDom (G := G) C.toBase))
    (hW : IsDeligneMumford (tripDom (G := G) M.toBase))
    (sq : DmActionCartesianSquares m)
    (cx : actC.faceDrop.vcomp actC.smul = (actC.assoc.vcomp actC.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor G C))
    (cy : actM.faceDrop.vcomp actM.smul = (actM.assoc.vcomp actM.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor G M))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hπ : hasAffineNodalSchemeCharts π) (hp : hasAffineNodalSchemeCharts m.onProduct) :
    ∃ E : EquivariantActionGroupoidDescent S G hC actC
        ((Shift[C.X]).obj (system.descent π hC hM hπ).data.line)
        hGC (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _),
      E.descentIso.hom ≫ shiftedLinePullback E[actC.smul,hC,hGC] _ _
          (system.lineBaseChange sq.action hC hM hGC hGM hπ hp).hom =
        shiftedLinePullback E[groupSchemeActionProjectionPseudofunctor G C,hC,hGC] _ _
          (system.lineBaseChange sq.projection hC hM hGC hGM hπ hp).hom := by
  have hi := (system.descent π hC hM hπ).data.invertible
  have hL : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing C.X.toSchPseudofunctor))
      (system.descent π hC hM hπ).data.line := by
    have := hi
    exact ⟨inferInstance, inferInstance⟩
  have := shiftedLinePullback_isIso_of_finiteLocallyFree E[actC.smul,hC,hGC] _ _
    (system.lineBaseChange sq.action hC hM hGC hGM hπ hp) hL
  have := shiftedLinePullback_isIso_of_finiteLocallyFree
    E[groupSchemeActionProjectionPseudofunctor G C,hC,hGC] _ _
    (system.lineBaseChange sq.projection hC hM hGC hGM hπ hp) hL
  let tP := asIso (shiftedLinePullback
    E[groupSchemeActionProjectionPseudofunctor G C,hC,hGC] _ _
    (system.lineBaseChange sq.projection hC hM hGC hGM hπ hp).hom)
  let tA := asIso (shiftedLinePullback E[actC.smul,hC,hGC] _ _
    (system.lineBaseChange sq.action hC hM hGC hGM hπ hp).hom)
  let α := tP ≪≫ tA.symm
  let P := sq.projection
  let A := sq.action
  have hα : α.hom ≫ shiftedLinePullback E[actC.smul,hC,hGC] _ _
        (system.lineBaseChange A hC hM hGC hGM hπ hp).hom =
      shiftedLinePullback E[groupSchemeActionProjectionPseudofunctor G C,hC,hGC] _ _
        (system.lineBaseChange P hC hM hGC hGM hπ hp).hom :=
    (Category.assoc tP.hom tA.inv tA.hom).trans
      ((congrArg (tP.hom ≫ ·) tA.inv_hom_id).trans (Category.comp_id _))
  have hq : IsDmSmallQcoh hC ((Shift[C.X]).obj (system.descent π hC hM hπ).data.line) :=
    (isDmSmallQcoh_iff hC _).mpr fun i =>
      isQuasicoherent_homology_single_of_finiteLocallyFree C.X _ hL (-1) i
  refine ⟨{ quasicoherent := hq, descentIso := α, faceDropAction := cx,
            descentCocycle := ?_, descentUnit := ?_ }, hα⟩
  · dsimp only
    rw [actionGroupoidCocycleIso_eq]
    obtain ⟨r, t₀, hv, d₀, d₁, d₂, t₁, t₂⟩ := m.exists_strictTripleMap
    obtain ⟨s, e, e₁, e₂, _⟩ := hv.exists_square
    have hr : hasAffineNodalSchemeCharts r :=
      hasAffineNodalSchemeCharts_of_isTwoCartesian ⟨s, e, e₁, e₂⟩
        (system.closed π _ hC hM hW hπ).2
    exact nodalShiftedLine_strictCocycle P A
      sq.projection_cell sq.action_cell d₀ t₀ d₁ t₁ d₂ t₂ hv
      actC.faceDrop_snd actM.faceDrop_snd rfl rfl actC.mulWhisker_snd actM.mulWhisker_snd rfl rfl
      cx.symm cy.symm actC.mul_smul.symm actM.mul_smul.symm
      hC hM hGC hGM hZ hW system hπ hp hr α hα
  · dsimp only
    rw [actionGroupoidUnitIso_eq]
    exact nodalShiftedLine_strictUnit P A
      sq.projection_cell sq.action_cell m.unitMap_onProduct
      actC.unitMap_snd actC.one_smul actM.unitMap_snd actM.one_smul
      hC hM hGC hGM system hπ hp α hα

end HodgeAtoms
