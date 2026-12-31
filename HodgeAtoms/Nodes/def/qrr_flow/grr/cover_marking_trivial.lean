module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_line_trivial
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.representative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.rank_one_of_isInvertible
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift3
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory

/-- The line realizing the extra cotangent module on a scheme becomes trivial on
any test scheme on which the classifying map factors through a marked section. -/
theorem qrrCover_markingTrivial (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (stable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection Y n β stable i)
    {C T : Scheme.{0}} (L : StackInGroupoids.Hom (schemeStack C) (stableMapDMRealization Y (n+1) β).X)
    (N : InvertibleSheaf C) (z : T ⟶ C)
    (hz : (s.hom.left.app ⟨op T⟩).toFunctor.essImage ((L.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩)) :
    let hM := (stableMapDMRealization_dm Y (n+1) β).1
    Nonempty (rationalSectionPullbackTarget L (schemeStack_isDeligneMumford C) hM
        (stableMapPsiPowerCotangentModule Y (n+1) β hM
          (chosenStableMapMarkedCotangentPresentation Y (n+1) β hM) 0) ≅
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack C)).inv).obj
        ((normalChartEtaleModule C).obj N.obj)) →
    Nonempty ((InvertibleSheaf.pullback z).obj N ≅ InvertibleSheaf.trivial T)
    := by
  intro hM hN
  let M := stableMapDMRealization Y n β
  let M' := stableMapDMRealization Y (n+1) β
  let h := stableMapDMRealization_dm Y n β
  let p := chosenStableMapMarkedCotangentPresentation Y (n+1) β hM
  let A := stableMapPsiPowerCotangentModule Y (n+1) β hM p 0
  obtain ⟨E, hE, ⟨e⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hM A 1
    (etaleModuleHasRank_one_of_isInvertible _ (hMInv :=
      stableMapPsiPowerCotangentModule_isInvertible Y (n+1) β hM p 0))
  let B := stackFiniteLocallyFree_pullback L E
  let hC := schemeStack_isDeligneMumford C
  obtain ⟨b⟩ := stackFiniteLocallyFree_toEtale_pullback_iso L hM hC E
  let c := structureSheafComparison (schemeStack C)
  let a := (SheafOfModules.restrictScalars.{1} c.hom).mapIso
    (b.symm ≪≫ rationalSectionPullbackTarget_mapIso L hC hM e ≪≫ hN.some)
  obtain ⟨cancel, _⟩ := sheafOfModules_restrictScalars_cancel_iso c
    ((normalChartEtaleModule C).obj N.obj)
  obtain ⟨j⟩ := stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule C hC B N.obj
    ⟨inferInstance, inferInstance⟩ (a ≪≫ cancel)
  obtain ⟨t⟩ := forgettingSection_line_trivial Y n β stable i s h
    (stableMapDMRealization_dm Y (n+1) β) 0 (.inl rfl)
  let D := stackFiniteLocallyFree_pullback s.hom.left E
  obtain ⟨d⟩ := stackFiniteLocallyFree_toEtale_pullback_iso s.hom.left hM h.1 E
  obtain ⟨u⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := M.X)
  let iso := etaleIso_carrierIso M h.1 D (stackFiniteLocallyFree_unit M.X)
    (stackFiniteLocallyFree_pullback_rank s.hom.left E 1 hE)
    (stackFiniteLocallyFree_unit_rank M.X)
    (d.symm ≪≫ rationalSectionPullbackTarget_mapIso s.hom.left h.1 hM e ≪≫ t ≪≫ u.symm)
  obtain ⟨φ, _⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso iso
  obtain ⟨y, ⟨ey⟩⟩ := hz
  let w : M.X.toSchPseudofunctor.CoGrothendieck := ⟨T, y⟩
  let x := (Pseudofunctor.CoGrothendieck.map s.hom.left).obj w
  let v : (schemeStack C).toSchPseudofunctor.CoGrothendieck := ⟨C, ⟨⟨𝟙 C⟩⟩⟩
  let r := (Pseudofunctor.CoGrothendieck.map L).obj v
  obtain ⟨m, hm⟩ := exists_schemeStack_arrow z (𝟙 C) z (Category.comp_id _)
  let k : x ⟶ r := (Pseudofunctor.CoGrothendieck.ι M'.X.toSchPseudofunctor T).map ey.hom ≫
    (Pseudofunctor.CoGrothendieck.map L).map m
  have hk : k.base = z := (Category.id_comp m.base).trans hm
  have et : (E.pullback x).obj ≅ (Scheme.Modules.pullback z).obj (E.pullback r).obj :=
    (ObjectProperty.ι _).mapIso (stackFiniteLocallyFree_trans E k).symm ≪≫
      eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj k.base _).trans
        (congrArg (fun f : T ⟶ C => (Scheme.Modules.pullback f).obj (E.pullback r).obj) hk))
  have ej : (E.pullback r).obj ≅ N.obj := by
    rw [stackFiniteLocallyFree_pullback_pullback L E] at j
    exact j
  have eu : (E.pullback x).obj ≅ (InvertibleSheaf.trivial T).obj := by
    have a₁ := φ w
    rw [stackFiniteLocallyFree_pullback_pullback s.hom.left E] at a₁
    exact (ObjectProperty.ι _).mapIso a₁
  exact ⟨ObjectProperty.isoMk _ (((Scheme.Modules.pullback z).mapIso ej).symm ≪≫ et.symm ≪≫ eu)⟩

end HodgeAtoms
