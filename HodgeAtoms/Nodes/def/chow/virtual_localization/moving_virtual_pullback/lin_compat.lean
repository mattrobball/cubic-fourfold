module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.faithfulness.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.lin_square
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.naturality_of_eq
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem quotient_linearizations_intertwine {F Q P : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom F Q) (p a : StackInGroupoids.Hom P F)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D D' : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules F)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D)) ≅ M)
    (e' : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D')) ≅ M)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M)
    (h : IsQuotientModuleLinearization t p a hF hP D M e cell lin)
    (h' : IsQuotientModuleLinearization t p a hF hP D' M e' cell lin)
    (f : (stackFiniteLocallyFree_pullback t D).carrier ⟶
      (stackFiniteLocallyFree_pullback t D').carrier)
    (hf : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).map
      (stackFiniteLocallyFree_toEtaleMap f) = e.hom ≫ e'.inv) :
    ∃ c c', IsStackModuleCellMap p t a t cell D c ∧
      IsStackModuleCellMap p t a t cell D' c' ∧
      stackFiniteLocallyFree_pullbackMap a f ≫ c' = c ≫ stackFiniteLocallyFree_pullbackMap p f := by
  rw [isQuotientModuleLinearization_iff] at h h'
  obtain ⟨c, _, hc, h₁⟩ := h
  obtain ⟨c', _, hc', h₂⟩ := h'
  refine ⟨c, c', hc, hc', ?_⟩
  have isoCmp (g : StackInGroupoids.Hom P F)
      (G : DifferentialStackModules F ⥤ DifferentialStackModules P)
      (hg : G = Sheaf.modulePullback (structureSheafCommRing F.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hF hP)) :
      IsIso (Eq.mpr (congrArg (fun H : DifferentialStackModules F ⥤
            DifferentialStackModules P =>
          H.obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D))) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
              (stackFiniteLocallyFree_pullback t D)))) hg)
        (stackFiniteLocallyFree_etalePullbackComparison g hF hP
          (stackFiniteLocallyFree_pullback t D))) := by
    subst hg
    exact stackFiniteLocallyFree_etalePullbackComparison_iso g hF hP
      (stackFiniteLocallyFree_pullback t D)
  haveI : IsIso (show (dmModulePullback a hF hP).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D))) ⟶
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a
            (stackFiniteLocallyFree_pullback t D))) from by
        unfold dmModulePullback
        exact stackFiniteLocallyFree_etalePullbackComparison a hF hP
          (stackFiniteLocallyFree_pullback t D)) :=
    isoCmp a (dmModulePullback a hF hP) (dmModulePullback_def a hF hP)
  have hp : (dmModulePullback p hF hP).map (e.hom ≫ e'.inv) ≫
        (show (dmModulePullback p hF hP).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D'))) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p
              (stackFiniteLocallyFree_pullback t D'))) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p hF hP
            (stackFiniteLocallyFree_pullback t D')) =
      (show (dmModulePullback p hF hP).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D))) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p
              (stackFiniteLocallyFree_pullback t D))) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p hF hP
            (stackFiniteLocallyFree_pullback t D)) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
          (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p f)) := by
    rw [← hf]
    exact stackFiniteLocallyFree_etalePullbackComparison_naturality_of_eq p hF hP
      (dmModulePullback p hF hP) (dmModulePullback_def p hF hP) f
  have ha : (dmModulePullback a hF hP).map (e.hom ≫ e'.inv) ≫
        (show (dmModulePullback a hF hP).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D'))) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a
              (stackFiniteLocallyFree_pullback t D'))) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison a hF hP
            (stackFiniteLocallyFree_pullback t D')) =
      (show (dmModulePullback a hF hP).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D))) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a
              (stackFiniteLocallyFree_pullback t D))) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison a hF hP
            (stackFiniteLocallyFree_pullback t D)) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
          (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap a f)) := by
    rw [← hf]
    exact stackFiniteLocallyFree_etalePullbackComparison_naturality_of_eq a hF hP
      (dmModulePullback a hF hP) (dmModulePullback_def a hF hP) f
  have he : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap a f)) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map (stackFiniteLocallyFree_toEtaleMap c') =
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map (stackFiniteLocallyFree_toEtaleMap c) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap p f)) := by
    apply linearization_comparison_square (dmModulePullback p hF hP)
      (dmModulePullback a hF hP) e e' lin (show (dmModulePullback p hF hP).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D))) ⟶
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p
          (stackFiniteLocallyFree_pullback t D))) from by
        unfold dmModulePullback
        exact stackFiniteLocallyFree_etalePullbackComparison p hF hP
          (stackFiniteLocallyFree_pullback t D)) (show (dmModulePullback a hF hP).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D))) ⟶
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a
          (stackFiniteLocallyFree_pullback t D))) from by
        unfold dmModulePullback
        exact stackFiniteLocallyFree_etalePullbackComparison a hF hP
          (stackFiniteLocallyFree_pullback t D)) (show (dmModulePullback p hF hP).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D'))) ⟶
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p
          (stackFiniteLocallyFree_pullback t D'))) from by
        unfold dmModulePullback
        exact stackFiniteLocallyFree_etalePullbackComparison p hF hP
          (stackFiniteLocallyFree_pullback t D')) (show (dmModulePullback a hF hP).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D'))) ⟶
      (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback a
          (stackFiniteLocallyFree_pullback t D'))) from by
        unfold dmModulePullback
        exact stackFiniteLocallyFree_etalePullbackComparison a hF hP
          (stackFiniteLocallyFree_pullback t D'))
    · exact h₁
    · exact h₂
    · exact hp
    · exact ha
  rw [← Functor.map_comp, ← Functor.map_comp,
    ← stackFiniteLocallyFree_toEtaleMap_comp
      (M₁ := stackFiniteLocallyFree_pullback a (stackFiniteLocallyFree_pullback t D')),
    ← stackFiniteLocallyFree_toEtaleMap_comp
      (M₁ := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t D))] at he
  have hE := (sheafRestrictEquiv.{u+1}
    (structureSheafComparison P)).functor.map_injective he
  exact stackFiniteLocallyFree_toEtaleMap_injective hP _ _ hE

end HodgeAtoms.Stack
