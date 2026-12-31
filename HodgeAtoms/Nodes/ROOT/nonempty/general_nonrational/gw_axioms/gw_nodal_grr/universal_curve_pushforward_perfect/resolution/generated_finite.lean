module

public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

/-- Finite local freeness of ordinary push-pull for a generated target bundle. -/
theorem isFiniteLocallyFree_pushPull
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (F : SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)) F)
    (hg : ∃ s : F.GeneratingSections, s.IsFiniteType) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (stableMapDMRealization Y n β).X.toSchPseudofunctor))
      (U.pushPull hM F) := by
  let M := stableMapDMRealization Y n β
  let C : StackOver (Spec (.of ℂ)) := ⟨U.curve, U.proj.vcomp M.toBase⟩
  let π : StackOver.Hom C M := StackOver.Hom.mk' U.proj (fun _ _ => rfl)
  let hC := U.isDeligneMumford
  let hY := schemeStack_isDeligneMumford Y.scheme
  let G := (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism U.f hY hC)).obj F
  have hG : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing C.X.toSchPseudofunctor)) G :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism U.f hY hC) hF
  obtain ⟨s, hs⟩ := hg
  have hv : StackFibreAcyclic π hC hM G :=
    (stackFibreAcyclic_iff π hC hM G).mpr
      ((exists_generatingSections_modulePullback _ _
        (inducedEtaleRingedToposMorphism U.f hY hC) s hs).elim
          (fibreAcyclic_of_generatingSections π hC G hG))
  obtain ⟨data⟩ := stackAcyclicPushforwardBaseChange π hC hM
    U.isProper U.isFlat (universalCurvePushforwardResolution_fibre Y n β U)
  rw [StableMapUniversalCurve.pushPull_def]
  exact data.finite G hG hv

end HodgeAtoms.Stack
