module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_slice_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_restriction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_full_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.RestrictScalarsEquivalence
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatBaseChangeColimits
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackULift
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftExact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiCoversTop
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_zariski_presheaf_lift_iso_direct_image
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_lift_slice_presheaf

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite HodgeAtoms.SchemeEtaleZariski
  _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The ULift-reindexed chart family, transported to the small category of opens, covers
the top for the induced topology. -/
private theorem nativeLift_coversTop (T : Scheme.{u}) (GU : FiniteLocallyFreeSheaf T)
    (q1 : GU.obj.LocalGeneratorsData.{u}) :
    (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology T)).CoversTop
      (fun i : ULift.{u + 1} q1.I => AsSmall.equiv.functor.obj (q1.X i.down)) := by
  have hcov1 : (Opens.grothendieckTopology T).CoversTop
        (fun i : ULift.{u + 1} q1.I => q1.X i.down) := by
    intro Y
    refine (Opens.grothendieckTopology T).superset_covering (fun Y' hY' H => ?_) (q1.coversTop Y)
    obtain ⟨i, ⟨f⟩⟩ := (Sieve.mem_ofObjects_iff _ _).mp H
    exact ⟨ULift.up i, ⟨f⟩⟩
  exact Stacks.CategoryTheory.coversTop_map_of_forall_exists_hom AsSmall.equiv.functor
    (fun A => ⟨AsSmall.equiv.inverse.obj A, ⟨AsSmall.equiv.counitIso.inv.app A⟩⟩) hcov1

set_option backward.isDefEq.respectTransparency false in
/-- Generating sections for the native Zariski lift over one chart object, transported from
the free module on the lifted index type along a given slice free iso `e`. -/
private noncomputable def nativeLiftGeneratingSections (T : Scheme.{u})
    (GU : FiniteLocallyFreeSheaf T) (q1 : GU.obj.LocalGeneratorsData.{u}) (i : q1.I)
    [IsIso (q1.generators i).π] [Finite (q1.generators i).I]
    (e : SheafOfModules.free
        (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj (q1.X i))) (ULift.{u + 1} (q1.generators i).I) ≅
      (((nativeZariskiModuleLift T).obj GU.obj).over
        (AsSmall.equiv.functor.obj (q1.X i)))) :
    (((nativeZariskiModuleLift T).obj GU.obj).over
      (AsSmall.equiv.functor.obj (q1.X i))).GeneratingSections := by
  haveI : Finite (ULift.{u + 1} (q1.generators i).I) := Finite.of_equiv _ Equiv.ulift
  haveI : HasFiniteCoproducts
      (SheafOfModules.{u + 1} ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
        (AsSmall.equiv.functor.obj (q1.X i)))) :=
    Stacks.SheafOfModules.hasFiniteCoproducts
      ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
        (AsSmall.equiv.functor.obj (q1.X i)))
  haveI : HasFiniteCoproducts
      (SheafOfModules.{u} (T.ringCatSheaf.over (q1.X i))) :=
    Stacks.SheafOfModules.hasFiniteCoproducts (T.ringCatSheaf.over (q1.X i))
  exact (SheafOfModules.free.generatingSections
    (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
      (AsSmall.equiv.functor.obj (q1.X i))) (ULift.{u + 1} (q1.generators i).I)).equivOfIso e

/-- The transported generating sections have iso structure map. -/
private theorem nativeLiftGeneratingSections_isIso (T : Scheme.{u})
    (GU : FiniteLocallyFreeSheaf T) (q1 : GU.obj.LocalGeneratorsData.{u}) (i : q1.I)
    [IsIso (q1.generators i).π] [Finite (q1.generators i).I]
    (e : SheafOfModules.free
        (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj (q1.X i))) (ULift.{u + 1} (q1.generators i).I) ≅
      (((nativeZariskiModuleLift T).obj GU.obj).over
        (AsSmall.equiv.functor.obj (q1.X i)))) :
    IsIso (nativeLiftGeneratingSections T GU q1 i e).π :=
  SheafOfModules.GeneratingSections.isIso_equivOfIso_π _ _

/-- The transported generating sections have finite index type. -/
private theorem nativeLiftGeneratingSections_finite (T : Scheme.{u})
    (GU : FiniteLocallyFreeSheaf T) (q1 : GU.obj.LocalGeneratorsData.{u}) (i : q1.I)
    [IsIso (q1.generators i).π] [Finite (q1.generators i).I]
    (e : SheafOfModules.free
        (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj (q1.X i))) (ULift.{u + 1} (q1.generators i).I) ≅
      (((nativeZariskiModuleLift T).obj GU.obj).over
        (AsSmall.equiv.functor.obj (q1.X i)))) :
    Finite (nativeLiftGeneratingSections T GU q1 i e).I := by
  haveI : Finite (ULift.{u + 1} (q1.generators i).I) :=
    Finite.of_equiv (q1.generators i).I Equiv.ulift.symm
  exact Finite.of_equiv (ULift.{u + 1} (q1.generators i).I) (Equiv.refl _)

/-- The transported generating sections have index type in bijection with `Fin ρ`. -/
private theorem nativeLiftGeneratingSections_rankEquiv (T : Scheme.{u})
    (GU : FiniteLocallyFreeSheaf T) (ρ : ℕ) (q1 : GU.obj.LocalGeneratorsData.{u})
    (hrank1 : ∀ i, Nonempty ((q1.generators i).I ≃ Fin ρ)) (i : q1.I)
    [IsIso (q1.generators i).π] [Finite (q1.generators i).I]
    (e : SheafOfModules.free
        (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj (q1.X i))) (ULift.{u + 1} (q1.generators i).I) ≅
      (((nativeZariskiModuleLift T).obj GU.obj).over
        (AsSmall.equiv.functor.obj (q1.X i)))) :
    Nonempty ((nativeLiftGeneratingSections T GU q1 i e).I ≃ Fin ρ) :=
  ⟨Equiv.ulift.trans (hrank1 i).some⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transport of frames along the native Zariski lift: locally free generator data on `T` for
`GU.obj` with all generator index types in bijection with `Fin ρ` transports along the native
Zariski module lift to generator data for `(nativeZariskiModuleLift T).obj GU.obj`. -/
theorem nativeLift_hasRank_of_hasRank (T : Scheme.{u}) (GU : FiniteLocallyFreeSheaf T) (ρ : ℕ)
    (q1 : GU.obj.LocalGeneratorsData.{u}) (hq1 : q1.IsLocallyFreeData)
    (hfin1 : ∀ i, Finite (q1.generators i).I)
    (hrank1 : ∀ i, Nonempty ((q1.generators i).I ≃ Fin ρ)) :
    ∃ q2 : ((nativeZariskiModuleLift T).obj GU.obj).LocalGeneratorsData.{u + 1, u + 1, u + 1, u + 1},
      q2.IsLocallyFreeData ∧ q2.IsFiniteType ∧
        ∀ i, Nonempty ((q2.generators i).I ≃ Fin ρ) := by
  classical
  haveI := hq1
  haveI : ∀ i, IsIso (q1.generators i).π := fun i => hq1.isIso i
  haveI : ∀ i, Finite (q1.generators i).I := hfin1
  let e : ∀ i, SheafOfModules.free
        (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).over
          (AsSmall.equiv.functor.obj (q1.X i))) (ULift.{u + 1} (q1.generators i).I) ≅
      (((nativeZariskiModuleLift T).obj GU.obj).over
        (AsSmall.equiv.functor.obj (q1.X i))) := fun i =>
    (nativeLiftSlicePresheaf_freeIso T (q1.X i) GU ρ (q1.generators i) (hrank1 i)).some
  refine ⟨{ I := ULift.{u + 1} q1.I
            X := fun i => AsSmall.equiv.functor.obj (q1.X i.down)
            coversTop := nativeLift_coversTop T GU q1
            generators := fun i => nativeLiftGeneratingSections T GU q1 i.down (e i.down) },
    ?_, ?_, fun i => ?_⟩
  · constructor
    intro i
    exact nativeLiftGeneratingSections_isIso T GU q1 i.down (e i.down)
  · constructor
    intro i
    exact ⟨nativeLiftGeneratingSections_finite T GU q1 i.down (e i.down)⟩
  · exact nativeLiftGeneratingSections_rankEquiv T GU ρ q1 hrank1 i.down (e i.down)


end HodgeAtoms.Stack
