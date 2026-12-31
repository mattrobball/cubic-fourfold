module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleZariskiChartDescentLocallyFreeSourceCover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.relative_chart_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization_qc

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
universe u
namespace HodgeAtoms

/-- The universal differential module of a morphism of Deligne–Mumford stacks
is quasi-coherent on the small étale site of the source. -/
theorem dmDifferentialPair_isQuasicoherent {X Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1.IsQuasicoherent := by
  let M := (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1
  let I := RelativeDifferentialChart (f := p) (hX := hX) (hY := hY)
  have h : ∀ c : I, (M.over c.source.object).IsQuasicoherent := by
    intro c
    obtain ⟨e, -⟩ := etaleDifferentialPair_chartComparison_exists c
    have hN := etaleModuleRealization_isQuasicoherent c.source.object.V c.source.U
      c.source.chart.hom (schemeDifferentialPair c.schemeMap).1
      (schemeDifferentialPair_isQuasicoherent c.schemeMap)
    refine isQuasicoherent_over_of_relativeChartRestriction hX c.source.object M ?_
    let R : Sheaf (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor)
        RingCat.{u + 1} := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩
    have hq : (SheafOfModules.isQuasicoherent R) c.ordinaryModule := hN
    exact (SheafOfModules.isQuasicoherent R).prop_of_iso e.symm hq
  exact SheafOfModules.IsQuasicoherent.of_coversTop M (fun c : I => c.source.object)
    (relativeDifferentialChartSourceCoversTop (f := p) hX hY)

end HodgeAtoms
