module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishingImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
import Hironaka.Algebra.Local.Regular
import StacksFrontier.AlgebraicGeometry.Curves.NodalChartNeighbourhoodOfNodal
import StacksFrontier.AlgebraicGeometry.Curves.NodalEtaleComposition
import StacksFrontier.AlgebraicGeometry.Curves.NodalLocality
import StacksFrontier.AlgebraicGeometry.Curves.NodalChartIsNodal
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimLocal
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.Induction
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.Duality.CurveFamilyDualizing.SyntomicOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion.stalk_regular_sequence_spreads_out
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
import StacksFrontier.AlgebraicGeometry.Chow.UniversalPrincipalDivisorCycles.PointChartDifference
import HodgeAtoms.Nodes.«def».stack_layer.regular_immersion_fppf_descent
import HodgeAtoms.Nodes.«def».scheme_grr.nodal_chart_stalk

public section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open Stacks.AlgebraicGeometry (relativeSingularIdeal IsAtWorstNodalOfRelativeDimensionOne)
universe u
namespace HodgeAtoms.SchemeGRR

/-- In a nodal family of curves with smooth total space over a smooth base over a field, the nodes
are locally cut out by a regular sequence of length two. -/
theorem isRegularClosedImmersionOfCodim_nodes {k : Type u} [Field k] {X V : Scheme.{u}}
    (f : X ⟶ V) (v : V ⟶ Spec (CommRingCat.of k)) [Smooth v] [Smooth (f ≫ v)]
    (hf : IsAtWorstNodalOfRelativeDimensionOne f) :
    IsRegularClosedImmersionOfCodim (relativeSingularIdeal f).subschemeι 2 := by
  have : LocallyOfFinitePresentation f :=
    Stacks.Duality.SyntomicOverField.locallyOfFinitePresentation_of_syntomicOfRelativeDimension
      hf.syntomicOfRelativeDimension
  have : LocallyOfFiniteType f := inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ v)
  let I := relativeSingularIdeal f
  let j := I.subschemeι
  rw [isRegularClosedImmersionOfCodim_iff_kerGeneratedBy j 2]
  intro x hx
  rw [j.isClosedEmbedding.isClosed_range.closure_eq] at hx
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨d⟩ := Stacks.NodalEtaleLocalStructure.nonempty_nodalChartNeighbourhood_of_atWorstNodal
    f hf (j w)
  have : Etale d.toSource := d.etale_toSource
  have : Etale d.toChart := d.etale_toChart
  have : Etale d.toBase := d.etale_toBase
  have : IsLocallyNoetherian d.U := LocallyOfFiniteType.isLocallyNoetherian d.toSource
  have : IsRegularLocalRing (d.U.presheaf.stalk d.pt) :=
    Stacks.Chow.isRegularLocalRing_stalk_of_smooth (d.toSource ≫ f ≫ v) d.pt
  have : IsDomain (d.U.presheaf.stalk d.pt) := IsLocalRing.isDomain_of_isRegularLocalRing _
  let chartMap := Spec.map (CommRingCat.ofHom
    (algebraMap d.base (Stacks.nodalChartRing d.base d.param)))
  have : LocallyOfFinitePresentation chartMap :=
    Stacks.AlgebraicGeometry.locallyOfFinitePresentation
      (Stacks.syntomic_specMap_nodalChartRing d.param)
  have hbase : I.comap d.toSource = (relativeSingularIdeal chartMap).comap d.toChart := by
    have hcomm : d.toSource ≫ f = (d.toChart ≫ chartMap) ≫ d.toBase := by
      rw [d.comm]
      exact (Category.assoc _ _ _).symm
    refine (Stacks.AlgebraicGeometry.relativeSingularIdeal_comap_etale f d.toSource).trans ?_
    rw [hcomm,
      Stacks.AlgebraicGeometry.relativeSingularIdeal_comp_etale_base,
      Stacks.AlgebraicGeometry.relativeSingularIdeal_comap_etale chartMap d.toChart]
  have hmem : d.pt ∈ (I.comap d.toSource).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change d.toSource d.pt ∈ I.support
    rw [d.pt_mem]
    change j w ∈ (I.support : Set X)
    rw [← I.range_subschemeι]
    exact ⟨w, rfl⟩
  have hproper := Stacks.Chow.idealStalk_ne_top_of_mem_support _ hmem
  rw [hbase] at hproper
  have hlift := nodal_chart_stalk_regular d.param d.toChart d.pt hproper
  change ∃ b : List (d.U.presheaf.stalk d.pt), b.length = 2 ∧
    Stacks.AlgebraicGeometry.IdealSheafData.stalk
      ((relativeSingularIdeal chartMap).comap d.toChart) d.pt = Ideal.ofList b ∧
      RingTheory.Sequence.IsRegular (d.U.presheaf.stalk d.pt) b at hlift
  rw [← hbase, Stacks.AlgebraicGeometry.IdealSheafData.stalk_comap] at hlift
  obtain ⟨a, ha, hs, hr⟩ := exists_isRegular_of_flat_stalk d.toSource d.pt (j w) d.pt_mem
    (Stacks.AlgebraicGeometry.IdealSheafData.stalk I) 2 hlift
  have hgen : Ideal.span (Set.range a.get) = RingHom.ker (j.stalkMap w).hom := by
    rw [Stacks.Chow.ker_stalkMap_subschemeι_eq_stalk I, ← hs]
    unfold Ideal.ofList
    congr 1
    ext r
    exact List.mem_iff_get.symm
  obtain ⟨U, hU, hw, s, hreg, hspan⟩ := stalk_regular_sequence_spreads_out j w a.length a.get
    (by rwa [List.ofFn_get]) hgen
  exact ⟨⟨U,hU⟩, hw, a.length, s, (Scheme.Hom.ker_apply j ⟨U,hU⟩).symm.trans hspan.symm,
    ha, hreg.toIsWeaklyRegular⟩

end HodgeAtoms.SchemeGRR
