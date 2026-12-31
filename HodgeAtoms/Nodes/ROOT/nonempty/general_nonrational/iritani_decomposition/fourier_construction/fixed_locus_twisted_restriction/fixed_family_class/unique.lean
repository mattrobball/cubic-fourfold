module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_retract.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.bundle_splitting
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.rank_partition
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_rank
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory



local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] smallEtaleHasDerivedCategory

/-- On a nonempty separated finite type Deligne–Mumford stack over the complex numbers a finite locally free module on the small étale site has at most one constant rank. -/
theorem etaleModuleHasRank_unique
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    [Nonempty (StackPoints (Base(G)).X)]
    : ∀ (M : DifferentialStackModules (Base(G)).X)
      (hM : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (Base(G)).X.toSchPseudofunctor)) M)
      (A B : ℕ),
      EtaleModuleHasRank ((SheafOfModules.restrictScalars
        (structureSheafComparison (Base(G)).X).inv).obj M) A →
      EtaleModuleHasRank ((SheafOfModules.restrictScalars
        (structureSheafComparison (Base(G)).X).inv).obj M) B → A = B := by
  have hpt : Nonempty (GeometricPoint (Base(G)).X) := by
    by_contra h
    exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ h).false (Classical.arbitrary _)
  exact fun M _ A B hA hB => etaleModuleHasRank_eq hG.1 hpt M hA hB

end HodgeAtoms
