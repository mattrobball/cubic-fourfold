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

/-- A two-term finite locally free complex representing the derived restriction of an obstruction theory to a nonempty fixed stack has the same alternating rank as the original resolution. -/
theorem fixedPullbackRankDifference
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    [Nonempty (StackPoints (Base(G)).X)]
    {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    (inc : StackOver.Hom (Base(G)) X) (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory X.toBase hX.1 hS) {r₁ r₀ : ℕ}
    (he : E.HasRanks r₁ r₀)
    (desc : _)
    (Pr : EquivariantVectorBundlePresentation
      (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hG.1
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{0} (Fin 1))) G)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver S (ULift.{0} (Fin 1))) (Base(G)) hG.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver S (ULift.{0} (Fin 1))) (Base(G)) hG.1) ((dmStackDerivedPullback inc.left hX.1 hG.1).obj (DerivedCategory.Q.obj E.resolution)) desc)
    (hv : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → Limits.IsZero (Pr.complex.X i))
    (ρ₁ ρ₀ : ℕ)
    (hρ₁ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv).obj
        (Pr.complex.X (-1))) ρ₁)
    (hρ₀ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv).obj
        (Pr.complex.X 0)) ρ₀) :
    (ρ₀ : ℤ) - ρ₁ = (r₀ : ℤ) - r₁ := by
  have hpt : Nonempty (GeometricPoint (Base(G)).X) := by
    by_contra h
    exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ h).false (Classical.arbitrary _)
  have hGE : Pr.complex.IsStrictlyGE (-1) := (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi =>
    hv i (by omega) (by omega)
  have hLE : Pr.complex.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi =>
    hv i (by omega) (by omega)
  have := E.boundedBelow
  have := E.boundedAbove
  exact (rank_sub_eq_of_derivedPullback_iso hG.1 hX.1 hpt inc.left E.resolution Pr.complex
    he.1 he.2 hρ₁ hρ₀ Pr.iso.symm).symm

end HodgeAtoms
