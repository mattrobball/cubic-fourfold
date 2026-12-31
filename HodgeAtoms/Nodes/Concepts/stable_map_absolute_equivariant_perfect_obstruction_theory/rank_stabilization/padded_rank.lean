module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padded_rank.of_rank
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_of_piece_pullbacks
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_biprod
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_etaleModuleHasRank_empty
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullback_exact
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false

/-- If `A` and `F` have constant ranks `a i` and `b i` on the pieces of a finite clopen partition,
with `a i + b i = c` on every piece with a geometric point, then `A ⊞ F` has constant rank `c`. -/
theorem etaleModuleHasRank_biprod_of_pieces {S : Scheme.{u}} {M : StackOver S} {ι : Type}
    [Finite ι] (hM : IsSeparatedDMFiniteType M) (part : ConePresentationPartition M ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((part.piece i).toStackOver M))
    (A F : DifferentialStackModules M.X) (a b : ι → ℕ) (c : ℕ)
    (hA : ∀ i, EtaleModuleHasRank ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj A)) (a i))
    (hF : ∀ i, EtaleModuleHasRank ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj F)) (b i))
    (hc : ∀ i, Nonempty (GeometricPoint ((part.piece i).toStackOver M).X) → a i + b i = c) :
    EtaleModuleHasRank ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison M.X).inv).obj (A ⊞ F)) c := by
  refine pot_rank_of_piece_pullbacks hM part hPiece (A ⊞ F) c fun i => ?_
  by_cases hi : Nonempty (GeometricPoint ((part.piece i).toStackOver M).X)
  · let L := potPiecePullback hM part hPiece i
    have : L.Additive := (pot_piece_pullback_exactData hM part hPiece i).1
    have : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBiproducts L
    have h := pot_rank_biprod ((part.piece i).toStackOver M).X (L.obj A) (L.obj F) (a i) (b i)
      (hA i) (hF i)
    rw [hc i hi] at h
    exact etaleModuleHasRank_of_iso ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison ((part.piece i).toStackOver M).X).inv).mapIso
        (L.mapBiprod A F).symm) h
  · exact pot_etaleModuleHasRank_of_not_nonempty_geometricPoint hi _ c

end HodgeAtoms
