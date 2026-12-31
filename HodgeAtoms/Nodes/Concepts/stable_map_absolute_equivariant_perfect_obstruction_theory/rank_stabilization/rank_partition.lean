module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.component_partition
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_pullback_preserves_finite_locally_free

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- On a connected stack, a finite locally free module has a constant étale rank. -/
theorem exists_etaleModuleHasRank_of_finiteLocallyFree_connected
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    [ConnectedSpace (StackPoints Y)]
    (M : DifferentialStackModules Y)
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) M) :
    ∃ r : ℕ, EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison Y).inv).obj M) r := by
  obtain ⟨E, ρ, hρ_rank, ⟨eIso⟩⟩ :=
    exists_stackFiniteLocallyFreeModule_etaleIso_and_rank hY M hM
  have hRankE : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale E) ρ :=
    stackFiniteLocallyFree_toEtale_hasRank hY E ρ hρ_rank
  let eqv := sheafRestrictEquiv (structureSheafComparison Y)
  have hIso : stackFiniteLocallyFree_toEtale E ≅
      (SheafOfModules.restrictScalars (structureSheafComparison Y).inv).obj M :=
    eqv.unitIso.app (stackFiniteLocallyFree_toEtale E) ≪≫
      eqv.inverse.mapIso eIso
  exact ⟨ρ, etaleModuleHasRank_of_iso hIso hRankE⟩

/-- Pullback to a piece of a finite clopen partition keeps finite locally free modules. -/
theorem potPiecePullback_preserves_isFiniteLocallyFree
    {S : Scheme.{u}} {X : StackOver S} {ι : Type}
    (hX : IsSeparatedDMFiniteType X) (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (i : ι) {M : DifferentialStackModules X.X}
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) M) :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor))
      ((potPiecePullback hX partition hPiece i).obj M) := by
  simpa only [potPiecePullback] using
    HodgeAtoms.modulePullback_preserves_isFiniteLocallyFree
      (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1 (hPiece i).1)
      M hM

/-- A finite clopen partition of a separated finite-type stack over a field into connected
components, with constant étale ranks for the two terms of a relative perfect obstruction theory
on each piece. -/
theorem exists_component_piece_ranks
    {K : Type} [Field K]
    {M : StackOver (Spec (CommRingCat.of K))} (hM : IsSeparatedDMFiniteType M)
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K)))}
    (E : RelativePerfectObstructionTheory M.toBase hM.1 hS) :
    ∃ (k : ℕ) (part : ConePresentationPartition M (Fin k))
      (hPiece : ∀ i : Fin k, IsSeparatedDMFiniteType ((part.piece i).toStackOver M))
      (r₁ r₀ : Fin k → ℕ),
      (∀ i : Fin k, EtaleModuleHasRank
        ((SheafOfModules.restrictScalars
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (E.resolution.X (-1)))) (r₁ i)) ∧
      (∀ i : Fin k, EtaleModuleHasRank
        ((SheafOfModules.restrictScalars
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (E.resolution.X 0))) (r₀ i)) := by
  obtain ⟨k, part, hPiece, -, hconn⟩ := exists_component_conePresentationPartition hM
  have hflf₁ : ∀ i : Fin k, SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing ((part.piece i).toStackOver M).X.toSchPseudofunctor))
      ((potPiecePullback hM part hPiece i).obj (E.resolution.X (-1))) :=
    fun i => potPiecePullback_preserves_isFiniteLocallyFree hM part hPiece i
      E.finiteLocallyFreeMinusOne
  have hflf₀ : ∀ i : Fin k, SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing ((part.piece i).toStackOver M).X.toSchPseudofunctor))
      ((potPiecePullback hM part hPiece i).obj (E.resolution.X 0)) :=
    fun i => potPiecePullback_preserves_isFiniteLocallyFree hM part hPiece i
      E.finiteLocallyFreeZero
  have hrank₁ : ∀ i : Fin k, ∃ r : ℕ, EtaleModuleHasRank
      ((SheafOfModules.restrictScalars
        (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj (E.resolution.X (-1)))) r := by
    intro i
    letI : ConnectedSpace (StackPoints ((part.piece i).toStackOver M).X) := (hconn i).1
    exact exists_etaleModuleHasRank_of_finiteLocallyFree_connected (hPiece i).1
      ((potPiecePullback hM part hPiece i).obj (E.resolution.X (-1))) (hflf₁ i)
  have hrank₀ : ∀ i : Fin k, ∃ r : ℕ, EtaleModuleHasRank
      ((SheafOfModules.restrictScalars
        (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj (E.resolution.X 0))) r := by
    intro i
    letI : ConnectedSpace (StackPoints ((part.piece i).toStackOver M).X) := (hconn i).1
    exact exists_etaleModuleHasRank_of_finiteLocallyFree_connected (hPiece i).1
      ((potPiecePullback hM part hPiece i).obj (E.resolution.X 0)) (hflf₀ i)
  choose r₁ hr₁ using hrank₁
  choose r₀ hr₀ using hrank₀
  exact ⟨k, part, hPiece, r₁, r₀, hr₁, hr₀⟩

end HodgeAtoms
