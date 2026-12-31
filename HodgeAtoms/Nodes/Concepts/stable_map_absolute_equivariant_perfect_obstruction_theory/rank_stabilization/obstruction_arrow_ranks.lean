module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.arrow_iso.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.piece_rank_diff
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.constant_ranks
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.rank_partition

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false

/-- A relative perfect obstruction theory of a separated finite-type stack over the spectrum of a
field has constant ranks on the pieces of some finite clopen partition. -/
theorem exists_piece_ranks_of_eq_spec_field {S : Scheme.{0}}
    (hS₀ : ∃ (K : Type) (_ : Field K), S = Spec (CommRingCat.of K)) {M : StackOver S}
    (hM : IsSeparatedDMFiniteType M) (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory M.toBase hM.1 hS) :
    ∃ (k : ℕ) (part : ConePresentationPartition M (Fin k))
      (hPiece : ∀ i : Fin k, IsSeparatedDMFiniteType ((part.piece i).toStackOver M))
      (r₁ r₀ : Fin k → ℕ),
      (∀ i : Fin k, EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (E.resolution.X (-1)))) (r₁ i)) ∧
      (∀ i : Fin k, EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (E.resolution.X 0))) (r₀ i)) := by
  obtain ⟨K, _, rfl⟩ := hS₀
  exact exists_component_piece_ranks hM E

/-- An equivariant perfect obstruction theory over a point, for a group with geometrically
connected fibres, whose arrow is the absolute obstruction arrow of stable maps is equivariantly
isomorphic to one of constant ranks, with the same cotangent presentation and again with the
absolute obstruction arrow. -/
theorem exists_equivariantPOT_hasRanks_of_obstructionArrow
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {G : Over (Spec (CommRingCat.of ℂ))} [GrpObj G] [GeometricallyConnected G.hom]
    {M : StackOver (Spec (CommRingCat.of ℂ))}
    {p : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of ℂ)))
      (schemeStack (Spec (CommRingCat.of ℂ)))}
    {actM : DmStackGroupAction (G := G) M.X M.toBase}
    {actS : DmStackGroupAction (G := G) (schemeStack (Spec (CommRingCat.of ℂ))) p}
    (m : EquivariantDmStackMorphism M.X (schemeStack (Spec (CommRingCat.of ℂ))) M.toBase p
      M.toBase actM actS)
    (hM : IsSeparatedDMFiniteType M)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (hGX : IsDeligneMumford (groupSchemeActionProduct G M).X)
    (hGS : IsAlgebraicStack
      (groupSchemeActionProduct G ⟨schemeStack (Spec (CommRingCat.of ℂ)), p⟩).X)
    (hFlat : Flat G.hom)
    (E : EquivariantPerfectObstructionTheory (X := M)
      (Y := ⟨schemeStack (Spec (CommRingCat.of ℂ)), p⟩) m hM.1 hS hGX hGS hFlat)
    (hArrow : IsStableMapAbsoluteObstructionArrow Y n β (M := M) hM.1 hS E.underlying) :
    ∃ (E' : EquivariantPerfectObstructionTheory (X := M)
        (Y := ⟨schemeStack (Spec (CommRingCat.of ℂ)), p⟩) m hM.1 hS hGX hGS hFlat)
      (r₁ r₀ : ℕ), E'.underlying.HasRanks r₁ r₀ ∧
      IsStableMapAbsoluteObstructionArrow Y n β (M := M) hM.1 hS E'.underlying ∧
      ∃ (e : E'.E ≅ E.E) (marked : E'.underlying.presentation = E.underlying.presentation),
      IsEquivariantDerivedHom hM.1 actM E'.sourceDescent E.sourceDescent e.hom ∧
      E'.underlying.morphism ≫ eqToHom (congrArg (fun P : RelativeDmCotangentPresentation M.toBase =>
        P.cotangentObject hM.1 hS) marked) = e.hom ≫ E.underlying.morphism := by
  obtain ⟨k, part, hPiece, r₁, r₀, hr₁, hr₀⟩ :=
    exists_piece_ranks_of_eq_spec_field (S := Spec (CommRingCat.of ℂ)) (M := M)
      ⟨ℂ, inferInstance, rfl⟩ hM hS E.underlying
  obtain ⟨E', s₁, s₀, e, marked, hranks, heq, hmorph⟩ :=
    exists_equivariantPOT_hasRanks_of_pieces (M := M)
      (Y := ⟨schemeStack (Spec (CommRingCat.of ℂ)), p⟩) (actM := actM) (actY := actS) m hM hS hGX hGS hFlat E part hPiece r₁ r₀ hr₁ hr₀ _
      fun i hpt => stableMapAbsolutePOT_piece_rankDifference Y n β hM hS E.underlying hArrow
        part hPiece i (r₁ i) (r₀ i) (hr₁ i) (hr₀ i) hpt
  exact ⟨E', s₁, s₀, hranks, IsStableMapAbsoluteObstructionArrow.of_iso hArrow marked e hmorph,
    e, marked, heq, hmorph⟩

end HodgeAtoms
