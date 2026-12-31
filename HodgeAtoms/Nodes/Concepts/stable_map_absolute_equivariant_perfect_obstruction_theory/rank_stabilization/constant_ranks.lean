module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padding_presentation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padding_bundle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padded_rank
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false

/-- An equivariant perfect obstruction theory whose ranks are constant on the pieces of a finite
clopen partition, with the same rank difference on every piece with a geometric point, is
equivariantly isomorphic to one of constant ranks. -/
theorem exists_equivariantPOT_hasRanks_of_pieces
    {S : Scheme.{0}} {G : Over S} [GrpObj G] [GeometricallyConnected G.hom]
    {M Y : StackOver S} {f : StackInGroupoids.Hom M.X Y.X}
    {actM : DmStackGroupAction (G := G) M.X M.toBase}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    (m : EquivariantDmStackMorphism M.X Y.X M.toBase Y.toBase f actM actY)
    (hM : IsSeparatedDMFiniteType M) (hY : IsAlgebraicStack Y.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G M).X)
    (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X) (hFlat : Flat G.hom)
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := Y) m hM.1 hY hGX hGY hFlat)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ i : Fin k, IsSeparatedDMFiniteType ((part.piece i).toStackOver M))
    (r₁ r₀ : Fin k → ℕ)
    (hr₁ : ∀ i, EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj (E.underlying.resolution.X (-1)))) (r₁ i))
    (hr₀ : ∀ i, EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj (E.underlying.resolution.X 0))) (r₀ i))
    (R : ℤ) (hR : ∀ i, Nonempty (GeometricPoint ((part.piece i).toStackOver M).X) →
      (r₀ i : ℤ) - (r₁ i : ℤ) = R) :
    ∃ (E' : EquivariantPerfectObstructionTheory (X := M) (Y := Y) m hM.1 hY hGX hGY hFlat)
      (s₁ s₀ : ℕ) (e : E'.E ≅ E.E)
      (marked : E'.underlying.presentation = E.underlying.presentation),
      E'.underlying.HasRanks s₁ s₀ ∧
      IsEquivariantDerivedHom hM.1 actM E'.sourceDescent E.sourceDescent e.hom ∧
      E'.underlying.morphism ≫ eqToHom (congrArg (fun P : RelativeDmCotangentPresentation f =>
        P.cotangentObject hM.1 hY) marked) = e.hom ≫ E.underlying.morphism := by
  let N : ℕ := Finset.univ.sup r₁
  have hN : ∀ i : Fin k, r₁ i ≤ N := fun i => Finset.le_sup (f := r₁) (Finset.mem_univ i)
  obtain ⟨F, linF, hF_rank⟩ :=
    exists_padding_bundle_linearization G hM actM hGX E.linearization.hTriple part hPiece r₁ N
  have hneg := etaleModuleHasRank_biprod_of_pieces hM part hPiece
    (E.underlying.resolution.X (-1)) F r₁ (fun i => N - r₁ i) N hr₁ hF_rank
    fun i _ => by have := hN i; omega
  have hzero := etaleModuleHasRank_biprod_of_pieces hM part hPiece
    (E.underlying.resolution.X 0) F r₀ (fun i => N - r₁ i) ((N : ℤ) + R).toNat hr₀ hF_rank
    fun i hi => by have := hN i; have := hR i hi; omega
  have hNegFLF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E.underlying.twoTermPresentation.neg ⊞ F) := by
    rw [twoTermPresentation_neg E.underlying]
    exact isFiniteLocallyFree_of_etaleModuleHasRank _ N hneg
  have hZeroFLF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E.underlying.twoTermPresentation.zero ⊞ F) := by
    rw [twoTermPresentation_zero E.underlying]
    exact isFiniteLocallyFree_of_etaleModuleHasRank _ _ hzero
  obtain ⟨E', e, marked, heq, hmorph, ⟨eNeg⟩, ⟨eZero⟩⟩ :=
    equivariantPOT_pad_bundle m hM.1 hY hGX hGY hFlat E F hNegFLF hZeroFLF linF
  exact ⟨E', N, ((N : ℤ) + R).toNat, e, marked,
    ⟨etaleModuleHasRank_of_iso ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison M.X).inv).mapIso eNeg.symm) hneg,
      etaleModuleHasRank_of_iso ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison M.X).inv).mapIso eZero.symm) hzero⟩, heq, hmorph⟩

end HodgeAtoms
