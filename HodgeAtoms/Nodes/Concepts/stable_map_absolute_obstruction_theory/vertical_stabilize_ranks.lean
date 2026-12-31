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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padding_complex
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double.api
import TauCeti.Algebra.Homology.HomologicalComplex.Double
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padding_bundle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padded_rank
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false

/-- Stabilize a relative obstruction theory with constant virtual rank by
adding an identity summand of the required rank on each component. -/
theorem verticalStabilizeRanks
    {S : Scheme.{0}} {M : StackOver S} {Y : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom M.X Y}
    (hM : IsSeparatedDMFiniteType M) (hY : IsAlgebraicStack Y)
    (E : RelativePerfectObstructionTheory f hM.1 hY)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ i : Fin k, IsSeparatedDMFiniteType ((part.piece i).toStackOver M))
    (r₁ r₀ : Fin k → ℕ)
    (hr₁ : ∀ i, EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj (E.resolution.X (-1)))) (r₁ i))
    (hr₀ : ∀ i, EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj (E.resolution.X 0))) (r₀ i))
    (R : ℤ) (hR : ∀ i, Nonempty (GeometricPoint ((part.piece i).toStackOver M).X) →
      (r₀ i : ℤ) - (r₁ i : ℤ) = R) :
    ∃ (E' : RelativePerfectObstructionTheory f hM.1 hY) (s₁ s₀ : ℕ)
      (e : DerivedCategory.Q.obj E'.resolution ≅ DerivedCategory.Q.obj E.resolution)
      (marked : E'.presentation = E.presentation),
      E'.HasRanks s₁ s₀ ∧ (s₀ : ℤ) - s₁ = R ∧
      E'.morphism ≫ eqToHom (congrArg (fun P : RelativeDmCotangentPresentation f =>
        P.cotangentObject hM.1 hY) marked) = e.hom ≫ E.morphism := by
  classical
  let N := Finset.univ.sup r₁ + R.natAbs
  have hN : ∀ i : Fin k, r₁ i ≤ N :=
    fun i => (Finset.le_sup (f := r₁) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  have hn : -(N : ℤ) ≤ R := by unfold N; omega
  let U : Fin k → DifferentialStackModules M.X := fun i =>
    (potPieceDirectImage hM part hPiece i).obj
      ((potPiecePullback hM part hPiece i).obj (𝟙_ (DifferentialStackModules M.X)))
  let F : DifferentialStackModules M.X := ⨁ fun i : Fin k => ⨁ fun _ : Fin (N - r₁ i) => U i
  have hF_rank := verticalPaddingRank hM part hPiece r₁ N
  have hneg := etaleModuleHasRank_biprod_of_pieces hM part hPiece
    (E.resolution.X (-1)) F r₁ (fun i => N - r₁ i) N hr₁ hF_rank
    fun i _ => by have := hN i; omega
  have hzero := etaleModuleHasRank_biprod_of_pieces hM part hPiece
    (E.resolution.X 0) F r₀ (fun i => N - r₁ i) ((N : ℤ) + R).toNat hr₀ hF_rank
    fun i hi => by have := hN i; have := hR i hi; omega
  have hNegFLF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E.twoTermPresentation.neg ⊞ F) := by
    rw [twoTermPresentation_neg E]
    exact isFiniteLocallyFree_of_etaleModuleHasRank _ N hneg
  have hZeroFLF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E.twoTermPresentation.zero ⊞ F) := by
    rw [twoTermPresentation_zero E]
    exact isFiniteLocallyFree_of_etaleModuleHasRank _ _ hzero
  let P := E.twoTermPresentation
  let d' : P.neg ⊞ F ⟶ P.zero ⊞ F := biprod.map P.differential (𝟙 F)
  obtain ⟨he, _⟩ := exists_homotopyEquiv_double_biprod_id P.differential F
  let πIso : DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d')) ≅
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk P.differential)) :=
    { hom := DerivedCategory.Q.map he.hom
      inv := DerivedCategory.Q.map he.inv
      hom_inv_id := by
        rw [← CategoryTheory.Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy _ he.homotopyHomInvId,
          CategoryTheory.Functor.map_id]
      inv_hom_id := by
        rw [← CategoryTheory.Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy _ he.homotopyInvHomId,
          CategoryTheory.Functor.map_id] }
  let P' : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
    { neg := P.neg ⊞ F
      zero := P.zero ⊞ F
      differential := d'
      neg_locallyFree := hNegFLF
      zero_locallyFree := hZeroFLF
      iso := πIso ≪≫ P.iso }
  have := E.isoH0
  have := E.epiHMinus1
  obtain ⟨E', marked, j, hj, hP⟩ := twoTermPresentation_of_double hM.1 hY E.presentation P' E.morphism
  refine ⟨E', N, ((N : ℤ) + R).toNat, j, marked, ⟨?_, ?_⟩, by omega, hj⟩
  · have h : E'.resolution.X (-1) = (E.resolution.X (-1) ⊞ F) :=
      (twoTermPresentation_neg E').symm.trans ((congrArg (fun p => p.neg) hP).trans
        (congrArg (fun X => X ⊞ F) (twoTermPresentation_neg E)))
    rw [h]
    exact hneg
  · have h : E'.resolution.X 0 = (E.resolution.X 0 ⊞ F) :=
      (twoTermPresentation_zero E').symm.trans ((congrArg (fun p => p.zero) hP).trans
        (congrArg (fun X => X ⊞ F) (twoTermPresentation_zero E)))
    rw [h]
    exact hzero

end HodgeAtoms
