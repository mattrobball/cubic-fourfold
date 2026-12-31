module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleStalkFunctor
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import HodgeAtoms.Nodes.Concepts.homotopy_fiber_of_morphism
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.arrow.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.relative_ranks
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_sum
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.cotangent_stalk_at
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.augmentation_pullback
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.flat_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.local_rank_diff
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.cech_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.cech_target_point
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.piece_site_point
import StacksFrontier.Homology.DerivedCategory.LocallySmall

import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory

/-- The stalk of the derived pullback of a complex of two vector bundles whose stalks after
pullback are free of ranks `r₁` and `r₀`. -/
theorem exists_stalk_pullback_of_stalk_ranks
    {X : StackInGroupoids.{0}} {D : Type 1} [SmallCategory.{1} D]
    {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify Ktop AddCommGrpCat.{1}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{1}]
    (S : Sheaf Ktop CommRingCat.{1})
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) S)
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S))]
    (q : Ktop.Point)
    [HasDerivedCategory.{1}
      (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj S.obj))]
    (G : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ℤ)
    (hGE : G.IsStrictlyGE (-1)) (hLE : G.IsStrictlyLE 0)
    (f₁ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (G.X (-1)))
    (f₀ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (G.X 0)) (r₁ r₀ : ℕ)
    (h₁ : Nonempty ((Stacks.sheafModuleFiberOfCommRing q S).obj
        ((Sheaf.modulePullback _ S φ).obj (G.X (-1))) ≅
      ModuleCat.of _ (ULift.{1} (Fin r₁) →
        (q.presheafFiber (A := CommRingCat.{1})).obj S.obj)))
    (h₀ : Nonempty ((Stacks.sheafModuleFiberOfCommRing q S).obj
        ((Sheaf.modulePullback _ S φ).obj (G.X 0)) ≅
      ModuleCat.of _ (ULift.{1} (Fin r₀) →
        (q.presheafFiber (A := CommRingCat.{1})).obj S.obj))) :
    ∃ F : CochainComplex
        (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj S.obj)) ℤ,
      Nonempty (F.X (-1) ≅ ModuleCat.of _ (ULift.{1} (Fin r₁) →
        (q.presheafFiber (A := CommRingCat.{1})).obj S.obj)) ∧
      Nonempty (F.X 0 ≅ ModuleCat.of _ (ULift.{1} (Fin r₀) →
        (q.presheafFiber (A := CommRingCat.{1})).obj S.obj)) ∧
      (∀ i, i ≠ -1 → i ≠ 0 → IsZero (F.X i)) ∧
      Nonempty ((Stacks.derivedModuleFiber q S).obj
        ((Sheaf.ringedToposTotalLeftPullback _ S φ).obj (DerivedCategory.Q.obj G)) ≅
          DerivedCategory.Q.obj F) := by
  have hz : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (G.X i) := by
    intro i h h'
    rcases lt_or_gt_of_ne h with h | h
    · exact G.isZero_of_isStrictlyGE (-1) i h
    · exact G.isZero_of_isStrictlyLE 0 i (by omega)
  have hflat : ∀ i, _root_.Flat.{1} (structureSheafCommRing X.toSchPseudofunctor) (G.X i) := by
    intro i
    by_cases h : i = -1
    · subst h; exact Sheaf.isFiniteLocallyFree_flat.{1} _ _ f₁
    by_cases h' : i = 0
    · subst h'; exact Sheaf.isFiniteLocallyFree_flat.{1} _ _ f₀
    exact Sheaf.isZero_flat.{1} _ _ (hz i h h')
  obtain ⟨F, hFX, hF⟩ := exists_stalk_totalLeftPullback_of_flat _ S φ q G 0 hLE hflat
  obtain ⟨e₁⟩ := hFX (-1)
  obtain ⟨e₀⟩ := hFX 0
  obtain ⟨g₁⟩ := h₁
  obtain ⟨g₀⟩ := h₀
  refine ⟨F, ⟨e₁ ≪≫ g₁⟩, ⟨e₀ ≪≫ g₀⟩, fun i h h' => ?_, hF⟩
  obtain ⟨e⟩ := hFX i
  have hAdd : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor) S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  exact ((Sheaf.modulePullback.{1} (structureSheafCommRing X.toSchPseudofunctor) S φ ⋙
    Stacks.sheafModuleFiberOfCommRing q S).map_isZero (hz i h h')).of_iso e

/-- Both complexes may have different ranks on other connected components.
Use the same point of the augmented site to compute both sets of ranks. -/
theorem verticalPieceTriangleRank
    {S₀ : Scheme.{0}} {M : StackOver S₀} {B : StackOver (Spec (CommRingCat.of ℂ))} {d : ℤ}
    (hsm : SmoothAlgebraicStackOfDimension B d)
    (g : StackInGroupoids.Hom M.X B.X)
    (hM : IsSeparatedDMFiniteType M) (hB : IsAlgebraicStack B.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (pG : RelativeDmCotangentPresentation g)
    (pF : RelativeDmCotangentPresentation (g.vcomp B.toBase))
    (trans : StackCotangentTransitivityForComposite g B.toBase hM.1 hB hS pG pF)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k) (x : GeometricPoint ((part.piece i).toStackOver M).X)
    (E G : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) ℤ)
    (φ : DerivedCategory.Q.obj G ⟶ trans.pullback⟦(1 : ℤ)⟧) (A : HomotopyFiberOfMorphism φ)
    (e : Nonempty (DerivedCategory.Q.obj E ≅ A.fiber)) (r₁ r₀ s₁ s₀ : ℕ)
    (hE : E.IsStrictlyGE (-1) ∧ E.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (E.X (-1)))) r₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (E.X 0))) r₀)
    (hG : G.IsStrictlyGE (-1) ∧ G.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (G.X (-1)))) s₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (G.X 0))) s₀) :
    (r₀ : ℤ) - r₁ = ((s₀ : ℤ) - s₁) + d := by
  let aug := relativeCotangentAugmentation hM.1.isAlgebraicStack (𝟙 M.X.toSchPseudofunctor)
    (stackIdentity_isRepresentable M.X) pG.source hM.1
  obtain ⟨ξ, q, hξ, hlev, hfree⟩ := exists_cechSitePoint_of_piece hM part hPiece i x pG.source
    (op ⟨0⟩)
  obtain ⟨hnt, hq⟩ := stalk_smoothRelativeCotangentOnCech_at_point hsm g hM.1 hB hS pG pF.base
    trans.chartComparison.baseMap trans.chartComparison.baseComm trans.atlasLift _ rfl
    ξ q hξ hlev
  let S := SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech M.X hM.1.isAlgebraicStack pG.source)
  let _ : HasDerivedCategory.{1} (ModuleCat.{1} ((q.presheafFiber (A := CommRingCat.{1})).obj
    S.obj)) := Stacks.ModuleCat.hasDerivedCategory
  obtain ⟨t₀, t₁, H, ht, h0, h1, hz, ⟨eH⟩⟩ := hq
  obtain ⟨eP⟩ := smoothRelativeCotangentPullbackToDm_augmentation_pullback_iso g B.toBase hM.1 hB hS
    hsm.2.1 pG pF.base trans.chartComparison.baseMap trans.chartComparison.baseComm trans.atlasLift
  obtain ⟨hE1, hE2, hE3, hE4, hE5, hE6⟩ := hE
  obtain ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩ := hG
  obtain ⟨E', a1, a0, az, ⟨eE⟩⟩ := exists_stalk_pullback_of_stalk_ranks S aug q E hE1 hE2 hE3 hE4
    r₁ r₀ (hfree _ _ hE5) (hfree _ _ hE6)
  obtain ⟨G', b1, b0, bz, ⟨eG⟩⟩ := exists_stalk_pullback_of_stalk_ranks S aug q G hG1 hG2 hG3 hG4
    s₁ s₀ (hfree _ _ hG5) (hfree _ _ hG6)
  let L := Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.X.toSchPseudofunctor) S aug
  obtain ⟨⟨hComm, hTri⟩, -, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing M.X.toSchPseudofunctor) S aug
  let _ : L.CommShift ℤ := hComm
  have : L.IsTriangulated := hTri
  let Φ := L ⋙ Stacks.derivedModuleFiber q S
  obtain ⟨e⟩ := e
  rw [← ht]
  refine rank_sub_eq_of_distTriang _ (Φ.map_distinguished _ A.distinguished) E' G' H r₁ r₀ s₁ s₀ t₀
    t₁ a1 a0 az b1 b0 bz h0 h1 hz ⟨Φ.mapIso e.symm ≪≫ eE⟩ ⟨eG⟩ ⟨?_⟩
  exact (Φ.commShiftIso (1 : ℤ)).app trans.pullback ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
    (Φ.mapIso (eqToIso trans.pullback_eq) ≪≫ (Stacks.derivedModuleFiber q S).mapIso eP ≪≫ eH)

/-- The rank formula for a homotopy fibre, on one piece of a clopen partition: only the ranks of
`E` on a piece with a geometric point enter. -/
theorem rank_sub_eq_of_homotopyFiber_of_piece
    {S₀ : Scheme.{0}} {M : StackOver S₀} {B : StackOver (Spec (CommRingCat.of ℂ))} {d : ℤ}
    (hsm : SmoothAlgebraicStackOfDimension B d)
    (g : StackInGroupoids.Hom M.X B.X)
    (hM : IsSeparatedDMFiniteType M) (hB : IsAlgebraicStack B.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (pG : RelativeDmCotangentPresentation g)
    (pF : RelativeDmCotangentPresentation (g.vcomp B.toBase))
    (trans : StackCotangentTransitivityForComposite g B.toBase hM.1 hB hS pG pF)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k) (x : GeometricPoint ((part.piece i).toStackOver M).X)
    (E G : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) ℤ)
    (φ : DerivedCategory.Q.obj G ⟶ trans.pullback⟦(1 : ℤ)⟧) (A : HomotopyFiberOfMorphism φ)
    (e : Nonempty (DerivedCategory.Q.obj E ≅ A.fiber)) (r₁ r₀ s₁ s₀ : ℕ)
    (hE : E.IsStrictlyGE (-1) ∧ E.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (E.X (-1)))) r₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj (E.X 0))) r₀)
    (hG : G.IsStrictlyGE (-1) ∧ G.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M.X).inv).obj (G.X (-1))) s₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M.X).inv).obj (G.X 0)) s₀) :
    (r₀ : ℤ) - r₁ = ((s₀ : ℤ) - s₁) + d := by
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆⟩ := hG
  exact verticalPieceTriangleRank hsm g hM hB hS pG pF trans part hPiece i x E G φ A e
    r₁ r₀ s₁ s₀ hE ⟨g₁,g₂,g₃,g₄,
      etaleModuleHasRank_modulePullback hM.1 (hPiece i).1
        ((part.piece i).inclusionOver M).left _ _ g₅,
      etaleModuleHasRank_modulePullback hM.1 (hPiece i).1
        ((part.piece i).inclusionOver M).left _ _ g₆⟩

/-- Local rank formula on an inhabited piece of a finite clopen partition of a stable-map stack:
if the absolute obstruction theory has constant ranks `r₁` and `r₀` on piece `i`, and piece `i`
has a geometric point, then `r₀ - r₁ = gwVirtualDimension Y n β`. -/
theorem stableMapAbsolutePOT_piece_rankDifference
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {M : StackOver (Spec (CommRingCat.of ℂ))}
    (hM : IsSeparatedDMFiniteType M)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (E : RelativePerfectObstructionTheory M.toBase hM.1 hS)
    (hArrow : IsStableMapAbsoluteObstructionArrow Y n β hM.1 hS E)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k) (r₁ r₀ : ℕ)
    (hr₁ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj (E.resolution.X (-1)))) r₁)
    (hr₀ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj (E.resolution.X 0))) r₀)
    (hpt : Nonempty (GeometricPoint ((part.piece i).toStackOver M).X)) :
    (r₀ : ℤ) - (r₁ : ℤ) = gwVirtualDimension Y n β := by
  refine hArrow.elim_homotopyFiber
    (fun Z hZ E => ∀ (hZft : IsSeparatedDMFiniteType Z)
      (part : ConePresentationPartition Z (Fin k))
      (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver Z)),
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver Z).X).inv).obj
          ((potPiecePullback hZft part hPiece i).obj (E.resolution.X (-1)))) r₁ →
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece i).toStackOver Z).X).inv).obj
          ((potPiecePullback hZft part hPiece i).obj (E.resolution.X 0))) r₀ →
      Nonempty (GeometricPoint ((part.piece i).toStackOver Z).X) →
      (r₀ : ℤ) - (r₁ : ℤ) = gwVirtualDimension Y n β) ?_ hM part hPiece hr₁ hr₀ hpt
  rintro hZ E' B C g q D hf trans abs ⟨j⟩ hZft part hPiece hR₁ hR₀ ⟨x⟩
  obtain ⟨G, s₁, s₀, hG1, hG2, hG3, hG4, hG5, hG6, ⟨eG⟩, hs⟩ :=
    stableMapRelativePOT_exists_ranked_resolution Y n β g q D
  let φ : DerivedCategory.Q.obj G ⟶ trans.pullback⟦(1 : ℤ)⟧ :=
    eG.inv ≫ D.pot.morphism ≫ trans.transitivity
  let A : HomotopyFiberOfMorphism φ :=
    { fiber := abs.homotopyFiber.fiber
      inclusion := abs.homotopyFiber.inclusion ≫ eG.hom
      out := abs.homotopyFiber.out
      distinguished := by
        refine Pretriangulated.isomorphic_distinguished _ abs.homotopyFiber.distinguished _
          (Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) eG.symm (Iso.refl _) ?_ ?_ ?_) <;>
        simp [φ] }
  have key := rank_sub_eq_of_homotopyFiber_of_piece D.hB_dim g hZft D.hB hS D.pot.presentation _
    trans part hPiece i x E'.resolution G φ A ⟨j⟩ r₁ r₀ s₁ s₀
    ⟨E'.boundedBelow, E'.boundedAbove, E'.finiteLocallyFreeMinusOne, E'.finiteLocallyFreeZero,
      hR₁, hR₀⟩ ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩
  rw [key, hs ⟨⟨x.K, x.point.vcomp ((part.piece i).inclusionOver _).left⟩⟩]
  ring

end HodgeAtoms
