module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_target
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.piece_rank_diff

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- In a comparison over a smooth scheme the horizontal summand contributes
the dimension of the scheme to the Euler rank on each component. -/
theorem verticalSchemeRank
    {S₀ : Scheme.{0}} {M : StackOver S₀} {B : Scheme.{0}} {d : ℤ}
    (b : B ⟶ Spec (CommRingCat.of ℂ)) [Smooth b]
    (hsm : SmoothAlgebraicStackOfDimension ⟨schemeStack B, schemeStackMap b⟩ d)
    (g : StackInGroupoids.Hom M.X (schemeStack B))
    (hM : IsSeparatedDMFiniteType M) (hB : IsDeligneMumford (schemeStack B))
    (hS : IsDeligneMumford (schemeStack (Spec (CommRingCat.of ℂ))))
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k) (x : GeometricPoint ((part.piece i).toStackOver M).X)
    (E G : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) ℤ)
    (K : DerivedCategory (DifferentialStackModules M.X))
    (iK : K ≅ (dmStackDerivedPullback g hB hM.1).obj
      (dmEtaleCotangentComplex (schemeStackMap b) hB hS))
    (a : K ⟶ DerivedCategory.Q.obj E) (u : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj G)
    (w : DerivedCategory.Q.obj G ⟶ K⟦(1 : ℤ)⟧)
    (ht : Triangle.mk a u w ∈ distTriang _) (r₁ r₀ s₁ s₀ : ℕ)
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
  let h := schemeStackMap b
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hM.1 hB.isAlgebraicStack
    (schemeStackSmoothAtlas B)
  obtain ⟨A, hs, ⟨t⟩⟩ := bigJFixed_evaluation_transitivity hM.1 hB.isAlgebraicStack
    hS.isAlgebraicStack g h (schemeStackSmoothAtlas B)
  have hb : P.base = schemeStackSmoothAtlas B :=
    RelativeDmCotangentPresentation.ofSmoothAtlas_base (f := g) hM.1 hB.isAlgebraicStack _
  have proj := smoothPullbackToCotangentPullback_isIso hM.1 hB.isAlgebraicStack
    hS.isAlgebraicStack P A t.chartComparison t.atlasLift
  obtain ⟨z⟩ := verticalBasePullbackIso hM.1 hB hS g h P A hb hs t proj
  let l := (shiftFunctor _ (1 : ℤ)).mapIso (iK ≪≫ z)
  have hv : Triangle.mk u (w ≫ l.hom) (l.inv ≫ (-a⟦(1 : ℤ)⟧')) ∈ distTriang _ := by
    refine isomorphic_distinguished _ (rot_of_distTriang _ ht) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) l.symm ?_ ?_ ?_)
    · simp
    · simp
    · simp
  exact verticalPieceTriangleRank hsm g hM hB.isAlgebraicStack hS.isAlgebraicStack P A t
    part hPiece i x E G _ ⟨_,u,_,hv⟩ ⟨Iso.refl _⟩ r₁ r₀ s₁ s₀ hE hG

end HodgeAtoms.Stack
