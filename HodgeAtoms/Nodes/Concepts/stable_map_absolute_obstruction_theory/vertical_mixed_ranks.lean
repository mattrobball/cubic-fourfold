module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_scheme_rank
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_stabilize_ranks
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.rank_partition
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank

public section

namespace HodgeAtoms.Stack
open CategoryTheory Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A comparison triangle with horizontal term the pullback of the base
cotangent complex supplies a constant-rank resolution of the mixed theory. -/
theorem verticalMixedRanks
    {M : StackOver (Spec (CommRingCat.of ℂ))} {B : Scheme.{0}} {d : ℤ}
    (b : B ⟶ Spec (CommRingCat.of ℂ)) [Smooth b]
    (hsm : SmoothAlgebraicStackOfDimension ⟨schemeStack B, schemeStackMap b⟩ d)
    (g : StackInGroupoids.Hom M.X (schemeStack B))
    (hM : IsSeparatedDMFiniteType M) (hB : IsDeligneMumford (schemeStack B))
    (hS : IsDeligneMumford (schemeStack (Spec (CommRingCat.of ℂ))))
    {C D : StackInGroupoids.{0}} {hC : IsAlgebraicStack C} {hD : IsAlgebraicStack D}
    {p : StackInGroupoids.Hom M.X C} {q : StackInGroupoids.Hom M.X D}
    (E : RelativePerfectObstructionTheory p hM.1 hC)
    (F : RelativePerfectObstructionTheory q hM.1 hD)
    {r₁ r₀ : ℕ} (hr : E.HasRanks r₁ r₀)
    (K : DerivedCategory (DifferentialStackModules M.X))
    (iK : K ≅ (dmStackDerivedPullback g hB hM.1).obj
      (dmEtaleCotangentComplex (schemeStackMap b) hB hS))
    (a : K ⟶ DerivedCategory.Q.obj E.resolution)
    (u : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj F.resolution)
    (w : DerivedCategory.Q.obj F.resolution ⟶ K⟦(1 : ℤ)⟧)
    (ht : Triangle.mk a u w ∈ distTriang _) :
    ∃ (F' : RelativePerfectObstructionTheory q hM.1 hD) (s₁ s₀ : ℕ)
      (e : DerivedCategory.Q.obj F'.resolution ≅ DerivedCategory.Q.obj F.resolution)
      (marked : F'.presentation = F.presentation),
      F'.HasRanks s₁ s₀ ∧ (s₀ : ℤ) - s₁ = (r₀ : ℤ) - r₁ - d ∧
      F'.morphism ≫ eqToHom (congrArg (fun P : RelativeDmCotangentPresentation q =>
        P.cotangentObject hM.1 hD) marked) = e.hom ≫ F.morphism := by
  obtain ⟨k, part, hPiece, -, hconn⟩ := exists_component_conePresentationPartition hM
  have ranks (N : DifferentialStackModules M.X) (hN : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) N)
      (i : Fin k) : ∃ r : ℕ, EtaleModuleHasRank
        ((SheafOfModules.restrictScalars (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece i).obj N)) r := by
    let : ConnectedSpace (StackPoints ((part.piece i).toStackOver M).X) := (hconn i).1
    exact exists_etaleModuleHasRank_of_finiteLocallyFree_connected (hPiece i).1 _
      (potPiecePullback_preserves_isFiniteLocallyFree hM part hPiece i hN)
  choose s₁ hs₁ using ranks _ F.finiteLocallyFreeMinusOne
  choose s₀ hs₀ using ranks _ F.finiteLocallyFreeZero
  refine verticalStabilizeRanks hM hD F part hPiece s₁ s₀ hs₁ hs₀ _ ?_
  rintro i ⟨x⟩
  have eq := verticalSchemeRank b hsm g hM hB hS part hPiece i x E.resolution F.resolution
    K iK a u w ht r₁ r₀ (s₁ i) (s₀ i)
    ⟨E.boundedBelow, E.boundedAbove, E.finiteLocallyFreeMinusOne, E.finiteLocallyFreeZero,
      etaleModuleHasRank_modulePullback hM.1 (hPiece i).1
        ((part.piece i).inclusionOver M).left _ _ hr.1,
      etaleModuleHasRank_modulePullback hM.1 (hPiece i).1
        ((part.piece i).inclusionOver M).left _ _ hr.2⟩
    ⟨F.boundedBelow, F.boundedAbove, F.finiteLocallyFreeMinusOne, F.finiteLocallyFreeZero,
      hs₁ i, hs₀ i⟩
  omega

end HodgeAtoms.Stack
