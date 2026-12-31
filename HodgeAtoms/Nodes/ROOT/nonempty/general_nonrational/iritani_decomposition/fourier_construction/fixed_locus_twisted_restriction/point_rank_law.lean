module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.amplitude_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.amplitude_rank.api

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

variable {Q : StackInGroupoids.{0}}

/-- The rank at a geometric point is invariant under isomorphism, zero on the zero complex
and additive in triangles of complexes perfect of amplitude in `[-1, 0]`. -/
theorem bigJFixed_point_rank_law (hQ : IsDeligneMumford Q) (x : GeometricPoint Q) :
    bigJFixed_amplitude_rank hQ (bigJFixed_point_rank hQ x) :=
  (bigJFixed_amplitude_rank_iff hQ _).mpr
    ⟨fun e => bigJFixed_point_rank_iso hQ x e, bigJFixed_point_rank_zero hQ x (isZero_zero _),
      fun h hA hB hC => bigJFixed_point_rank_triangle hQ x h hA hB hC⟩

/-- On a connected stack, a complex presented on the whole stack by two vector bundles has
the same rank at all geometric points. -/
theorem bigJFixed_point_rank_connected (hQ : IsDeligneMumford Q)
    [ConnectedSpace (StackPoints Q)] (E : CochainComplex (DifferentialStackModules Q) ℤ)
    (hge : E.IsStrictlyGE (-1)) (hle : E.IsStrictlyLE 0)
    (h₁ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)) (E.X (-1)))
    (h₀ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)) (E.X 0))
    {M : D[Q]} (e : Nonempty (DerivedCategory.Q.obj E ≅ M)) (x y : GeometricPoint Q) :
    bigJFixed_point_rank hQ x M = bigJFixed_point_rank hQ y M := by
  obtain ⟨r₁, hr₁⟩ := exists_etaleModuleHasRank_of_connected hQ _ h₁
  obtain ⟨r₀, hr₀⟩ := exists_etaleModuleHasRank_of_connected hQ _ h₀
  rw [bigJFixed_point_rank_global hQ x M E r₁ r₀ ⟨hge, hle, h₁, h₀, hr₁, hr₀⟩ e,
    bigJFixed_point_rank_global hQ y M E r₁ r₀ ⟨hge, hle, h₁, h₀, hr₁, hr₀⟩ e]

end HodgeAtoms.Stack
