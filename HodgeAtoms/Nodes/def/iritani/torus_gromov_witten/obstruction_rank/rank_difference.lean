module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.arrow.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.relative_ranks
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_rank

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

/-- The rank formula: if the absolute obstruction theory of a nonempty stack of stable maps is a
complex of two vector bundles of constant ranks `r₁` and `r₀` in degrees `-1` and `0`, then `r₀ - r₁`
is the virtual dimension `dim Y + c₁(T_Y) · β + n - 3`. -/
theorem stableMapAbsolutePOT_rankDifference
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {M : StackOver (Spec (CommRingCat.of ℂ))}
    (hM : IsDeligneMumford M.X) (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (E : RelativePerfectObstructionTheory M.toBase hM hS)
    (hArrow : IsStableMapAbsoluteObstructionArrow Y n β hM hS E)
    (r₁ r₀ : ℕ) (hRanks : E.HasRanks r₁ r₀)
    (hpt : Nonempty (GeometricPoint M.X)) :
    (r₀ : ℤ) - (r₁ : ℤ) = gwVirtualDimension Y n β := by
  refine hArrow.elim_homotopyFiber (fun Z hZ E => E.HasRanks r₁ r₀ →
    Nonempty (GeometricPoint Z.X) → (r₀ : ℤ) - (r₁ : ℤ) = gwVirtualDimension Y n β) ?_ hRanks hpt
  rintro hZ E' B C g q D hf trans abs ⟨j⟩ hR ⟨x⟩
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
  have key := rank_sub_eq_of_homotopyFiber D.hB_dim g D.hM D.hB hS D.pot.presentation _ trans x
    E'.resolution G φ A ⟨j⟩ r₁ r₀ s₁ s₀
    ⟨E'.boundedBelow, E'.boundedAbove, E'.finiteLocallyFreeMinusOne, E'.finiteLocallyFreeZero,
      hR.1, hR.2⟩ ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩
  rw [key, hs ⟨x⟩]
  ring

end HodgeAtoms
