module

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.change_of_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0

/-!
# Integration of a product of insertions and self-maps of the space
-/

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- If a self-map `c` of `Z` over `B` preserves a rational homology class, then integrating a
product of insertions against that class is integrating the product of the insertions pulled back
along `c`. -/
theorem virtualBorelPushforward_self_map {Z Y : TopCat.{0}} {B : Type} [TopologicalSpace B]
    [T2Space B] (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (c : Z ⟶ Z) (p : Z ⟶ TopCat.of B) (hp : c ≫ p = p) (z : Homology ℚ Z v)
    (hz : homologyMap ℚ v c z = z) (n : ℕ) (pr : Fin n → (Z ⟶ Y))
    (g : Fin n → OrdinaryCohomologyRing Y ℂ) :
    virtualBorelPushforward ℂ b v orientation p (qToCHomology Z v z)
        (externalCupProduct ℂ n pr g) =
      virtualBorelPushforward ℂ b v orientation p (qToCHomology Z v z)
        (externalCupProduct ℂ n (fun i => c ≫ pr i) g) := by
  have h1 := virtualBorelPushforward_homologyMap b v orientation c p (qToCHomology Z v z)
    (externalCupProduct ℂ n pr g)
  have h2 : homologyMap ℂ v c (qToCHomology Z v z) = qToCHomology Z v z :=
    (qToCHomology_homologyMap c v z).symm.trans (congrArg (qToCHomology Z v) hz)
  rw [h2, hp] at h1
  exact h1.trans (congrArg (virtualBorelPushforward ℂ b v orientation p (qToCHomology Z v z))
    (externalCupProduct_precomp ℂ c n pr g).symm)

end HodgeAtoms
