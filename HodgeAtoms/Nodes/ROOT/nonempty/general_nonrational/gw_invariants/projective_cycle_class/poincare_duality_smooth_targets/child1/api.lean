module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms.Nodes

/-- Projection formula for rational cap product with the chosen fundamental classes. -/
@[blueprint "rational_cap_with_fundamental_class_naturality"]
theorem rationalCapWithFundamentalClass_naturality
    (n : ℕ) (X Y : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin n → ℝ) X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Fin n → ℝ) Y] [CompactSpace Y]
    (oX : TauCeti.HomologicalOrientation X (Fin n → ℝ) n)
    (oY : TauCeti.HomologicalOrientation Y (Fin n → ℝ) n)
    (p q : ℕ) (hpq : p + q = n) (f : TopCat.of X ⟶ TopCat.of Y)
    (hFund : homologyMap ℚ n f (HodgeAtoms.coefficientFundamentalClass ℚ n X oX) =
      HodgeAtoms.coefficientFundamentalClass ℚ n Y oY)
    (β : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      p).obj (Opposite.op (TopCat.of Y))) :
    homologyMap ℚ q f (rationalCapWithFundamentalClass n X oX p q hpq
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p).map
        f.op β)) =
      rationalCapWithFundamentalClass n Y oY p q hpq β := by
  have hcap : ∀ α : Cohomology ℚ (TopCat.of Y) p,
      homologyMap ℚ q f
          (HodgeAtoms.capFundamentalClass ℚ n X oX p q hpq (cohomologyMap ℚ p f α)) =
        HodgeAtoms.capFundamentalClass ℚ n Y oY p q hpq α := by
    subst hpq
    intro α
    simp only [HodgeAtoms.capFundamentalClass, LinearMap.flip_apply]
    rw [standardCapCohomologyLinear_naturality ℚ f p q α]
    congr 1
  have hsymm : (HodgeAtoms.cochainModelComparison ℚ (TopCat.of X) p).symm.toLinearEquiv.toLinearMap
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p).map
          f.op) β) =
      cohomologyMap ℚ p f
        ((HodgeAtoms.cochainModelComparison ℚ (TopCat.of Y) p).symm.toLinearEquiv.toLinearMap β) := by
    have hnat := HodgeAtoms.rationalCochainModelComparison_naturality p f
      ((HodgeAtoms.cochainModelComparison ℚ (TopCat.of Y) p).symm.toLinearEquiv.toLinearMap β)
    apply (HodgeAtoms.cochainModelComparison ℚ (TopCat.of X) p).toLinearEquiv.injective
    simp only [← Iso.toLinearEquiv_apply, ← Iso.toLinearEquiv_symm, LinearEquiv.coe_coe] at hnat ⊢
    have hY := (HodgeAtoms.cochainModelComparison ℚ (TopCat.of Y) p).toLinearEquiv.apply_symm_apply β
    rw [hY] at hnat
    have hX := (HodgeAtoms.cochainModelComparison ℚ (TopCat.of X) p).toLinearEquiv.apply_symm_apply
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p).map f.op) β)
    rw [hX]
    exact hnat.symm
  show homologyMap ℚ q f (HodgeAtoms.capFundamentalClass ℚ n X oX p q hpq
      ((HodgeAtoms.cochainModelComparison ℚ (TopCat.of X) p).symm.toLinearEquiv.toLinearMap
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p).map
          f.op) β))) =
    HodgeAtoms.capFundamentalClass ℚ n Y oY p q hpq
      ((HodgeAtoms.cochainModelComparison ℚ (TopCat.of Y) p).symm.toLinearEquiv.toLinearMap β)
  rw [hsymm]
  exact hcap _

end HodgeAtoms.Nodes
