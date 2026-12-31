module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.class_map_factorization
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative


@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The de Rham class of a wedge of closed forms is the cup product of the classes. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq"]
theorem deRhamCupEq
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (k l : ℕ)
    (alpha : TauCeti.complexClosedForms (𝓘(ℝ, E)) Y k)
    (beta : TauCeti.complexClosedForms (𝓘(ℝ, E)) Y l)
    (hclosed : TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) alpha.1 beta.1 ∈
      TauCeti.complexClosedForms (𝓘(ℝ, E)) Y (k + l)) :
    HodgeAtoms.deRhamClassMap (E := E) Y (k + l)
        ⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) alpha.1 beta.1, hclosed⟩ =
      (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom k l (k + l) rfl
        (HodgeAtoms.deRhamClassMap (E := E) Y k alpha)
        (HodgeAtoms.deRhamClassMap (E := E) Y l beta) := by
  obtain ⟨h_alpha, h_beta, h_gamma, h_wedge⟩ :=
    HodgeAtoms.deRhamClassMapFactorizedWedge (E := E) Y k l alpha beta hclosed
  rw [h_gamma, h_alpha, h_beta]
  exact HodgeAtoms.deRhamClassZeroMapWedgeCup (E := E) Y k l alpha beta _ h_wedge

end HodgeAtoms
