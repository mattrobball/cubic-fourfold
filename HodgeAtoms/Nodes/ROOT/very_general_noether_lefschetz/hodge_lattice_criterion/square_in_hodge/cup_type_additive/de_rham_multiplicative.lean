module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.wedge_closed
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.unit
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra_public.wedgeAlgebra
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Separable
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

set_option maxHeartbeats 800000

namespace HodgeAtoms

/-- The de Rham class map on a compact complex manifold preserves wedge products as cup products.
This comparison is an equality in cohomology, not an equality of integration with the cup product
on raw cochains. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative"]
theorem deRhamMultiplicative
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (k l : ℕ)
    (alpha : (HodgeAtoms.closedForms E Y).1 k)
    (beta : (HodgeAtoms.closedForms E Y).1 l) :
    let cl := HodgeAtoms.deRhamClassMap (E := E) Y
    let wedge := (HodgeAtoms.wedgeAlgebra (𝓘(ℝ, E)) Y).1
    (∃ hclosed : wedge k l alpha.1 beta.1 ∈ (HodgeAtoms.closedForms E Y).1 (k + l),
      cl (k + l) ⟨wedge k l alpha.1 beta.1, hclosed⟩ =
        (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom k l (k + l) rfl
          (cl k alpha) (cl l beta)) ∧
    (∃ unitForm : (HodgeAtoms.complexValuedForms (𝓘(ℝ, E)) Y).1 0,
      (∀ y : Y, (unitForm : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin 0]→L[ℝ] ℂ) y =
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (1 : ℂ)) ∧
      ∃ hunit : unitForm ∈ (HodgeAtoms.closedForms E Y).1 0,
        cl 0 ⟨unitForm, hunit⟩ =
          ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
            ((TopCat.of Y).constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ)))) := by
  intro cl wedge
  have hclosed : wedge k l alpha.1 beta.1 ∈ (HodgeAtoms.closedForms E Y).1 (k + l) :=
    deRhamWedgeClosed (E := E) Y k l alpha beta
  have hcup : cl (k + l) ⟨wedge k l alpha.1 beta.1, hclosed⟩ =
      (TopCat.of Y).singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom k l (k + l) rfl
        (cl k alpha) (cl l beta) :=
    deRhamCupEq (E := E) Y k l alpha beta hclosed
  have hunit_part := deRhamUnit (E := E) Y
  rw [TopCat.singularCohomologyZeroOne_def] at hunit_part
  obtain ⟨unitForm, hpoint, hunit, hclass⟩ := hunit_part
  exact ⟨⟨hclosed, hcup⟩, unitForm,
    fun y => (hpoint y).trans
      (TauCeti.RoughForm.ofFunction_apply_eq_constOfIsEmpty (fun _ : Y => (1 : ℂ)) y),
    hunit, hclass⟩

end HodgeAtoms

