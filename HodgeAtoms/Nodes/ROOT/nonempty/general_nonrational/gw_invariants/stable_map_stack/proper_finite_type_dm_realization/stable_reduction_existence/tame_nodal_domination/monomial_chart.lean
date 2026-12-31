module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Algebra.MvPolynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.chart_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.chart_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.chart_reduction
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- Local monomial chart at a point of the special fibre: near such a point, the model of a
smooth relative curve with simple normal crossings special fibre is étale over the plane
monomial model `X₀^a X₁^b = π` with `a > 0`. The exponents are the multiplicities of the
special-fibre components through the point. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.monomial_chart"]
theorem monomial_chart {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 toK]
    (M : TauCeti.Model R K C toK) [M.IsProper]
    (hsnc : Scheme.IsSncDivisor (Set.range (TauCeti.specialFiberι R M.toBase)))
    {π : R} (hπ : Irreducible π) (x : M.total)
    (hx : M.toBase x = IsLocalRing.closedPoint R) :
    ∃ (a b : ℕ) (U : Scheme.{u}) (φ : U ⟶ M.total)
      (ψ : U ⟶ Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span
        {(MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b - MvPolynomial.C π}))),
      0 < a ∧ Etale φ ∧ Etale ψ ∧
        φ ≫ M.toBase = ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) ∧
        x ∈ Set.range φ := by
  classical
  haveI : LocallyOfFiniteType M.toBase := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of R)) :=
    AlgebraicGeometry.isLocallyNoetherian_Spec.mpr (inferInstance : IsNoetherianRing R)
  haveI : IsLocallyNoetherian M.total :=
    LocallyOfFiniteType.isLocallyNoetherian M.toBase
  refine monomial_chart_of_closed (M := M) (π := π) ?_ x hx
  intro y hyclosed hybase
  haveI : IsRegularLocalRing (M.total.presheaf.stalk y) :=
    regularStalk_of_isSncDivisor hsnc y
  have hdim : ringKrullDim (M.total.presheaf.stalk y) = 2 :=
    ringKrullDim_stalk_eq_two M (fun z => regularStalk_of_isSncDivisor hsnc z)
      y hyclosed hybase
  obtain ⟨z, w, a, b, ha, hspan, ht⟩ :=
    exists_monomial_factorization_stalk (M := M) (hsnc := hsnc) (hπ := hπ) (x := y)
      (hx := hybase) hdim
  obtain ⟨U, φ, ψ, hφ, hψ, hcomp, hrange⟩ :=
    exists_monomial_chart_of_factorization (M := M) (hπ := hπ) (x := y)
      hyclosed hybase hdim z w ha hspan ht
  exact ⟨a, b, U, φ, ψ, ha, hφ, hψ, hcomp, hrange⟩

end HodgeAtoms.Stack
