module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
public import HodgeAtoms.Nodes.«def».singular_chern_character
import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Finset.Sort
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Data.Int.Range
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.Topology.VectorBundle.Coordinates
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped LaurentPolynomial

namespace HodgeAtoms

/-- The equivariant Euler class `e_T(V) = ∏_α ∑_i c_i(V_α) (α λ)^{rank V_α - i}`, in
`H^*(Y(ℂ), ℂ)[λ, λ⁻¹]`, of a vector bundle `V = ⨁_α V_α` on `Y` graded by a finite set `W` of
integers, with `T` acting trivially on `Y` and on `V_α` by the character `α`. Here `T` is the
variable `λ`. The factors commute since their classes have even degree; they are multiplied in
increasing order of the weights. -/
@[blueprint "graded_bundle_equivariant_euler_class"]
def gradedBundleEquivariantEulerClass (Y : SmoothProjectiveComplexVariety)
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Y.scheme) :
    (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)[T;T⁻¹] :=
  ((Finset.univ : Finset W).sort (· ≤ ·)).map (fun α =>
    let r := (V α).rank (genericPoint Y.scheme)
    let V' : FiniteLocallyFreeSheaf.FixedRank Y.over.left r :=
      ⟨V α, isConstantRank_rank_genericPoint (V α)⟩
    let c := (algebraicBundleSingularChernCharacter Y.over r V' ℂ).1
    ∑ i ∈ Finset.range (r + 1),
      LaurentPolynomial.C ((((α : ℤ) : ℂ) ^ (r - i)) •
        (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i) (c i) :
            OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) *
        LaurentPolynomial.T ((r - i : ℕ) : ℤ)) |>.prod

end HodgeAtoms
