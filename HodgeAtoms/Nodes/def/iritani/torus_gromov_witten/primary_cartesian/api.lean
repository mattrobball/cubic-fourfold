module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.cartesian_coefficient

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular MonoidalCategory
open scoped ENat

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Primary coefficients restrict along an injective-on-homology comparison. -/
theorem IsPrimaryCartesianComparison.coefficient
    {D : Type*} [Zero D] (d : D)
    {Y Y' B₀ B₁ : TopCat.{0}}
    {s t n : ℕ}
    (A : FiniteBorelDescendantStage PUnit.{1} n s (2 * s) Y B₀)
    (A' : FiniteBorelDescendantStage PUnit.{1} n t (2 * t) Y' B₁)
    (i : B₀ ⟶ B₁) (g : Y ⟶ Y')
    (comp : IsPrimaryCartesianComparison A A' i g)
    (hst : s ≤ t) (hinj : ∀ l, Function.Injective (homologyMap ℂ l i))
    (hv : A.v PUnit.unit = A'.v PUnit.unit) (hk : 0 ≤ A.v PUnit.unit + s) :
    let k := fun _ : Fin n => (0 : ℕ)
    ∀ (x : Fin n → OrdinaryCohomologyRing Y' ℂ) (y : Fin n → OrdinaryCohomologyRing Y ℂ)
      (_ : ∀ j, ordinaryCohomologyPullback ℂ g.hom (x j) = y j) (q : ℕ),
      cohomologyMap ℂ q i
        (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d)
          (fun _ => True) (by intro z; simp) (A'.reindex Subtype.val) x k q) =
        finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d)
          (fun _ => True) (by intro z; simp) (A.reindex Subtype.val)
          y k q := by
  obtain ⟨B, B', b1,b2,b3,b4,b5,c1,c2,c3,c4,c5,j,hj₀,f,p,p',sq,e,m,m',hsm,h₁,h₂,
    hm,hm',E,E',hj,hp,hp',hsq,ho,ho',dual⟩ := comp
  exact finiteBorelDescendantCoefficient_restrict_of_cartesian_map d hst A A' B B' j f p p'
    sq e m m' hm hm' E E' i hinj hj hp hp' g hsq (fun _ => 0) hv (by simpa using hk)
    ho ho' dual

end HodgeAtoms
