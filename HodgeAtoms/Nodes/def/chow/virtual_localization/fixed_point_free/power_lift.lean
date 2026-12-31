module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual

public noncomputable section

open CategoryTheory AlgebraicGeometry MonObj TauCeti.GroupScheme
open scoped CategoryTheory.MonObj

namespace HodgeAtoms.Stack

universe u

/-- Over a one-point base scheme, every finite flat surjective homomorphism `f : G ⟶ H` of
commutative group schemes of constant degree `n > 0` has a homomorphic section up to the `n`-th
power: there is a homomorphism `ψ : H ⟶ G` with `ψ ≫ f = 𝟙 H.X ^ n`. This is the factorisation
dual of the isogeny. -/
theorem exists_power_lift_of_finite_flat {S : Scheme.{u}} [Nonempty S] [Subsingleton S]
    {G H : Grp (Over S)} [IsCommMonObj G.X] [IsCommMonObj H.X] (f : G ⟶ H)
    [LocallyOfFinitePresentation f.hom.hom.left] [IsFinite f.hom.hom.left]
    [Flat f.hom.hom.left] [Surjective f.hom.hom.left] :
    ∃ (n : ℕ) (_ : 0 < n) (ψ : H ⟶ G), ψ.hom.hom ≫ f.hom.hom = (𝟙 H.X) ^ n := by
  obtain ⟨s⟩ := ‹Nonempty S›
  let A : CommGrp (Over S) := { X := G.X }
  let B : CommGrp (Over S) := { X := H.X }
  let p : A ⟶ B := InducedCategory.homMk f
  have hf : IsogenyOfDegree f (degree f s) :=
    ⟨(isIsogeny_iff f).mpr ⟨inferInstance, inferInstance, inferInstance⟩,
      fun t => congrArg (degree f) (Subsingleton.elim t s)⟩
  have hp : LocallyOfFinitePresentation (Over.Hom.left p.hom.hom.hom) := by
    change LocallyOfFinitePresentation f.hom.hom.left
    infer_instance
  refine ⟨degree f s, degree_pos f s,
    (@factorisationDual S A B p hp (degree f s) hf).hom, ?_⟩
  exact (congrArg (fun k : B ⟶ B => k.hom.hom.hom)
      (@factorisationDual_comp S A B p hp (degree f s) hf)).trans
    (CommGrp.natCast_hom_hom_hom B _)

end HodgeAtoms.Stack
