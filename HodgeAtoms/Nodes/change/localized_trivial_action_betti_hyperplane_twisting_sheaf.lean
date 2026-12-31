module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The twisting sheaf `O(m)` on `ℙ^{n+1}_R` pulls back along the closed immersion
`ℙₒ(n; R) ⟶ ℙₒ(n + 1; R)` induced by `R[X₀, …, Xₙ₊₁] → R[X₀, …, Xₙ]`, `Xₙ₊₁ ↦ 0`, to the
twisting sheaf `O(m)` on `ℙₒ(n; R)`: the degree-one variables cover, and the comparison is an
isomorphism on the standard charts. -/
@[blueprint "HodgeAtoms.hyperplaneGradedHom_pullbackTwistingSheaf_iso"]
theorem hyperplaneGradedHom_pullbackTwistingSheaf_iso (n : ℕ) (R : Type u) [CommRing R]
    (m : ℤ) :
    Nonempty ((AlgebraicGeometry.Scheme.Modules.pullback
        (AlgebraicGeometry.Proj.map (AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom n R)
          (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom n R))).obj
      (AlgebraicGeometry.Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) R) m) ≅
    AlgebraicGeometry.Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m) :=
  ⟨AlgebraicGeometry.Proj.pullbackTwistingSheafIso
    (AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom n R)
    (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom n R)
    (fun i => MvPolynomial.X i)
    (fun i => MvPolynomial.X_mem_homogeneousSubmodule_one i)
    (AlgebraicGeometry.Proj.iSup_basicOpen_eq_top' _ _
      (fun i => ⟨1, MvPolynomial.X_mem_homogeneousSubmodule_one i⟩)
      (MvPolynomial.adjoin_range_X_gradeZero_eq_top R (Fin (n + 1 + 1))))
    m⟩

end HodgeAtoms
