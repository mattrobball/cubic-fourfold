module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
import all TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import HodgeAtoms.Nodes.«def».serre_twist_multiplication_public.serreTwistMultiplication

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Let `R = ℂ[X₀,…,X₅]` with its total-degree grading and `X = Proj R`. For every
`a b : ℤ` and `i : Fin 6`, the restriction to the standard open `D₊(Xᵢ)` of the canonical
Serre twist multiplication map `μ_{a,b} : O_X(a) ⊗_{O_X} O_X(b) ⟶ O_X(a+b)` is an
isomorphism (Stacks, Lemma 01MT). -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu21_isomorphism.child1"]
theorem proj_mvPolynomial_serreTwistMultiplication_restrict_basicOpen_X_isIso
    (a b : ℤ) (i : Fin 6) :
    IsIso ((Scheme.Modules.restrictFunctor
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i)).ι).map
      (HodgeAtoms.serreTwistMultiplication
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) a b)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hf (j : Fin 6) : MvPolynomial.X j ∈ 𝒜 1 :=
    MvPolynomial.isHomogeneous_X ℂ j
  have hmul := Proj.twistingSheaf.isIso_sheafification_map_tensorPresheafHom (𝒜 := 𝒜)
    MvPolynomial.X hf proj_mvPolynomial_iSup_basicOpen_X_eq_top a b
  have : IsIso (HodgeAtoms.serreTwistMultiplication 𝒜 a b) := by
    dsimp (config := { zetaHave := true }) only [HodgeAtoms.serreTwistMultiplication]
    refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' hmul ?_)
    · generalize_proofs
      exact (eqToIso (by assumption)).isIso_hom
    · exact (TauCeti.SheafOfModules.sheafificationIso (Proj 𝒜).ringCatSheaf
        (Proj.twistingSheaf 𝒜 (a + b))).isIso_hom
  exact Functor.map_isIso _ _

end
