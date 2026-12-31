module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.Data.Finsupp.Weight

attribute [local instance] MvPolynomial.gradedAlgebra

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped BigOperators ChangeOfRings TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient map from the algebraic dual of the actual residue fiber of
`O(1)` to the native base change of the space of complex cubic forms.
Its image is the cubic coefficient submodule; identifying this image with a
projective line requires the separate rank and duality obligations.
The base ring map is obtained from the actual residue point and the existing
structure morphism. No representative, chart, or comparison isomorphism is chosen. -/
@[blueprint "change.63f1ff9471069b7227f921ae"]
def residueCubicCoefficientMap
    (y : («def.parameter_space_of_cubics.projective_space_of_forms»).left) :
    Module.Dual
      ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)
      ((moduleSpecΓFunctor (R :=
          («def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)).obj
        ((Scheme.Modules.pullback
          ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.fromSpecResidueField y)).obj
          (@Proj.twistingSheaf _ _ _ _ _
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
              ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
            (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
              ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ)) 1)))
      →ₗ[((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)]
    (ModuleCat.extendScalars
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (((«def.parameter_space_of_cubics.projective_space_of_forms»).left.fromSpecResidueField y) ≫
          («def.parameter_space_of_cubics.projective_space_of_forms»).hom).appTop ≫
        (Scheme.ΓSpecIso
          ((«def.parameter_space_of_cubics.projective_space_of_forms»).left.residueField y)).hom).hom)).obj
      (ModuleCat.of ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) := by
  classical
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let K := PV.left.residueField y
  let r := PV.left.fromSpecResidueField y
  let a : ℂ →+* K :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (r ≫ PV.hom).appTop ≫
      (Scheme.ΓSpecIso K).hom).hom
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let 𝒜 := (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
              ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
  letI : GradedRing 𝒜 :=
    (TauCeti.SymmetricAlgebra.gradedAlgebra ℂ
              ((↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) →ₗ[ℂ] ℂ))
  let M := (Scheme.Modules.pullback r).obj (Proj.twistingSheaf 𝒜 1)
  let E := {d : Fin 6 →₀ ℕ // d.degree = 3}
  letI : Fintype E := (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
  let s (d : E) : (moduleSpecΓFunctor (R := K)).obj M :=
    (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
      (Proj.twistingSheaf 𝒜 1)).app ⊤)
      (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
        ⟨SymmetricAlgebra.ι ℂ (V →ₗ[ℂ] ℂ)
            ((MvPolynomial.lcoeff ℂ d.1).comp (Submodule.subtype _)), by
          change _ ∈ LinearMap.range (SymmetricAlgebra.ι ℂ (V →ₗ[ℂ] ℂ)) ^ (1 : ℕ)
          rw [pow_one]
          exact LinearMap.mem_range_self _ _⟩)
  let v (d : E) : V :=
    ⟨MvPolynomial.monomial d.1 1, MvPolynomial.isHomogeneous_monomial 1 d.2⟩
  letI : Module ℂ K := Module.compHom K a
  refine
    { toFun := fun g => ∑ d : E, (g (s d)) ⊗ₜ[ℂ,a] (v d)
      map_add' := ?_
      map_smul' := ?_ }
  · intro g h
    simp only [LinearMap.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
  · intro c g
    simp only [LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    exact (ModuleCat.ExtendScalars.smul_tmul (M := ModuleCat.of ℂ V) a c (g (s d)) (v d)).symm


section






end


end HodgeAtoms
