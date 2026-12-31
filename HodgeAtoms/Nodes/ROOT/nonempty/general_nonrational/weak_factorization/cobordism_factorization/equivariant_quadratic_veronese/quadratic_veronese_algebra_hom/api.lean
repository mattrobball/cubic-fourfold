module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
universe u
/-- The quadratic Veronese algebra homomorphism is a symmetric-algebra lift whose degree-one
map is an epimorphism. -/
theorem quadraticVeroneseAlgebraHom_eq_lift {X : Scheme.{u}} (E : QuasicoherentSheaf X) :
    ∃ ψ : (⟨(SheafOfModules.symmetricPower X.sheaf 2).obj E.obj, inferInstance⟩ : QuasicoherentSheaf X) ⟶
        GradedQuasicoherentAlgebra.degreeOne.obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj E) 2),
      quadraticVeroneseAlgebraHom E = gradedSymmetricAlgebraLift ψ ∧ Epi ψ.hom := by
  refine ⟨_, rfl, ?_⟩
  simp only [ObjectProperty.homMk_hom]
  infer_instance

/-- The quadratic Veronese algebra homomorphism is the symmetric-algebra lift of the
canonical identification of `Sym² E` with the degree-one component of `(Sym E)^{(2)}`
(as an `eqToHom` of modules). -/
theorem quadraticVeroneseAlgebraHom_eq_lift_eqToHom {X : Scheme.{u}} (E : QuasicoherentSheaf X) :
    ∃ h : ((SheafOfModules.symmetricPower X.sheaf 2).obj E.obj : X.Modules) =
        (GradedQuasicoherentAlgebra.degreeOne.obj
          (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj E) 2)).obj,
      quadraticVeroneseAlgebraHom E =
        gradedSymmetricAlgebraLift (ObjectProperty.homMk (eqToHom h)) ∧ Epi (eqToHom h) := by
  refine ⟨?_, rfl, ?_⟩
  · rw [GradedQuasicoherentAlgebra.degree_obj_obj]
    have h1 : (veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj E) 2).obj.X 1 =
        ((gradedSymmetricAlgebra X).obj E).obj.X 2 :=
      CommMon.veronese_X _ 2 1
    rw [h1]
    exact (gradedSymmetricAlgebra_obj_obj_X E 2).symm
  · infer_instance
end HodgeAtoms
