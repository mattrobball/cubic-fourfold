module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_graded_algebra
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The canonical graded algebra homomorphism `Sym(Sym² E) ⟶ (Sym E)^{(2)}` extending the
identity on `Sym² E = (Sym E)^{(2)}_1`, sending degree `d` into degree `2d`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom"]
noncomputable def quadraticVeroneseAlgebraHom {X : Scheme.{u}} (E : QuasicoherentSheaf X) :
    (gradedSymmetricAlgebra X).obj
        ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj E.obj, inferInstance⟩ ⟶
      veroneseGradedAlgebra ((gradedSymmetricAlgebra X).obj E) 2 :=
  let A := (gradedSymmetricAlgebra X).obj E
  let hdeg :
      ((SheafOfModules.symmetricPower X.sheaf 2).obj E.obj : X.Modules) =
        (GradedQuasicoherentAlgebra.degreeOne.obj (veroneseGradedAlgebra A 2)).obj := by
    rw [GradedQuasicoherentAlgebra.degree_obj_obj]
    have h1 : (veroneseGradedAlgebra A 2).obj.X 1 = A.obj.X 2 :=
      CommMon.veronese_X A.obj 2 1
    rw [h1]
    exact (gradedSymmetricAlgebra_obj_obj_X E 2).symm
  gradedSymmetricAlgebraLift (ObjectProperty.homMk (eqToHom hdeg))

end HodgeAtoms

end
