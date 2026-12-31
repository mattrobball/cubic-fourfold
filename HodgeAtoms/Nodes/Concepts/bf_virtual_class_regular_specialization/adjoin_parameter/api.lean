module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.kresch_local_residue
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.kresch_local_residue
import all HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesBasic

public section
open Polynomial
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Stabilization by a coordinate in the first centre preserves both
parameters, and sends each old coefficient to its constant polynomial. -/
theorem regularSpecialization_adjoinParameter {R : Type} [CommRing R] (I J : Ideal R) :
    let I' := I.map Polynomial.C ⊔ Ideal.span {Polynomial.X}
    let J' := J.map Polynomial.C
    let e := (doubleExtRees_adjoin_var_equiv I J).symm
    e (C (u I J)) = u I' J' ∧ e (C (v I J)) = v I' J' ∧
    ∀ a : doubleExtRees I J, (e (C a)).val =
      AddMonoidAlgebra.mapAlgHom (ℤ × ℤ) (CAlgHom (R := R) (A := R)) a.val := by
  intro I' J' e
  have h (a : doubleExtRees I J) : (e (C a)).val =
      AddMonoidAlgebra.mapAlgHom (ℤ × ℤ) (CAlgHom (R := R) (A := R)) a.val := by
    refine (congrArg (fun w : doubleExtRees I' J' => w.val)
      (Polynomial.eval₂_C (a := a) _ _)).trans ?_
    rfl
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, h⟩
  · rw [h]
    exact (AddMonoidAlgebra.mapAlgHom_single (CAlgHom (R := R) (A := R))
      ((-1, 0) : ℤ × ℤ) 1).trans (congrArg (AddMonoidAlgebra.single _) (map_one _))
  · rw [h]
    exact (AddMonoidAlgebra.mapAlgHom_single (CAlgHom (R := R) (A := R))
      ((0, -1) : ℤ × ℤ) 1).trans (congrArg (AddMonoidAlgebra.single _) (map_one _))

end HodgeAtoms.Stack
