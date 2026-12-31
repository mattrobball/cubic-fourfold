module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.tensor_addition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition.trivial
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- For a nonzero homogeneous cubic in six variables, every integer twist on its
canonical hypersurface is invertible. The zero twist is the structure sheaf, tensoring
twists adds their integer indices, and the twist of degree three is the triple tensor
product of the degree-one twist. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition"]
theorem «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
    let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let twist : ℤ → Scheme.Modules X := fun k =>
      (Scheme.Modules.pullback i).obj
        (Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) k)
    (∀ k : ℤ, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist k)) ∧
      Nonempty
        ((Scheme.Modules.pullback i).obj
            (Proj.twistingSheaf
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (0 : ℤ)) ≅
          SheafOfModules.unit X.ringCatSheaf) ∧
      (∀ a b : ℤ,
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist a) ∧
          TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist b) ∧
          TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist (a + b)) ∧
          Nonempty
            (SheafOfModules.tensorProduct X.sheaf (twist a) (twist b) ≅
              twist (a + b))) ∧
      Nonempty
        (twist (3 : ℤ) ≅
          SheafOfModules.tensorProduct X.sheaf
            (SheafOfModules.tensorProduct X.sheaf (twist 1) (twist 1))
            (twist 1)) := by
  let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
  let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
  let twist : ℤ → Scheme.Modules X := fun k =>
    (Scheme.Modules.pullback i).obj
      (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) k)
  change (∀ k : ℤ,
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist k)) ∧
    Nonempty
      ((Scheme.Modules.pullback i).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (0 : ℤ)) ≅
        SheafOfModules.unit X.ringCatSheaf) ∧
    (∀ a b : ℤ,
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist a) ∧
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist b) ∧
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (twist (a + b)) ∧
        Nonempty
          (SheafOfModules.tensorProduct X.sheaf (twist a) (twist b) ≅
            twist (a + b))) ∧
    Nonempty
      (twist (3 : ℤ) ≅
        SheafOfModules.tensorProduct X.sheaf
          (SheafOfModules.tensorProduct X.sheaf (twist 1) (twist 1))
          (twist 1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact (cubicHypersurface_twist_tensor_addition F hF hhom k 0).1
  · exact cubicHypersurface_zero_twist_is_structure_sheaf F hF hhom
  · intro a b
    exact cubicHypersurface_twist_tensor_addition F hF hhom a b
  · classical
    obtain ⟨e₁⟩ :=
      (cubicHypersurface_twist_tensor_addition F hF hhom (1 : ℤ) 1).2.2.2
    obtain ⟨e₂⟩ :=
      (cubicHypersurface_twist_tensor_addition F hF hhom (2 : ℤ) 1).2.2.2
    exact ⟨(SheafOfModules.tensorProductCongrLeft X.sheaf e₁ ≪≫ e₂).symm⟩

end HodgeAtoms
