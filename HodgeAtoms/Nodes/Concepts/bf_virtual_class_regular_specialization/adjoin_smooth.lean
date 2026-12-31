module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.adjoin_parameter.api
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.RegularSchemes
import Mathlib.Algebra.MvPolynomial.Equiv

public section
open CategoryTheory AlgebraicGeometry Polynomial
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- The change of double deformation obtained by adding a coordinate to
the first centre is smooth with geometrically integral fibres. -/
theorem regularSpecialization_adjoinSmooth {R : Type} [CommRing R] (I J : Ideal R) :
    let I' := I.map Polynomial.C ⊔ Ideal.span {Polynomial.X}
    let J' := J.map Polynomial.C
    let B := doubleExtRees I J
    let D := doubleExtRees I' J'
    ∃ φ : B →+* D, φ (u I J) = u I' J' ∧ φ (v I J) = v I' J' ∧
      (∀ a : B, (φ a).val = AddMonoidAlgebra.mapAlgHom (ℤ × ℤ)
        (CAlgHom (R := R) (A := R)) a.val) ∧
      Smooth (Spec.map (CommRingCat.ofHom φ)) ∧
      GeometricallyIntegral (Spec.map (CommRingCat.ofHom φ)) := by
  intro I' J' B D
  let e := (doubleExtRees_adjoin_var_equiv I J).symm
  let φ : B →+* D := e.toRingEquiv.toRingHom.comp Polynomial.C
  obtain ⟨hu, hv, hc⟩ := regularSpecialization_adjoinParameter I J
  refine ⟨φ, hu, hv, hc, ?_⟩
  let F := MvPolynomial.uniqueAlgEquiv B Unit
  let G := F.toRingEquiv.trans e.toRingEquiv
  let S := Spec (.of B)
  let h := Spec.map G.toCommRingCatIso.hom ≫ (AffineSpace.SpecIso Unit (.of B)).inv
  have sq : IsPullback h (Spec.map (CommRingCat.ofHom φ)) (𝔸(Unit; S) ↘ S) (𝟙 S) := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [Category.comp_id, show h = _ from rfl, Category.assoc,
      AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    apply congrArg Spec.map
    apply ConcreteCategory.hom_ext
    intro a
    exact congrArg e (F.commutes a)
  exact ⟨MorphismProperty.of_isPullback sq (Stacks.AlgebraicGeometry.AffineSpace.smooth_over Unit S),
    MorphismProperty.of_isPullback sq (inferInstance : GeometricallyIntegral (𝔸(Unit; S) ↘ S))⟩

end HodgeAtoms.Stack
