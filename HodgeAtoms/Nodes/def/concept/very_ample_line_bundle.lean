module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

universe u

/-- An invertible sheaf is very ample over the base field when a basis of its entire
space of global sections gives a closed immersion into projective space. On every
standard projective chart, the corresponding basis section trivializes the sheaf,
and the other sections have the pulled-back projective coordinate ratios.

The predicate is defined for every scheme over the field; in particular it applies
to the nonempty proper schemes in the mathematical contract. -/
@[blueprint "def.concept.very_ample_line_bundle"]
def IsVeryAmple (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) : Prop :=
  ∃ (r : ℕ) (s : Module.Basis (Fin (r + 1)) K Γ(L.obj, ⊤))
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)),
    IsClosedImmersion j ∧
    j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K 0))) =
      X ↘ Spec (.of K) ∧
    ∀ i : Fin (r + 1),
      ∃ t : SheafOfModules.free
          (R := X.ringCatSheaf.over
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i))) PUnit ≅
          L.obj.over
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i)),
        L.obj.presheaf.map
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i)).leTop.op (s i) =
          Scheme.Modules.trivializationGenerator L.obj t ∧
        ∀ a : Fin (r + 1),
          L.obj.presheaf.map
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i)).leTop.op (s a) =
            j.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
                (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
                (MvPolynomial.X i)
                (HomogeneousLocalization.Away.mk
                  (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
                  (MvPolynomial.isHomogeneous_X K i) 1 (MvPolynomial.X a)
                  (by simpa using MvPolynomial.isHomogeneous_X K a))) •
              L.obj.presheaf.map
                (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
                  (MvPolynomial.X i)).leTop.op (s i)

end HodgeAtoms
