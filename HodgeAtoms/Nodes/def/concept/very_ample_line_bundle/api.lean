module

public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
import all HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle

public section

open CategoryTheory AlgebraicGeometry Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

universe u

/-- The complete linear system criterion for very ampleness, including the chart equations. -/
theorem IsVeryAmple_iff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) :
    IsVeryAmple K X L ↔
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
                      (MvPolynomial.X i)).leTop.op (s i) := by
  rfl

end HodgeAtoms
