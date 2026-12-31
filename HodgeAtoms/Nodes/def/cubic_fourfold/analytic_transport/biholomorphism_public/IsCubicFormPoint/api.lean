module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
import all HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The two defining properties of a cubic form point, as a pair: `b` is a section of the
structure morphism of the projective space of cubics, and a homogeneous element of the
symmetric algebra lies in the homogeneous ideal of the point if and only if it evaluates
to zero at `F`. -/
theorem IsCubicFormPoint.section_and_ideal
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : HodgeAtoms.IsCubicFormPoint F hhom b) :
    let Vdual := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) →ₗ[ℂ] ℂ
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    b ≫ «def.parameter_space_of_cubics.projective_space_of_forms».hom = 𝟙 _ ∧
      ∀ (d : ℕ) (s : SymmetricAlgebra ℂ Vdual) (_ : s ∈ 𝒜 d),
        s ∈ (show ProjectiveSpectrum 𝒜 from
            b.base (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
          SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) ⟨F, hhom⟩) s = 0 :=
  hb

/-- The converse of `IsCubicFormPoint.section_and_ideal`: the section property and the
homogeneous-ideal criterion imply that `b` is the cubic form point represented by `F`. -/
theorem IsCubicFormPoint.of_section_and_ideal
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (h : let Vdual := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) →ₗ[ℂ] ℂ
      let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
      letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
      b ≫ «def.parameter_space_of_cubics.projective_space_of_forms».hom = 𝟙 _ ∧
        ∀ (d : ℕ) (s : SymmetricAlgebra ℂ Vdual) (_ : s ∈ 𝒜 d),
          s ∈ (show ProjectiveSpectrum 𝒜 from
              b.base (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
            SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) ⟨F, hhom⟩) s = 0) :
    HodgeAtoms.IsCubicFormPoint F hhom b :=
  h

end HodgeAtoms

end
