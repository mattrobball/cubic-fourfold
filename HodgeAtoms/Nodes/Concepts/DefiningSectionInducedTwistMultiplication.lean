module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import HodgeAtoms.Nodes.«def».serre_twist_multiplication_public.serreTwistMultiplication

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For the standard projective space `P = Proj ℂ[x₀,…,x₅]`, let `F` be a homogeneous
polynomial of degree three. For every integer `k`, the defining-section-induced twist
multiplication is the `𝒪_P`-linear morphism `𝒪_P(k - 3) ⟶ 𝒪_P(k)` obtained by tensoring the
global section of `𝒪_P(3)` represented by `F` with `𝒪_P(k - 3)` and applying the canonical
Serre-twist multiplication. On homogeneous local fractions this morphism acts by multiplication
by `F`. -/
@[blueprint "change.d936d31af5372697a3a5fb89"]
def definingSectionInducedTwistMultiplication
    (F : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) (k : ℤ) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    Proj.twistingSheaf 𝒜 (k - 3) ⟶ Proj.twistingSheaf 𝒜 k := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let X := Proj 𝒜
  let O3 : X.Modules := Proj.twistingSheaf 𝒜 3
  let Okm3 : X.Modules := Proj.twistingSheaf 𝒜 (k - 3)
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let sTop : O3.val.obj (Opposite.op ⊤) := AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 3) rfl ⊤ F
  let s : O3.sections := O3.val.sectionsMk
    (fun U => (O3.val.map (homOfLE le_top).op).hom sTop)
    (by
      intro U V f
      have hcomp : (homOfLE le_top).op ≫ f = (homOfLE le_top).op :=
        Subsingleton.elim _ _
      rw [← O3.val.map_comp_apply (homOfLE le_top).op f, hcomp])
  let sectionMap : OX ⟶ O3 := (SheafOfModules.unitHomEquiv O3).symm s
  let tensor : X.Modules := TauCeti.SheafOfModules.tensorProduct X.sheaf O3 Okm3
  let hTensor : tensor ≅ O3 ⊗ Okm3 :=
    TauCeti.SheafOfModules.tensorProductIso X.sheaf O3 Okm3 ≪≫
      (O3.tensorUnderlyingIso Okm3).symm
  let insertSection : Okm3 ⟶ tensor :=
    (λ_ Okm3).inv ≫ (sectionMap ⊗ₘ 𝟙 Okm3) ≫ hTensor.inv
  have hindex : (3 : ℤ) + (k - 3) = k := by omega
  simpa [hindex] using insertSection ≫ serreTwistMultiplication 𝒜 3 (k - 3)

end HodgeAtoms

end
