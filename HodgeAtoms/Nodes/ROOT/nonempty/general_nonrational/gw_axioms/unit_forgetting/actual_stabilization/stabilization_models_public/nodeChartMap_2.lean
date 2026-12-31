module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.RingTheory.Node.Branches
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack






/-- For a commutative ring `A` and `x₀ y₀ : A`, the second branch chart morphism
`Spec (NodeAlgebra A y₀) ⟶ Spec (NodeAlgebra A (x₀ * y₀))` of the relative node
extra-mark modification, induced by the `A`-algebra homomorphism fixing `A` and
sending the target coordinates `x` and `y` to `x₀ * u` and `y`, respectively,
where `y` and `u` are the source coordinates. -/
def nodeChartMap₁ (A : Type) [CommRing A] (x₀ y₀ : A) :
    Spec (.of (NodeAlgebra A y₀)) ⟶ Spec (.of (NodeAlgebra A (x₀ * y₀))) :=
  Spec.map (CommRingCat.ofHom
    (NodeAlgebra.lift (R := A) (x₀ * y₀)
      (algebraMap A _ x₀ * NodeAlgebra.coord y₀ 1)
      (NodeAlgebra.coord y₀ 0)
      (by
        rw [mul_assoc, mul_comm (NodeAlgebra.coord y₀ 1) (NodeAlgebra.coord y₀ 0),
          NodeAlgebra.coord_zero_mul_coord_one, ← map_mul])).toRingHom)



end HodgeAtoms.Stack
