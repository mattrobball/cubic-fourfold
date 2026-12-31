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



/-- The `t`-chart morphism `Spec (A[t,v]/(tv - s)) ⟶ Spec A[t]`, induced by the
`A`-algebra map fixing coefficients and sending `t` to the first coordinate of the relative
node algebra. -/
def collisionChartMap₀ (A : Type) [CommRing A] (s : A) :
    Spec (.of (NodeAlgebra A s)) ⟶ Spec (.of (Polynomial A)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := A) (NodeAlgebra.coord s 0)).toRingHom)






end HodgeAtoms.Stack
