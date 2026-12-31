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




/-- The second collision-chart morphism `Spec A[u] ⟶ Spec A[t]`, induced by the `A`-algebra
endomorphism fixing coefficients in `A` and sending the indeterminate `t` to `s * u`.
This is the base change along `Spec A ⟶ Spec ℤ[s]` of the `s`-chart of the universal collision
blowup `Bl_{(t, s)} Spec ℤ[s, t]`. -/
def collisionChartMap₁ (A : Type) [CommRing A] (s : A) :
    Spec (.of (Polynomial A)) ⟶ Spec (.of (Polynomial A)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := A) (Polynomial.C s * Polynomial.X)).toRingHom)





end HodgeAtoms.Stack
