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





/-- First branch chart `Spec (A[x,v]/(xv - x₀)) ⟶ Spec (A[x,y]/(xy - x₀y₀))`
(`x ↦ x, y ↦ y₀ v`) of the relative node extra-mark modification. -/
def nodeChartMap₀ (A : Type) [CommRing A] (x₀ y₀ : A) :
    Spec (.of (NodeAlgebra A x₀)) ⟶ Spec (.of (NodeAlgebra A (x₀ * y₀))) :=
  Spec.map (CommRingCat.ofHom
    (NodeAlgebra.lift (R := A) (x₀ * y₀)
      (NodeAlgebra.coord x₀ 0)
      (algebraMap A _ y₀ * NodeAlgebra.coord x₀ 1)
      (by
        rw [← mul_assoc, mul_comm (NodeAlgebra.coord x₀ 0) (algebraMap A _ y₀),
          mul_assoc, NodeAlgebra.coord_zero_mul_coord_one, ← map_mul, mul_comm])).toRingHom)




end HodgeAtoms.Stack
