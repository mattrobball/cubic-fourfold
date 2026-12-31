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

universe u


/-- Second split-node branch map `Spec (K[y,u]/(yu)) ⟶ Spec (K[x,y]/(xy))`,
induced by the `K`-algebra homomorphism `K[x,y]/(xy) → K[y,u]/(yu)` fixing
coefficients in `K` and sending `x ↦ 0` and `y ↦ y`. -/
def splitBranchMap₁ (K : Type u) [CommRing K] :
    Spec (.of (NodeAlgebra K (0 : K))) ⟶ Spec (.of (NodeAlgebra K (0 : K))) :=
  let ringMap : NodeAlgebra K (0 : K) →ₐ[K] NodeAlgebra K (0 : K) :=
    NodeAlgebra.lift (0 : K) 0 (NodeAlgebra.coord (0 : K) 0) (by simp)
  Spec.map (CommRingCat.ofHom ringMap.toRingHom)







end HodgeAtoms.Stack
