module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public noncomputable section


open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexPoint
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The standard free pair of the rank-one torus: nonzero vectors with `s + 1` coordinates. -/
abbrev standardBorelPair (s : ℕ) :=
  (mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)).pair

/-- Coordinates on the standard free pair, identifying its quotient with the finite model of the
classifying space. -/
@[blueprint "HodgeAtoms.StandardBorelBase"]
structure StandardBorelBase (s : ℕ) where
  /-- The complex points of the quotient. -/
  points : ComplexPoint (standardBorelPair s).quotient ≃ₜ borelApproximation PUnit.{1} s
  /-- The coordinates of the free space. -/
  coordinates : ComplexPoint (standardBorelPair s).torsorObject.E ≃ₜ
    Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)
  /-- The labels of the coordinates. -/
  labels : ULift.{0} (Fin (standardBorelPair s).dimension) ≃
    ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1))
  /-- The coordinates are the linear coordinates. -/
  coordinates_val : ∀ (u : ComplexPoint (standardBorelPair s).torsorObject.E) (j : Fin (s + 1)),
    letI := (standardBorelPair s).action
    letI := (standardBorelPair s).torsorObject.act
    (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((u ≫ (standardBorelPair s).openTorsor.eps).left.appTop
        (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))

/-- The algebraic finite model of the homotopy quotient of a smooth projective variety, over fixed
coordinates of the base. -/
@[blueprint "HodgeAtoms.StandardBorelStage"]
structure StandardBorelStage {s : ℕ} (b : StandardBorelBase s) (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)] where
  /-- The associated bundle over the quotient. -/
  bundle : Over (standardBorelPair s).quotient.left
  /-- The complex points of the associated bundle. -/
  points : ComplexPoint ((Over.map (standardBorelPair s).quotient.hom).obj bundle) ≃ₜ
    borelApproximation (ComplexPoint W.over) s
  /-- The quotient morphism from the product. -/
  cover : (standardBorelPair s).torsorObject.E ⊗ W.over ⟶
    (Over.map (standardBorelPair s).quotient.hom).obj bundle
  chart : BorelAssociatedBundleChart s (standardBorelPair s).torsorObject.E W.over
    (standardBorelPair s).quotient bundle (standardBorelPair s).torsorObject.π cover
    b.coordinates b.points points
  associated :
    letI := (standardBorelPair s).torsorObject.act
    IsAlgebraicAssociatedBundle
      (ModObj.smul (M := (T₁).X) (X := (standardBorelPair s).torsorObject.E))
      (ModObj.smul (M := (T₁).X) (X := W.over)) (standardBorelPair s).torsorObject.π bundle cover
  isIntegral : IsIntegral ((Over.map (standardBorelPair s).quotient.hom).obj bundle).left
  isProjective : IsProjective ((Over.map (standardBorelPair s).quotient.hom).obj bundle).hom
  smooth : SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
    ((Over.map (standardBorelPair s).quotient.hom).obj bundle).hom

namespace StandardBorelStage

variable {s : ℕ} {b : StandardBorelBase s} {W : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]

/-- The finite model as a smooth projective variety. -/
abbrev variety (V : StandardBorelStage b W) : SmoothProjectiveComplexVariety :=
  letI := V.isIntegral
  letI := V.isProjective
  letI := V.smooth
  { scheme := ((Over.map (standardBorelPair s).quotient.hom).obj V.bundle).left
    structureMap := ((Over.map (standardBorelPair s).quotient.hom).obj V.bundle).hom
    smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }

/-- The inclusion of the fibre through a point of the free space. -/
abbrev fibre (V : StandardBorelStage b W) (w : ComplexPoint (standardBorelPair s).torsorObject.E) :
    W.over ⟶ V.variety.over :=
  lift (Over.homMk (W.over.hom ≫ w.left) (by
    rw [Category.assoc, w.w]; exact Category.comp_id _)) (𝟙 W.over) ≫ V.cover

end StandardBorelStage

end HodgeAtoms
