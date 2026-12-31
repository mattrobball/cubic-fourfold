module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_gaga_equiv
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Topology.Instances.ENat
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules _root_.AlgebraicGeometry.Scheme.Modules
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth projective integral scheme `X` over `ℂ` of relative dimension `d`, the algebraic
coherent cohomology groups `H^q(X, O_X)` and `H^q(X, Ω¹_X)` are `ℂ`-linearly isomorphic to the
Dolbeault cohomology groups `H^{0,q}` and `H^{1,q}` of the complex manifold `X(ℂ)`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_cohomology_dolbeault"]
theorem coherent_cohomology_dolbeault
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)] (q : ℕ) :
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
        (SheafOfModules.unit X.left.ringCatSheaf) q
    letI : Module ℂ (Cohomology (X.left.relativeDifferentials ℂ) q) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
        (X.left.relativeDifferentials ℂ) q
    Nonempty (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q ≃ₗ[ℂ]
        TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ 0 q) ∧
      Nonempty (Cohomology (X.left.relativeDifferentials ℂ) q ≃ₗ[ℂ]
        TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ 1 q) := by
  have hLFT : LocallyOfFiniteType X.hom := inferInstance
  obtain ⟨⟨e₁, -⟩, ⟨e₂, -⟩⟩ := coherent_gaga_equiv X hLFT q
  obtain ⟨⟨f₁⟩, ⟨f₂⟩⟩ := analytic_to_dolbeault X d hLFT q
  exact ⟨⟨e₁.trans f₁⟩, ⟨e₂.trans f₂⟩⟩

end HodgeAtoms
