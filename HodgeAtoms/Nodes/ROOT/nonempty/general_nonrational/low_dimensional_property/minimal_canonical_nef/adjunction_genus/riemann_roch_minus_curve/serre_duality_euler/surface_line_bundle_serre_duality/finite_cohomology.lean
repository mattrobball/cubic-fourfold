module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.AlgebraicSurfaceOverField
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild3
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4_canonical_invertible

public section
open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules
namespace HodgeAtoms

/-- Finite-dimensionality of the cohomology of an invertible sheaf and its Serre dual on a smooth projective complex surface. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_cohomology"]
theorem surfaceLineBundleFiniteCohomology
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.SmoothOfRelativeDimension 2 S.structureMap]
    (hSdim : topologicalKrullDim S.scheme = 2)
    (hS : AlgebraicSurfaceOverField S.scheme S.structureMap)
    (M : S.scheme.Modules)
    [TauCeti.SheafOfModules.IsInvertible M] :
    letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
    letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
    letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
    let ωS := HodgeAtoms.canonicalSheaf S.over 2
    let Mdual := SheafOfModules.dual (R := S.scheme.sheaf) M
    let F := M
    let Fdual := TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf ωS Mdual
    ∀ q : ℕ,
      letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme F q
      letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Fdual q
      FiniteDimensional ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) ∧
      FiniteDimensional ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fdual q) := by
  intro ωS Mdual F Fdual q
  letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
  haveI : TauCeti.SheafOfModules.IsInvertible ωS :=
    HodgeAtoms.canonicalSheaf_isInvertibleGeneral S.over 2
  haveI : TauCeti.SheafOfModules.IsInvertible Mdual :=
    SheafOfModules.IsInvertible.dual M
  haveI : TauCeti.SheafOfModules.IsInvertible Fdual :=
    TauCeti.SheafOfModules.IsInvertible.tensorProduct
  haveI : F.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := F)
  haveI : Fdual.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := Fdual)
  haveI : IsProper S.structureMap := inferInstance
  haveI : IsProper (S.scheme ↘ AlgebraicGeometry.Spec (.of ℂ)) :=
    inferInstanceAs (IsProper S.structureMap)
  exact ⟨Scheme.Modules.finite_cohomology_of_isProper ℂ F q,
    Scheme.Modules.finite_cohomology_of_isProper ℂ Fdual q⟩

end HodgeAtoms

end
