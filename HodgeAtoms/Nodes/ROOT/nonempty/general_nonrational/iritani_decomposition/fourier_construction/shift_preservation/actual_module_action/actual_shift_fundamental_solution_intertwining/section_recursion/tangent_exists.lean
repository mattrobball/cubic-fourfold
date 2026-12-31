module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsLocallyFree
import StacksFrontier.AlgebraicGeometry.ModuleLimits.FiniteLocallyFree

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- A smooth morphism has a relative tangent sheaf: a locally free sheaf of finite rank whose dual is
the sheaf of differentials. -/
@[blueprint "HodgeAtoms.exists_dual_iso_cotangentSheaf"]
theorem exists_dual_iso_cotangentSheaf {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] :
    ∃ Tan : FiniteLocallyFreeSheaf X, Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf f) := by
  have h : Scheme.Modules.isFiniteLocallyFree X
      (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f) := by
    have hE := Stacks.AlgebraicGeometry.Scheme.Hom.isFiniteLocallyFree_relativeDifferentials f
    refine ⟨?_, hE.isFinitePresentation⟩
    obtain ⟨q, hq, -⟩ := hE.exists_isFiniteLocallyFreeData
    exact ⟨q, hq⟩
  let Om : FiniteLocallyFreeSheaf X := ⟨_, h⟩
  exact ⟨Om.dual, ⟨((ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.evalIso Om)).symm ≪≫
    Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso f⟩⟩

end HodgeAtoms
