module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.AlgebraicGeometry.LineBundle.Dual

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

universe u

namespace HodgeAtoms

/-- If the sheaf of relative differentials of a smooth curve is isomorphic to a line bundle, the
class of the tangent determinant is the inverse of the class of that line bundle. -/
theorem tangentDeterminant_one_lineBundleClass (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (CommRingCat.of R))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (CommRingCat.of R))]
    (L : InvertibleSheaf X) (i : X.relativeDifferentials R ≅ L.obj) :
    LineBundleClass.mk (tangentDeterminant (R := R) (X := X) 1) = (LineBundleClass.mk L)⁻¹ := by
  haveI : Smooth (X ↘ Spec (CommRingCat.of R)) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨E, hT, hE⟩ := exists_tangentDeterminant_eq R X 1
  rw [hE, LineBundleClass.inv_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((FiniteLocallyFreeSheaf.determinantOneIso X).app E) ≪≫
    eqToIso ((congrArg ObjectProperty.FullSubcategory.obj hT).trans
      (FiniteLocallyFreeSheaf.dual_obj _)) ≪≫
    eqToIso (congrArg (SheafOfModules.dual (R := X.sheaf))
      (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X)) ≪≫
    SheafOfModules.dualIso (R := X.sheaf) i ≪≫
    eqToIso (InvertibleSheaf.dual_obj L).symm⟩

end HodgeAtoms
