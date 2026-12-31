module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- The algebraic first Chern class on an open source is independent of which of two compatible
factorizations is used to pull back the line bundle. -/
@[blueprint "analytic_chern_flat_restriction_y_local_compatibility"]
theorem analyticChernFlatRestrictionYLocalCompatibility
    (W U V Y : Over (Spec ↧ℂ))
    (fU : W ⟶ U) (iU : U ⟶ Y) (fV : W ⟶ V) (iV : V ⟶ Y)
    (hcomp : fU ≫ iU = fV ≫ iV)
    (dW dU dV : ℕ)
    [SmoothOfRelativeDimension dW W.hom]
    [T2Space (ComplexPoint W)] [SecondCountableTopology (ComplexPoint W)]
    [SmoothOfRelativeDimension dU U.hom]
    [T2Space (ComplexPoint U)] [SecondCountableTopology (ComplexPoint U)]
    [SmoothOfRelativeDimension dV V.hom]
    [T2Space (ComplexPoint V)] [SecondCountableTopology (ComplexPoint V)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    algebraicLineBundleFirstChernClass W dW
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback fU.left).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iU.left).obj L)) =
    algebraicLineBundleFirstChernClass W dW
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback fV.left).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iV.left).obj L)) := by
  let MU := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback fU.left).obj
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iU.left).obj L)
  let MV := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback fV.left).obj
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iV.left).obj L)
  have hcompLeft : fU.left ≫ iU.left = fV.left ≫ iV.left :=
    congrArg (fun g : W ⟶ Y => g.left) hcomp
  have eU : MU ≅
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (fU.left ≫ iU.left)).obj L := by
    simpa only [Functor.comp_obj, MU] using
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp fU.left iU.left).app L
  have eV : MV ≅
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (fV.left ≫ iV.left)).obj L := by
    simpa only [Functor.comp_obj, MV] using
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp fV.left iV.left).app L
  have hobj :
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (fU.left ≫ iU.left)).obj L =
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (fV.left ≫ iV.left)).obj L := by
    rw [hcompLeft]
  let e : MU ≅ MV := eU ≪≫ eqToIso hobj ≪≫ eV.symm
  exact algebraicLineBundleFirstChernClass_of_iso W dW ⟨asIso e.hom.hom⟩

end HodgeAtoms
