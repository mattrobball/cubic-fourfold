module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation3 (prettyPrint := false) "δ[" A ", " B "] " f:max =>
  (ObjectProperty.homMk ((MonoidalClosed.pre
      (InducedCategory.Hom.hom (show A ⟶ B from f))).app (𝟙_ _)) :
    FiniteLocallyFreeSheaf.dual B ⟶ FiniteLocallyFreeSheaf.dual A)

/-- The dual of any finite locally free model of `schemeTautologicalIncl` agrees with the
degree-one quotient followed by the canonical biduality and source identifications. -/
theorem schemeTautologicalIncl_dual_eq_aux {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (h₁ : (InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E)) =
        FiniteLocallyFreeSheaf.dual
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalO1 (dualQuasicoherent E))))
    (inclf : ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ⟶
        (FiniteLocallyFreeSheaf.pullback
          (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))).obj E)
    (hincl : inclf.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) E) =
      schemeTautologicalIncl E)
    (Q : (FiniteLocallyFreeSheaf.pullback
          (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))).obj E.dual ⟶
      (InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalO1 (dualQuasicoherent E)))
    (hQ : Q.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) E.dual) ≫ schemeDegreeOneQuotient E) :
    (FiniteLocallyFreeSheaf.pullbackDualIso
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map inclf.op =
      Q ≫ (FiniteLocallyFreeSheaf.evalIso ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalO1 (dualQuasicoherent E)))).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op (FiniteLocallyFreeSheaf.dual
            ((InvertibleSheaf.toFiniteLocallyFree _).obj
              (schemeTautologicalO1 (dualQuasicoherent E)))))
          (Y := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent E))))
          (eqToHom h₁).op :=
  schemeTautologicalIncl_dual_eq_api E h₁ inclf hincl Q hQ

end HodgeAtoms.Stack
