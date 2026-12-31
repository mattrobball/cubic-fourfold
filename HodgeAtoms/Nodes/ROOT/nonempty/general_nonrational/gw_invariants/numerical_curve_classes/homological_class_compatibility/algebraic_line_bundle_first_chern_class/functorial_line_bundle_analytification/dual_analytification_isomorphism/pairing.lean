module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TauCeti.SheafOfModules TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The algebraic duality pairing on chart overlaps: the regular function obtained by
evaluating the chosen generator of the dual sheaf `L^∨ = 𝓗om(L, 𝒪)` on the chart `i`
(viewed through `SheafOfModules.ihomObjEquiv` as a morphism `L|_U ⟶ 𝒪|_U`) on the
chosen generator of `L` on the chart `j`, restricted to the overlap. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.pairing"]
noncomputable def dualAnalytificationPairing (Y : Over (Spec ↧ℂ)) (L : InvertibleSheaf Y.left)
    (i : (LocalTrivializations.ofIsInvertible (InvertibleSheaf.dual L).obj).I)
    (j : (LocalTrivializations.ofIsInvertible L.obj).I) :
    Γ(Y.left, (LocalTrivializations.ofIsInvertible (InvertibleSheaf.dual L).obj).X i ⊓
      (LocalTrivializations.ofIsInvertible L.obj).X j) :=
  ((L.obj.ihomObjEquiv (SheafOfModules.unit Y.left.ringCatSheaf) _
      (cast (congrArg (fun M : SheafOfModules Y.left.ringCatSheaf => (M.val.obj (op _) : Type _))
        (InvertibleSheaf.dual_obj L))
        (Scheme.Modules.trivializationGenerator (InvertibleSheaf.dual L).obj
          ((LocalTrivializations.ofIsInvertible (InvertibleSheaf.dual L).obj).iso i))))).val.app
      (op (Over.mk (homOfLE inf_le_left)))
    (L.obj.presheaf.map (homOfLE inf_le_right).op
      (Scheme.Modules.trivializationGenerator L.obj
        ((LocalTrivializations.ofIsInvertible L.obj).iso j)))

end HodgeAtoms
