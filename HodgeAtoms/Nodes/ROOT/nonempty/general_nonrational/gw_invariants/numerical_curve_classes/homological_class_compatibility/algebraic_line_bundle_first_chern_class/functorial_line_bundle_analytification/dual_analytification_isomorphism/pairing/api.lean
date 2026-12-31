module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.pairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.pairing

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms

/-- The dual frame pairing is the evaluation of the restricted frame generators. -/
theorem dualAnalytificationPairing_evaluation {Y : Scheme}
    (pY : Y ⟶ Spec (CommRingCat.of ℂ)) (L : InvertibleSheaf Y)
    (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj).I)
    (j : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I) :
    let td := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj
    let tl := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let W := td.X i ⊓ tl.X j
    dualAnalytificationPairing (Over.mk pY) L i j =
      ((ihom.ev L.obj).app (𝟙_ Y.Modules)).val.app (op W)
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
          L.obj ((ihom L.obj).obj (𝟙_ Y.Modules))).app (op W)
          ((L.obj.presheaf.map (infLERight (td.X i) (tl.X j)).op
            (Scheme.Modules.trivializationGenerator L.obj (tl.iso j))) ⊗ₜ[Γ(Y, W)]
            ((eqToHom (InvertibleSheaf.dual_obj L)).val.app (op W)
              (L.dual.obj.presheaf.map (infLELeft (td.X i) (tl.X j)).op
                (Scheme.Modules.trivializationGenerator L.dual.obj (td.iso i)))))) := by
  dsimp only
  symm
  let td := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.dual.obj
  let tl := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let W := td.X i ⊓ tl.X j
  let d := Scheme.Modules.trivializationGenerator L.dual.obj (td.iso i)
  let m := L.obj.presheaf.map (infLERight (td.X i) (tl.X j)).op
    (Scheme.Modules.trivializationGenerator L.obj (tl.iso j))
  have hcast : (eqToHom (InvertibleSheaf.dual_obj L)).val.app (op W)
      (L.dual.obj.presheaf.map (infLELeft (td.X i) (tl.X j)).op d) =
      ((ihom L.obj).obj (𝟙_ Y.Modules)).val.map (infLELeft (td.X i) (tl.X j)).op
        (cast (congrArg (fun M : Y.Modules => (M.val.obj (op (td.X i)) : Type _))
          (InvertibleSheaf.dual_obj L)) d) := by
    have transport {A B : Y.Modules} (e : A = B) {U V : Y.Opens}
        (g : U ⟶ V) (s : Γ(A, V)) :
        (eqToHom e).val.app (op U) (A.val.map g.op s) =
          B.val.map g.op (cast (congrArg (fun M : Y.Modules => (M.val.obj (op V) : Type _)) e) s) := by
      subst B
      rfl
    exact transport (InvertibleSheaf.dual_obj L) _ _
  unfold dualAnalytificationPairing
  erw [SheafOfModules.ihom_ev_app_tmul]
  change (L.obj.ihomObjEquiv (𝟙_ Y.Modules) W
      ((eqToHom (InvertibleSheaf.dual_obj L)).val.app (op W)
        (L.dual.obj.presheaf.map (infLELeft (td.X i) (tl.X j)).op d))).val.app
        (op (Over.mk (𝟙 W))) m = _
  rw [hcast]
  have hmap := SheafOfModules.ihomObjEquiv_map_app L.obj (𝟙_ Y.Modules)
    (cast (congrArg (fun M : Y.Modules => (M.val.obj (op (td.X i)) : Type _))
      (InvertibleSheaf.dual_obj L)) d)
    (infLELeft (td.X i) (tl.X j)) (𝟙 W) m
  have hid : (𝟙 W ≫ infLELeft (td.X i) (tl.X j)) =
      homOfLE (inf_le_left : W ≤ td.X i) := Subsingleton.elim _ _
  rw [hid] at hmap
  exact hmap
end HodgeAtoms
