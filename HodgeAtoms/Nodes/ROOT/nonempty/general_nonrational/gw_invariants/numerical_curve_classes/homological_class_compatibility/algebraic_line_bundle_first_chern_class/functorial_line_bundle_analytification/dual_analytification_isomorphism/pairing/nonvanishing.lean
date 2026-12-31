module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.pairing

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TauCeti.SheafOfModules TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The duality pairing of the chosen dual generator and the chosen generator is a unit at every
complex point lying in both charts: its value there is nonzero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.dual_analytification_isomorphism.pairing.nonvanishing"]
theorem dualAnalytificationPairing_nonvanishing (Y : Over (Spec ↧ℂ))
    (L : InvertibleSheaf Y.left)
    (i : (LocalTrivializations.ofIsInvertible (InvertibleSheaf.dual L).obj).I)
    (j : (LocalTrivializations.ofIsInvertible L.obj).I) (z : ComplexPoint Y)
    (hz : z ∈ (generalAnalyticLineBundle Y (InvertibleSheaf.dual L)).baseSet i ∩
      (generalAnalyticLineBundle Y L).baseSet j) :
    Point.evaluate _ (dualAnalytificationPairing Y L i j) z ≠ 0 := by
  let tD := LocalTrivializations.ofIsInvertible (InvertibleSheaf.dual L).obj
  let tL := LocalTrivializations.ofIsInvertible L.obj
  let U : Y.left.Opens := tD.X i
  let V : Y.left.Opens := tL.X j
  let W : Y.left.Opens := U ⊓ V
  let eL := tL.iso j
  let eV : Γ(L.obj, V) := Scheme.Modules.trivializationGenerator L.obj eL
  have hunit_general :
      ∀ (D : Y.left.Modules) (hD : D = L.obj.dual)
        (U' : Y.left.Opens)
        (eD : SheafOfModules.free (R := Y.left.ringCatSheaf.over U') PUnit ≅ D.over U'),
      let p : Γ(Y.left, U' ⊓ V) :=
        ((L.obj.ihomObjEquiv (SheafOfModules.unit Y.left.ringCatSheaf) U'
          (cast (congrArg (fun M : SheafOfModules Y.left.ringCatSheaf => (M.val.obj (op U') : Type _)) hD)
            (Scheme.Modules.trivializationGenerator D eD))).val.app
          (op (Over.mk (homOfLE (inf_le_left : U' ⊓ V ≤ U')))))
          (L.obj.presheaf.map (homOfLE (inf_le_right : U' ⊓ V ≤ V)).op eV)
      IsUnit p := by
    intro D hD U' eD
    subst hD
    let D₀ : Y.left.Modules := L.obj.dual
    let W' : Y.left.Opens := U' ⊓ V
    let hU' : W' ⟶ U' := homOfLE inf_le_left
    let hV' : W' ⟶ V := homOfLE inf_le_right
    let αU : Γ(D₀, U') := Scheme.Modules.trivializationGenerator D₀ eD
    let eW' : Γ(L.obj, W') := L.obj.presheaf.map hV'.op eV
    let p : Γ(Y.left, W') :=
      ((L.obj.ihomObjEquiv (SheafOfModules.unit Y.left.ringCatSheaf) U' αU).val.app
        (op (Over.mk hU'))) eW'
    let β_mor : L.obj.over V ⟶ (SheafOfModules.unit Y.left.ringCatSheaf).over V :=
      (Scheme.Modules.trivializationCoordinateIso L.obj eL).hom
    let βV : Γ(D₀, V) :=
      (L.obj.ihomObjEquiv (SheafOfModules.unit Y.left.ringCatSheaf) V).symm β_mor
    let βW : Γ(D₀, W') := D₀.presheaf.map hV'.op βV
    let f : Γ(Y.left, W') := Scheme.Modules.trivializationCoordinate D₀ eD hU' βW
    have hβ : βW = f • D₀.presheaf.map hU'.op αU :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        D₀ eD hU' βW
    let evW : Γ(D₀, W') → Γ(Y.left, W') := fun s =>
      (L.obj.ihomObjEquiv (SheafOfModules.unit Y.left.ringCatSheaf) W' s).val.app
        (op (Over.mk (𝟙 W'))) eW'
    have heval : evW βW = evW (f • D₀.presheaf.map hU'.op αU) := congrArg evW hβ
    have hlhs : evW βW = 1 := by
      have h1 := SheafOfModules.ihomObjEquiv_map_app L.obj (SheafOfModules.unit Y.left.ringCatSheaf)
        βV hV' (𝟙 W') eW'
      have h2 : L.obj.ihomObjEquiv (SheafOfModules.unit Y.left.ringCatSheaf) V βV = β_mor :=
        Equiv.apply_symm_apply _ _
      change (L.obj.ihomObjEquiv (SheafOfModules.unit Y.left.ringCatSheaf) W'
        (L.obj.dual.val.map hV'.op βV)).val.app (op (Over.mk (𝟙 W'))) eW' = (1 : Γ(Y.left, W'))
      rw [h1, h2, Category.id_comp]
      exact (Scheme.Modules.trivializationCoordinate_apply L.obj eL hV' eW').symm.trans
        (Scheme.Modules.trivializationCoordinate_map_trivializationGenerator L.obj eL hV')
    have hrhs : evW (f • D₀.presheaf.map hU'.op αU) = f * p := by
      have hsm := SheafOfModules.ihomObjEquiv_smul_app L.obj
        (SheafOfModules.unit Y.left.ringCatSheaf) W' f
        (D₀.presheaf.map hU'.op αU) (𝟙 W') eW'
      have hmap := SheafOfModules.ihomObjEquiv_map_app L.obj
        (SheafOfModules.unit Y.left.ringCatSheaf) αU hU' (𝟙 W') eW'
      refine hsm.trans ?_
      have hmap' :
          (L.obj.ihomObjEquiv (SheafOfModules.unit Y.left.ringCatSheaf) W'
            (D₀.presheaf.map hU'.op αU)).val.app (op (Over.mk (𝟙 W'))) eW' = p := by
        refine hmap.trans ?_
        rw [Category.id_comp]
      rw [hmap', op_id, CategoryTheory.Functor.map_id]
      rfl
    have hmul : p * f = 1 := by
      rw [mul_comm]
      exact hrhs.symm.trans (heval.symm.trans hlhs)
    exact isUnit_iff_exists_inv.mpr ⟨f, hmul⟩
  have hunit : IsUnit (dualAnalytificationPairing Y L i j) :=
    hunit_general (InvertibleSheaf.dual L).obj (InvertibleSheaf.dual_obj L) U (tD.iso i)
  have hzW : z ∈ Point.overOpen W := by
    simp only [generalAnalyticLineBundle_eq] at hz
    exact ⟨hz.1, hz.2⟩
  rw [← Point.evaluationHom_apply W ⟨z, hzW⟩]
  exact (hunit.map (Point.evaluationHom W ⟨z, hzW⟩).hom).ne_zero

end HodgeAtoms
