module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible.frame_trivialization

/-!
# Local frames trivialize the sheafified top exterior power

Restriction uses Mathlib’s `SheafOfModules.over`: its site `Over U` consists
of the opens of `Y` contained in `U`. The structure ring is `Y.ringCatSheaf.over U`.
`ULift (Fin r)` is the canonical universe lift of the indexing set `Fin r`.
Thus the frames below are isomorphisms of sheaves on the whole open, rather
than isomorphisms between modules of sections. The unresolved local
sheafification argument is isolated in a separately tagged lemma.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms


/-- Every local frame trivializes the determinant sheaf compatibly with
restriction. A cover by frames of the fixed length gives an invertible sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible"]
theorem determinant_line_bundle_invertible (Y : Scheme.{u}) (r : ℕ) (E : Y.Modules) :
    let P := (Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E
    let D : Y.Modules := (PresheafOfModules.sheafification (R := Y.ringCatSheaf)
      (𝟙 Y.ringCatSheaf.obj)).obj P
    let η := (PresheafOfModules.sheafificationAdjunction
      (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)).unit.app P
    (∀ (U : Y.Opens)
      (e : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ E.over U),
      ∃ θ : SheafOfModules.unit (Y.ringCatSheaf.over U) ≅ D.over U,
        (∀ W : Over U,
          θ.hom.val.app (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)) = η.app (.op W.left)
            (exteriorPower.ιMulti (Y.presheaf.obj (.op W.left)) r
              (fun i => e.hom.val.app (.op W)
                ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up i)).val.app (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)))))) ∧
        (∀ (W V : Over U) (f : V ⟶ W)
          (s : (SheafOfModules.unit (Y.ringCatSheaf.over U)).val.obj (.op W)),
          (D.over U).val.map f.op (θ.hom.val.app (.op W) s) =
            θ.hom.val.app (.op V)
              ((SheafOfModules.unit (Y.ringCatSheaf.over U)).val.map f.op s))) ∧
    ((∃ (I : Type u) (U : I → Y.Opens),
      (Opens.grothendieckTopology Y).CoversTop U ∧
        ∀ i, Nonempty (SheafOfModules.free (R := Y.ringCatSheaf.over (U i)) (ULift.{u} (Fin r)) ≅
          E.over (U i))) →
      TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) D ∧ SheafOfModules.IsLocallyFree (R := Y.ringCatSheaf) D) := by
  dsimp only
  constructor
  · intro U e
    obtain ⟨θ, hθ⟩ := determinant_frame_trivialization Y r E U e
    refine ⟨θ, hθ, ?_⟩
    intro W V f s
    exact (PresheafOfModules.naturality_apply θ.hom.val f.op s).symm
  · rintro ⟨I, U, hcover, hframe⟩
    classical
    let D : Y.Modules := (PresheafOfModules.sheafification (R := Y.ringCatSheaf)
      (𝟙 Y.ringCatSheaf.obj)).obj ((Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E)
    let t : TauCeti.SheafOfModules.LocalTrivializations.{u, u, u} (R := Y.ringCatSheaf) D :=
      { I := I
        X := U
        coversTop := hcover
        iso := fun i =>
          TauCeti.SheafOfModules.freePUnitIsoUnit (Y.ringCatSheaf.over (U i)) ≪≫
            (determinant_frame_trivialization Y r E (U i) (hframe i).some).choose }
    have hD : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf) D := t.isInvertible
    let := hD
    exact ⟨hD, inferInstance⟩

end HodgeAtoms
