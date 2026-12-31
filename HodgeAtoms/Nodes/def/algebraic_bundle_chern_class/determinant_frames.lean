module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.line_first_chern_of_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible.frame_trivialization

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- Frames of a sheaf of modules on an open cover give rank-one frames of its sheafified top
exterior power, and the change of frame between two of them is the determinant of the matrix that
expresses the first frame in the second. -/
@[blueprint "algebraic_bundle_chern_class.determinant_frames"]
theorem exists_determinant_frames (Y : Scheme.{0}) (r : ℕ)
    (E : Y.Modules) (ι : Type) (U : ι → Y.Opens)
    (e : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i))
      (ULift.{0} (Fin r)) ≅ E.over (U i)) :
    let P := (Scheme.Modules.toPresheafOfModules Y ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E
    let D : Y.Modules := (PresheafOfModules.sheafification (R := Y.ringCatSheaf)
      (𝟙 Y.ringCatSheaf.obj)).obj P
    let E' : PresheafOfModulesOfCommRing.{0} Y.presheaf :=
      (Scheme.Modules.toPresheafOfModules Y).obj E
    let frameVector (i : ι) (V : Y.Opens) (f : V ⟶ U i) (k : Fin r) :
        E'.obj (.op V) :=
      (e i).hom.val.app (.op (Over.mk f))
        ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k)).val.app
          (.op (Over.mk f))
          (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op (Over.mk f))))
    ∃ θ : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i)) PUnit ≅ D.over (U i),
      ∀ i j (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op (U i ⊓ U j)))),
        (∀ k, frameVector i (U i ⊓ U j) (infLELeft (U i) (U j)) k =
          ∑ l, G l k • frameVector j (U i ⊓ U j) (infLERight (U i) (U j)) l) →
        D.presheaf.map (infLELeft (U i) (U j)).op
            (Scheme.Modules.trivializationGenerator D (θ i)) =
          (show Γ(Y, U i ⊓ U j) from G.det) • D.presheaf.map (infLERight (U i) (U j)).op
            (Scheme.Modules.trivializationGenerator D (θ j)) := by
  intro P D E' frameVector
  choose θ0 hθ0 using fun i => determinant_frame_trivialization Y r E (U i) (e i)
  refine ⟨fun i => TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ θ0 i, fun i j G hG => ?_⟩
  have h1 := map_trivializationGenerator_of_unit Y D (θ0 i) (infLELeft (U i) (U j))
  have h2 := map_trivializationGenerator_of_unit Y D (θ0 j) (infLERight (U i) (U j))
  have h3 := determinantLineBundleFrameWedgeTransition Y r E ι U e i j (U i ⊓ U j)
    (infLELeft (U i) (U j)) (infLERight (U i) (U j)) G hG
  refine (h1.trans (hθ0 i (Over.mk (infLELeft (U i) (U j))))).trans (h3.trans ?_)
  exact congrArg (fun s : Γ(D, U i ⊓ U j) => (show Γ(Y, U i ⊓ U j) from G.det) • s)
    (h2.trans (hθ0 j (Over.mk (infLERight (U i) (U j))))).symm

end HodgeAtoms
