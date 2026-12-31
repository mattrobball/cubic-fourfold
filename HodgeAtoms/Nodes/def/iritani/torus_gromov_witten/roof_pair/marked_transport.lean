module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed

set_option backward.isDefEq.respectTransparency false

/-- The marked value on the slice extension is natural on test schemes. -/
theorem mixedFamilyMarkedTransport {B Y : Scheme.{0}} (p : Y ⟶ B) (n : ℕ) (i : Fin n) :
    let F := sliceExtension (stableMapSlicePseudofunctor p n)
    let value := fun x : F.CoGrothendieck =>
      let l := x.fiber
      let ζ := l.val.fiber.obj.of.obj
      eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫ pullback.fst p l.val.base.hom
    ∀ {x y : F.CoGrothendieck} (m : x ⟶ y), value x = m.base ≫ value y := by
  intro F value x y m
  have h1 := markedMapMark_eq_of_hom n i
    ((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).map m).fiber.hom
  have h2 := markedMapMark_pull n i
    ((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).map m).base
    (((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).obj y).fiber.obj)
  have hleft : (markedMapMark n i
        (((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).obj x).fiber.obj)).left
      = ((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).map m).base.left
        ≫ (markedMapMark n i
          (((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).obj y).fiber.obj)).left := by
    have h := congrArg Over.Hom.left (h1.trans h2)
    simpa only [Over.comp_left] using h
  have hbase := sliceExtensionTotalComparison_map_base_left
    (stableMapSlicePseudofunctor p n) m
  have hvx : value x
      = eqToHom x.fiber.2.symm ≫ (markedMapMark n i
          (((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).obj x).fiber.obj)).left :=
    congrArg (eqToHom x.fiber.2.symm ≫ ·) (markedMapMark_left n i
      (((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).obj x).fiber.obj)).symm
  have hvy : value y
      = eqToHom y.fiber.2.symm ≫ (markedMapMark n i
          (((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).obj y).fiber.obj)).left :=
    congrArg (eqToHom y.fiber.2.symm ≫ ·) (markedMapMark_left n i
      (((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).obj y).fiber.obj)).symm
  have hcancel : eqToHom y.fiber.2 ≫ value y
      = (markedMapMark n i
          (((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).obj y).fiber.obj)).left := by
    rw [hvy, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  calc value x
      = eqToHom x.fiber.2.symm
          ≫ ((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).map m).base.left
          ≫ (markedMapMark n i
            (((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).obj y).fiber.obj)).left :=
        hvx.trans (congrArg (eqToHom x.fiber.2.symm ≫ ·) hleft)
    _ = (eqToHom x.fiber.2.symm
          ≫ ((sliceExtensionTotalComparison (stableMapSlicePseudofunctor p n)).map m).base.left
          ≫ eqToHom y.fiber.2) ≫ value y := by
        simp only [Category.assoc, hcancel]
    _ = m.base ≫ value y := congrArg (· ≫ value y) hbase

end HodgeAtoms.Stack
