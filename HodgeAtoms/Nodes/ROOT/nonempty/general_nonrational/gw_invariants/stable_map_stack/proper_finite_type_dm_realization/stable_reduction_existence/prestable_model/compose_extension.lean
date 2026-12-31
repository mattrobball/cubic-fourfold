module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Tower
import Mathlib.FieldTheory.SeparableDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.stabilize_from_prestable_model.chosen_place_of_dominating_dvr

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- **A prestable model over a tower of chosen places is one over a chosen place.** A marked map
over the local ring of a chosen extension `D` of the local ring of a chosen extension `E` of `R`,
whose generic restriction is the restriction of `ξ`, gives a marked extension of `ξ` over a single
chosen finite extension of `R`. -/
theorem exists_extension_of_tower {S Y : Scheme.{0}} (sY : Y ⟶ S) (n : ℕ)
    (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (sR : Spec (.of R) ⟶ S)
    (ξ : (markedMapSlicePseudofunctor sY n).obj
      (.mk (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)))))
    (E : TauCeti.FiniteDVRExtension R K)
    (D : TauCeti.FiniteDVRExtension E.localRing E.extensionField)
    (z : (markedMapSlicePseudofunctor sY n).obj
      (.mk (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap E.localRing D.localRing)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR)))))
    (hk : Spec.map (CommRingCat.ofHom (algebraMap E.extensionField D.extensionField)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR =
      Spec.map (CommRingCat.ofHom (algebraMap D.localRing D.extensionField)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap E.localRing D.localRing)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR)
    (hz : Nonempty
      (((markedMapSlicePseudofunctor sY n).map
          (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap D.localRing D.extensionField)))
            rfl : Over.mk (Spec.map (CommRingCat.ofHom
              (algebraMap D.localRing D.extensionField)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap E.localRing D.localRing)) ≫
                Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR) ⟶
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap E.localRing D.localRing)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR)).op.toLoc).toFunctor.obj
          z ≅
        ((markedMapSlicePseudofunctor sY n).map
          (Over.homMk (Spec.map (CommRingCat.ofHom
            (algebraMap E.extensionField D.extensionField))) hk :
            Over.mk (Spec.map (CommRingCat.ofHom
              (algebraMap D.localRing D.extensionField)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap E.localRing D.localRing)) ≫
                Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR) ⟶
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)).op.toLoc).toFunctor.obj
          (((markedMapSlicePseudofunctor sY n).map
            (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) rfl :
              Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
                Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶
              Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
                sR)).op.toLoc).toFunctor.obj ξ))) :
    ∃ E' : TauCeti.FiniteDVRExtension R K,
      let r := Spec.map (CommRingCat.ofHom (algebraMap R E'.localRing))
      let j' := Spec.map (CommRingCat.ofHom (algebraMap E'.localRing E'.extensionField))
      let k := Spec.map (CommRingCat.ofHom (algebraMap K E'.extensionField))
      let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
      let a : Over.mk (k ≫ j ≫ sR) ⟶ Over.mk (j ≫ sR) := Over.homMk k rfl
      let b : Over.mk (k ≫ j ≫ sR) ⟶ Over.mk (r ≫ sR) := Over.homMk j' (by
        dsimp [k, j, j', r]
        simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq])
      ∃ ζ : (markedMapSlicePseudofunctor sY n).obj (.mk (op (Over.mk (r ≫ sR)))),
        Nonempty (((markedMapSlicePseudofunctor sY n).map b.op.toLoc).toFunctor.obj ζ ≅
          ((markedMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj ξ) := by
  let : Algebra K D.extensionField :=
    ((algebraMap E.extensionField D.extensionField).comp (algebraMap K E.extensionField)).toAlgebra
  have : IsScalarTower K E.extensionField D.extensionField := .of_algebraMap_eq' rfl
  let : Algebra R D.localRing :=
    ((algebraMap E.localRing D.localRing).comp (algebraMap R E.localRing)).toAlgebra
  have : IsScalarTower R E.localRing D.localRing := .of_algebraMap_eq' rfl
  let : Algebra R D.extensionField :=
    ((algebraMap K D.extensionField).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K D.extensionField := .of_algebraMap_eq' rfl
  have : IsScalarTower R D.localRing D.extensionField := .of_algebraMap_eq fun x => by
    change algebraMap E.extensionField D.extensionField
        (algebraMap K E.extensionField (algebraMap R K x)) =
      algebraMap D.localRing D.extensionField
        (algebraMap E.localRing D.localRing (algebraMap R E.localRing x))
    rw [← IsScalarTower.algebraMap_apply R K E.extensionField,
      ← IsScalarTower.algebraMap_apply E.localRing D.localRing D.extensionField,
      IsScalarTower.algebraMap_apply E.localRing E.extensionField D.extensionField,
      ← IsScalarTower.algebraMap_apply R E.localRing E.extensionField]
  have : FiniteDimensional K D.extensionField :=
    Module.Finite.trans E.extensionField D.extensionField
  have : Algebra.IsSeparable K D.extensionField :=
    Algebra.IsSeparable.trans K E.extensionField D.extensionField
  have : IsLocalHom (algebraMap R D.localRing) :=
    RingHom.isLocalHom_comp (algebraMap E.localRing D.localRing) (algebraMap R E.localRing)
  obtain ⟨P, hP, hPR, i, hi, htR, htL⟩ :=
    chosen_place_of_dominating_dvr R K D.extensionField D.localRing
  let E' : TauCeti.FiniteDVRExtension R K :=
    { extensionField := D.extensionField
      prime := P
      prime_isMaximal := hP
      prime_liesOver := hPR
      localRing := D.localRing
      localRingClosureAlgebra := i
      localRingIsLocalization := hi
      localRingTower := htR
      fractionTower := htL }
  refine ⟨E', ?_⟩
  let r := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
  let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let r₂ := Spec.map (CommRingCat.ofHom (algebraMap E.localRing D.localRing))
  let k₂ := Spec.map (CommRingCat.ofHom (algebraMap E.extensionField D.extensionField))
  let j₂ := Spec.map (CommRingCat.ofHom (algebraMap D.localRing D.extensionField))
  let rr := Spec.map (CommRingCat.ofHom (algebraMap R D.localRing))
  let kk := Spec.map (CommRingCat.ofHom (algebraMap K D.extensionField))
  have rf : r₂ ≫ r = rr := by
    dsimp only [r₂, r, rr]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have kf : k₂ ≫ k = kk := by
    dsimp only [k₂, k, kk]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have jf : j₂ ≫ rr ≫ sR = kk ≫ j ≫ sR := by
    dsimp only [j₂, rr, kk, j]
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  let G := markedMapSlicePseudofunctor sY n
  let a₁ : Over.mk (k ≫ j ≫ sR) ⟶ Over.mk (j ≫ sR) := Over.homMk k rfl
  have transfer (tR : Spec (.of D.localRing) ⟶ S)
      (tK : Spec (.of D.extensionField) ⟶ S)
      (hb : j₂ ≫ tR = tK) (ha : k₂ ≫ (k ≫ j ≫ sR) = tK)
      (hR : rr ≫ sR = tR) (hK : kk ≫ j ≫ sR = tK)
      (x : G.obj (.mk (op (Over.mk tR))))
      (hx : Nonempty ((G.map (Over.homMk j₂ hb : Over.mk tK ⟶ Over.mk tR).op.toLoc).toFunctor.obj x ≅
        (G.map (Over.homMk k₂ ha : Over.mk tK ⟶ Over.mk (k ≫ j ≫ sR)).op.toLoc).toFunctor.obj
          ((G.map a₁.op.toLoc).toFunctor.obj ξ))) :
      ∃ y : G.obj (.mk (op (Over.mk (rr ≫ sR)))),
        Nonempty ((G.map (Over.homMk j₂ jf :
            Over.mk (kk ≫ j ≫ sR) ⟶ Over.mk (rr ≫ sR)).op.toLoc).toFunctor.obj y ≅
          (G.map (Over.homMk kk rfl :
            Over.mk (kk ≫ j ≫ sR) ⟶ Over.mk (j ≫ sR)).op.toLoc).toFunctor.obj ξ) := by
    cases hR
    cases hK
    let q : Over.mk (kk ≫ j ≫ sR) ⟶ Over.mk (k ≫ j ≫ sR) := Over.homMk k₂ ha
    let b : Over.mk (kk ≫ j ≫ sR) ⟶ Over.mk (j ≫ sR) := Over.homMk kk rfl
    have hcomp : q ≫ a₁ = b := Over.OverMorphism.ext kf
    obtain ⟨hx⟩ := hx
    exact ⟨x, ⟨hx ≪≫ (Cat.Hom.toNatIso (G.mapComp' a₁.op.toLoc q.op.toLoc b.op.toLoc
      (congrArg (fun f => f.op.toLoc) hcomp))).symm.app ξ⟩⟩
  apply transfer (r₂ ≫ r ≫ sR) (j₂ ≫ r₂ ≫ r ≫ sR) rfl hk _ _ z hz
  · rw [← rf, Category.assoc]
  · rw [← hk, ← kf, Category.assoc]

end HodgeAtoms.Stack
