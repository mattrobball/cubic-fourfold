module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Tower

import Mathlib.FieldTheory.SeparableDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.stabilize_from_prestable_model.chosen_place_of_dominating_dvr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- **Stabilizing a prestable extension after a finite refinement.** If a generic stable map to a
smooth connected projective complex variety already has a genus-zero prestable model over a chosen
finite DVR extension, then after a finite refinement of that extension it has a stable model with
the same generic map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.stabilize_from_prestable_model"]
theorem stableMap_stabilize_from_prestable_model (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℂ R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] :
    let sR := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let sK := j ≫ sR
    let G := markedMapSlicePseudofunctor Y.structureMap n
    let F := stableMapSlicePseudofunctor Y.structureMap n
    ∀ ξ : F.obj (.mk (op (Over.mk sK))),
      ∀ (E : TauCeti.FiniteDVRExtension R K),
        let r := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
        let j' := Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
        let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
        let sR' := r ≫ sR
        let sK' := k ≫ sK
        let a : Over.mk sK' ⟶ Over.mk sK := Over.homMk k rfl
        let b : Over.mk sK' ⟶ Over.mk sR' := Over.homMk j' (by
          dsimp [sK', sK, sR', k, j, j', r]
          simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq])
        ∀ ζ : G.obj (.mk (op (Over.mk sR'))),
          Nonempty ((G.map b.op.toLoc).toFunctor.obj ζ ≅
            (G.map a.op.toLoc).toFunctor.obj ξ.obj) →
          ∃ (E' : TauCeti.FiniteDVRExtension R K)
            (_ : TauCeti.FiniteDVRExtension.Hom E E'),
            let r' := Spec.map (CommRingCat.ofHom (algebraMap R E'.localRing))
            let j'' := Spec.map (CommRingCat.ofHom (algebraMap E'.localRing E'.extensionField))
            let k' := Spec.map (CommRingCat.ofHom (algebraMap K E'.extensionField))
            let sR'' := r' ≫ sR
            let sK'' := k' ≫ sK
            let a' : Over.mk sK'' ⟶ Over.mk sK := Over.homMk k' rfl
            let b' : Over.mk sK'' ⟶ Over.mk sR'' := Over.homMk j'' (by
              dsimp [sK'', sK, sR'', k', j, j'', r']
              simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq])
            ∃ ξ' : F.obj (.mk (op (Over.mk sR''))),
              Nonempty ((F.map b'.op.toLoc).toFunctor.obj ξ' ≅
                (F.map a'.op.toLoc).toFunctor.obj ξ) := by
  dsimp only
  intro ξ E ζ hζ
  let sR := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let sK := j ≫ sR
  let r := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
  let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
  let j₁ := Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
  let sR₁ := r ≫ sR
  let F := stableMapSlicePseudofunctor Y.structureMap n
  let G := markedMapSlicePseudofunctor Y.structureMap n
  have square : j₁ ≫ sR₁ = k ≫ sK := by
    dsimp only [sR₁, sK, j₁, k, r, j]
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  let a₁ : Over.mk (j₁ ≫ sR₁) ⟶ Over.mk sK := Over.homMk k square.symm
  have generic (t : Spec (.of E.extensionField) ⟶ Spec (.of ℂ))
      (hj : j₁ ≫ sR₁ = t) (hk : k ≫ sK = t) :
      Nonempty ((G.map (Over.homMk j₁ hj : Over.mk t ⟶ Over.mk sR₁).op.toLoc).toFunctor.obj ζ ≅
        (G.map (Over.homMk k hk : Over.mk t ⟶ Over.mk sK).op.toLoc).toFunctor.obj ξ.obj) := by
    cases hk
    exact hζ
  let := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨D, ξD, hD⟩ := auxiliaryMarks_stabilize Y.structureMap n E.localRing E.extensionField sR₁
    ζ ((F.map a₁.op.toLoc).toFunctor.obj ξ) (generic _ rfl square.symm)
  -- Compose the two field and local-ring maps through the prescribed first place.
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
      algebraMap D.localRing D.extensionField (algebraMap E.localRing D.localRing (algebraMap R E.localRing x))
    rw [← IsScalarTower.algebraMap_apply R K E.extensionField,
      ← IsScalarTower.algebraMap_apply E.localRing D.localRing D.extensionField,
      IsScalarTower.algebraMap_apply E.localRing E.extensionField D.extensionField,
      ← IsScalarTower.algebraMap_apply R E.localRing E.extensionField]
  have : FiniteDimensional K D.extensionField := Module.Finite.trans E.extensionField D.extensionField
  have : Algebra.IsSeparable K D.extensionField := Algebra.IsSeparable.trans K E.extensionField D.extensionField
  have : IsLocalHom (algebraMap R D.localRing) :=
    RingHom.isLocalHom_comp (algebraMap E.localRing D.localRing) (algebraMap R E.localRing)
  obtain ⟨P, hP, hPR, i, hi, htR, htL⟩ :=
    chosen_place_of_dominating_dvr R K D.extensionField D.localRing
  -- The center on the normalization exhibits the final local ring itself as a place over R.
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
  let m : TauCeti.FiniteDVRExtension.Hom E E' :=
    { field := IsScalarTower.toAlgHom K E.extensionField D.extensionField
      localMap := IsScalarTower.toAlgHom R E.localRing D.localRing
      field_local := fun x => by
        change algebraMap E.extensionField D.extensionField (algebraMap E.localRing E.extensionField x) =
          algebraMap D.localRing D.extensionField (algebraMap E.localRing D.localRing x)
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      isLocalHom_localMap := D.isLocalHom_algebraMap }
  refine ⟨E', m, ?_⟩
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
  have jf : j₂ ≫ rr ≫ sR = kk ≫ sK := by
    dsimp only [j₂, rr, kk, sK, j]
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  -- The compositor identifies the two-step generic restriction with restriction from the original field.
  have transfer (tR : Spec (.of D.localRing) ⟶ Spec (.of ℂ))
      (tK : Spec (.of D.extensionField) ⟶ Spec (.of ℂ))
      (hb : j₂ ≫ tR = tK) (ha : k₂ ≫ (j₁ ≫ sR₁) = tK)
      (hR : rr ≫ sR = tR) (hK : kk ≫ sK = tK)
      (x : F.obj (.mk (op (Over.mk tR))))
      (hx : Nonempty ((F.map (Over.homMk j₂ hb : Over.mk tK ⟶ Over.mk tR).op.toLoc).toFunctor.obj x ≅
        (F.map (Over.homMk k₂ ha : Over.mk tK ⟶ Over.mk (j₁ ≫ sR₁)).op.toLoc).toFunctor.obj
          ((F.map a₁.op.toLoc).toFunctor.obj ξ))) :
      ∃ y : F.obj (.mk (op (Over.mk (rr ≫ sR)))),
        Nonempty ((F.map (Over.homMk j₂ jf : Over.mk (kk ≫ sK) ⟶ Over.mk (rr ≫ sR)).op.toLoc).toFunctor.obj y ≅
          (F.map (Over.homMk kk rfl : Over.mk (kk ≫ sK) ⟶ Over.mk sK).op.toLoc).toFunctor.obj ξ) := by
    cases hR
    cases hK
    let q : Over.mk (kk ≫ sK) ⟶ Over.mk (j₁ ≫ sR₁) := Over.homMk k₂ ha
    let b : Over.mk (kk ≫ sK) ⟶ Over.mk sK := Over.homMk kk rfl
    have hcomp : q ≫ a₁ = b := Over.OverMorphism.ext kf
    obtain ⟨hx⟩ := hx
    exact ⟨x, ⟨hx ≪≫ (Cat.Hom.toNatIso (F.mapComp' a₁.op.toLoc q.op.toLoc b.op.toLoc
      (congrArg (fun f => f.op.toLoc) hcomp))).symm.app ξ⟩⟩
  apply transfer (r₂ ≫ sR₁) (k₂ ≫ (j₁ ≫ sR₁)) _ rfl _ _ ξD hD
  · rw [← rf, Category.assoc]
  · rw [square, ← kf, Category.assoc]

end HodgeAtoms.Stack
