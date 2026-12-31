module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.stable_slice
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex_curve.api
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex_curve.api
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.lift_restriction
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.stable_naturality.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.forgetful.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.forgetful_comparison

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false

/-- The comparison of stable maps commutes with both forgetful maps,
with the same component as the comparison of curves. -/
theorem stableMapSliceBaseChange_forgetful {S B Y Z₀ : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (q : Z₀ ⟶ S) (u : Y ⟶ Z₀)
    (sq : IsPullback u p q b) (n : ℕ) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty q n
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∃ α : A ⟶ (Over.map b).op.toPseudofunctor.comp D,
      let Z := CoGrothendieck.map α ⋙ coGrothendieckPrecomp (Over.map b) D
      ∃ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P f) ∧
      (∀ x, (e x).hom ≫ x.fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          x.fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (Z.obj x).base.hom =
          (e x).hom ≫ x.fiber.obj.of.obj.map ≫ pullback.fst p x.base.hom ≫ u) ∧
      ∀ (p₀ : A ⟶ prestableCurveStack n B) (q₀ : D ⟶ prestableCurveStack n S)
        (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism p n)
        (mq : liftStrongTrans.{1} q₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphism q n),
        ∃ γ : α ≫ reindexSliceToRestriction b q₀ ≅ p₀,
          ∀ (T : Over B) (x : A.obj ⟨op T⟩),
          let y := (α.app ⟨op T⟩).toFunctor.obj x
          HEq ((MarkedCurveSections.familyHom ((γ.hom.as.app ⟨op T⟩).toNatTrans.app x)).left.hom ≫
            ((mp.hom.as.app ⟨op T⟩).toNatTrans.app x).hom.iso.hom.1.left.hom)
            (((mq.hom.as.app ⟨op ((Over.map b).obj T)⟩).toNatTrans.app y).hom.iso.hom.1.left.hom ≫
              yoneda.map (e ⟨T,x⟩).hom) := by
  intro P Q A D
  obtain ⟨α, e, he, hk⟩ := stableMapSliceBaseChange p b q u sq n
  refine ⟨α, e, he, hk, ?_⟩
  intro p₀ q₀ mp mq
  let E (T : Over B) (x : A.obj ⟨op T⟩) :
      ((α.app ⟨op T⟩).toFunctor.obj x).obj.of.obj.curve ≅ x.obj.of.obj.curve :=
    PointedPrestableFamily.isoMk (e ⟨T,x⟩) (hk ⟨T,x⟩).1 (hk ⟨T,x⟩).2.1
  obtain ⟨hv, hc⟩ := stableMapSliceCurve_naturality b P Q α e he
  obtain ⟨i, hi⟩ := stableMapSliceForgetfulIso b P Q α E
    (by simp only [E, PointedPrestableFamily.isoMk_hom_hom]; exact hv)
    (by simp only [E, PointedPrestableFamily.isoMk_hom_hom]; exact @hc)
  obtain ⟨r, hr⟩ := reindexSliceToRestriction_iso b n q₀ (forgetfulMorphism q n) mq
  obtain ⟨γ, hγ⟩ := sliceForgetfulComparison n α p₀ (reindexSliceToRestriction b q₀)
    (forgetfulMorphism p n) (reindexLiftedRestriction b (forgetfulMorphism q n)) mp r i
  refine ⟨γ, ?_⟩
  intro T x y
  have hh := hγ ⟨op T⟩ x
  have h := congrArg (fun f => f.hom.iso.hom.1.left.hom) hh
  have hr' := eq_of_heq (hr T y)
  have hi' := eq_of_heq (hi T x)
  rw [hr'] at h
  simp only [E, PointedPrestableFamily.isoMk_hom_hom] at hi'
  apply heq_of_eq
  erw [← hi']
  exact h

end HodgeAtoms.Stack
