module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "marked_map_fibre_degree_source_curve_iso"]
theorem markedMapFibreDegree_source_curve_iso
    (S Y : Scheme.{u}) (sY : Y ⟶ S) (n : ℕ)
    {η η' : Stack.MarkedMapObject sY (𝟙 S) n}
    (e : η ≅ η') :
    let C : Over S := TauCeti.AlgebraicGeometry.PointedPrestableFamily.toOver.obj η.of.obj.curve
    let C' : Over S := TauCeti.AlgebraicGeometry.PointedPrestableFamily.toOver.obj η'.of.obj.curve
    let ηY := η.of.obj.postcomp (Limits.pullback.fst sY (𝟙 S)) (by
      change Limits.pullback.fst sY (𝟙 S) ≫ sY = Limits.pullback.snd sY (𝟙 S)
      rw [Limits.pullback.condition, Category.comp_id])
    let η'Y := η'.of.obj.postcomp (Limits.pullback.fst sY (𝟙 S)) (by
      change Limits.pullback.fst sY (𝟙 S) ≫ sY = Limits.pullback.snd sY (𝟙 S)
      rw [Limits.pullback.condition, Category.comp_id])
    let f : C ⟶ Over.mk sY := Over.homMk ηY.map ηY.w
    let f' : C' ⟶ Over.mk sY := Over.homMk η'Y.map η'Y.w
    ∃ eC : C ≅ C',
      eC.hom ≫ f' = f ∧ eC.hom.left = e.hom.iso.hom.hom.curve.hom := by
  intro C C' ηY η'Y f f'
  let ePM : η.of.obj ≅ η'.of.obj := (ObjectProperty.ι _).mapIso e.hom.iso
  let eCurve : η.of.obj.curve ≅ η'.of.obj.curve := asIso ePM.hom.curve
  let eC : C ≅ C' := (PointedPrestableFamily.toOver.mapIso eCurve)
  refine ⟨eC, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left]
    have hcomp : eCurve.hom.hom ≫ η'Y.map = ηY.map := by
      show ePM.hom.curve.hom ≫ (η'.of.obj.map ≫ Limits.pullback.fst sY (𝟙 S)) = 
           (η.of.obj.map ≫ Limits.pullback.fst sY (𝟙 S))
      rw [← Category.assoc]
      exact congrArg (· ≫ Limits.pullback.fst sY (𝟙 S)) ePM.hom.hom_comp_map
    exact hcomp
  · rfl

end HodgeAtoms
