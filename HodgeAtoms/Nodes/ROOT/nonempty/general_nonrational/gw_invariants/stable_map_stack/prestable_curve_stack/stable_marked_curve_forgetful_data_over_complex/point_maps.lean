module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For marked maps to the base itself (a point over `B`), a cartesian map of source curves over
the identity which carries markings to markings is the curve part of an isomorphism. -/
@[blueprint "marked_map_point_iso_of_cartesian"]
theorem markedMapPoint_exists_iso_of_isPullback {B T : Scheme.{u}} (g : T ⟶ B) (n : ℕ)
    (X Y : MarkedMapObject (𝟙 B) g n)
    (h : X.of.obj.curve.total ⟶ Y.of.obj.curve.total)
    (hh : IsPullback h X.of.obj.curve.toBase Y.of.obj.curve.toBase (𝟙 T))
    (hm : ∀ i, X.of.obj.curve.marking i ≫ h = Y.of.obj.curve.marking i) :
    ∃ e : X ≅ Y, e.hom.iso.hom.hom.curve.hom = h := by
  have : IsIso h := hh.isIso_fst_of_isIso
  let ec : X.of.obj.curve ≅ Y.of.obj.curve :=
    PointedPrestableFamily.isoMk (asIso h)
      (show h ≫ Y.of.obj.curve.toBase = X.of.obj.curve.toBase by
        rw [hh.w, Category.comp_id]) hm
  have hec : ec.hom.hom = h := PointedPrestableFamily.isoMk_hom_hom _ _ _
  have hmap : ec.hom.hom ≫ Y.of.obj.map = X.of.obj.map := by
    rw [← cancel_mono (pullback.snd (𝟙 B) g), Category.assoc, Y.of.obj.w, X.of.obj.w, hec,
      hh.w, Category.comp_id]
  refine ⟨Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk ec hmap)), ?_⟩
  change (PrestableMap.isoMk ec hmap).hom.curve.hom = h
  rw [PrestableMap.isoMk_hom_curve]
  exact hec

/-- The curve part of an isomorphism of marked maps is a cartesian map over the identity which
carries markings to markings. -/
@[blueprint "marked_map_point_cartesian_of_iso"]
theorem markedMapPoint_isPullback_of_iso {B Y T : Scheme.{u}} (sY : Y ⟶ B) (g : T ⟶ B) (n : ℕ)
    {X Z : MarkedMapObject sY g n} (e : X ≅ Z) :
    IsPullback e.hom.iso.hom.hom.curve.hom X.of.obj.curve.toBase Z.of.obj.curve.toBase (𝟙 T) ∧
      ∀ i, X.of.obj.curve.marking i ≫ e.hom.iso.hom.hom.curve.hom = Z.of.obj.curve.marking i := by
  have : IsIso e.hom.iso.hom.hom.curve.hom :=
    ((Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙ PrestableMap.toCurve ⋙
      PointedPrestableFamily.toOver ⋙ Over.forget T).mapIso e).isIso_hom
  refine ⟨IsPullback.of_horiz_isIso ⟨?_⟩, e.hom.iso.hom.hom.curve.marking_comp_hom⟩
  rw [Category.comp_id]
  exact e.hom.iso.hom.hom.curve.hom_comp_toBase

/-- The first projection from the curve of a pulled-back marked map is a cartesian map which
carries markings to markings. -/
@[blueprint "marked_map_pull_fst_cartesian"]
theorem markedMapPull_isPullback_fst {B Y : Scheme.{u}} (sY : Y ⟶ B) (n : ℕ) {A A' : Over B}
    (a : A' ⟶ A) (X : MarkedMapObject sY A.hom n) (Z : MarkedMapObject sY A'.hom n)
    (hZ : Z = (markedMapPull sY n a).obj X) :
    IsPullback (eqToHom (congrArg
          (fun W : MarkedMapObject sY A'.hom n => W.of.obj.curve.total) hZ) ≫
        pullback.fst X.of.obj.curve.toBase a.left)
      Z.of.obj.curve.toBase X.of.obj.curve.toBase a.left ∧
      ∀ i, Z.of.obj.curve.marking i ≫ eqToHom (congrArg
          (fun W : MarkedMapObject sY A'.hom n => W.of.obj.curve.total) hZ) ≫
        pullback.fst X.of.obj.curve.toBase a.left = a.left ≫ X.of.obj.curve.marking i := by
  subst hZ
  refine ⟨?_, fun i => ?_⟩
  · have h : IsPullback (C := Scheme.{u}) (P := ((markedMapPull sY n a).obj X).of.obj.curve.total)
        (pullback.fst X.of.obj.curve.toBase a.left)
        ((markedMapPull sY n a).obj X).of.obj.curve.toBase X.of.obj.curve.toBase a.left :=
      IsPullback.of_hasPullback X.of.obj.curve.toBase a.left
    exact cast (congrArg (fun φ : ((markedMapPull sY n a).obj X).of.obj.curve.total ⟶
        X.of.obj.curve.total =>
      IsPullback φ ((markedMapPull sY n a).obj X).of.obj.curve.toBase X.of.obj.curve.toBase a.left)
      (Category.id_comp _).symm) h
  · exact (congrArg (fun φ => ((markedMapPull sY n a).obj X).of.obj.curve.marking i ≫ φ)
      (Category.id_comp _)).trans (X.of.obj.curve.pullback_marking_fst a.left i)

end HodgeAtoms.Stack
