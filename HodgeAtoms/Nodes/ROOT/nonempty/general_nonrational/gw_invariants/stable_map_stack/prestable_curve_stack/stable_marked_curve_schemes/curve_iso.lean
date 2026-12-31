module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The isomorphism of source curves underlying an isomorphism of prestable maps. -/
def prestableCurveIsoOfIso {S V : Scheme.{u}} {q : V ⟶ S} {r : ℕ}
    {F G : PrestableMap q r} (e : F ≅ G) : F.curve ≅ G.curve :=
  PointedPrestableFamily.isoMk ⟨e.hom.curve.hom, e.inv.curve.hom, by
    have h := congrArg (fun φ : F ⟶ F => φ.curve.hom) e.hom_inv_id
    simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom, PrestableMap.id_curve,
      PointedPrestableFamily.id_hom] at h
    exact h, by
    have h := congrArg (fun φ : G ⟶ G => φ.curve.hom) e.inv_hom_id
    simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom, PrestableMap.id_curve,
      PointedPrestableFamily.id_hom] at h
    exact h⟩
    e.hom.curve.hom_comp_toBase (fun i => e.hom.curve.marking_comp_hom i)

/-- The underlying curve morphism of the curve isomorphism of a prestable-map isomorphism is
the curve morphism of the original isomorphism. -/
theorem prestableCurveIsoOfIso_hom_hom {S V : Scheme.{u}} {q : V ⟶ S} {r : ℕ}
    {F G : PrestableMap q r} (e : F ≅ G) :
    (prestableCurveIsoOfIso e).hom.hom = e.hom.curve.hom :=
  PointedPrestableFamily.isoMk_hom_hom _ _ _

/-- When the target morphism is a monomorphism, a prestable map is determined by its source
curve: an isomorphism of source curves lifts to an isomorphism of prestable maps, since both
maps to the target are forced by the commutative square over the target morphism. -/
def prestableMap_isoMk_of_mono {S V : Scheme.{u}} {q : V ⟶ S} [Mono q] {r : ℕ}
    {F G : PrestableMap q r} (e : F.curve ≅ G.curve) : F ≅ G :=
  PrestableMap.isoMk e (by
    rw [← cancel_mono q, Category.assoc, G.w, F.w]
    exact e.hom.hom_comp_toBase)

/-- The underlying curve morphism of the isomorphism of prestable maps lifted from a curve
isomorphism along a monomorphism is the original curve morphism. -/
theorem prestableMap_isoMk_of_mono_hom_curve {S V : Scheme.{u}} {q : V ⟶ S} [Mono q]
    {r : ℕ} {F G : PrestableMap q r} (e : F.curve ≅ G.curve) :
    (prestableMap_isoMk_of_mono e).hom.curve = e.hom :=
  PrestableMap.isoMk_hom_curve e _

/-- When the target morphism is a monomorphism, two isomorphisms of prestable maps with the
same underlying curve morphism are equal. -/
theorem prestableMap_iso_eq_of_curve_hom_eq {S V : Scheme.{u}} {q : V ⟶ S} {r : ℕ}
    {F G : PrestableMap q r} (a b : F ≅ G)
    (h : a.hom.curve.hom = b.hom.curve.hom) : a = b :=
  Iso.ext (PrestableMap.hom_ext (PointedPrestableFamily.hom_ext h))

/-- The curve of a stable marked map restricted along a morphism is the pullback of its
curve along the underlying morphism of test schemes. -/
theorem stableMapSlice_map_obj_curve {B : Scheme.{u}} {r : ℕ} {M T : Over B} (a : T ⟶ M)
    (x : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op M⟩) :
    (((stableMapSlicePseudofunctor (𝟙 B) r).map a.op.toLoc).toFunctor.obj x).obj.of.obj.curve =
      x.obj.of.obj.curve.pullback a.left := by
  haveI := stableMapObjectProperty_isClosed (𝟙 B) r
  have e1 := congrArg (fun Y : MarkedMapObject (𝟙 B) T.hom r => Y.of.obj)
    (Pseudofunctor.ObjectProperty.map_obj_obj (stableMapObjectProperty (𝟙 B) r)
      a.op.toLoc x)
  rw [markedMapSlicePseudofunctor_map_obj] at e1
  exact congrArg PrestableMap.curve e1

/-- Over a base `B`, isomorphisms between stable marked maps to `B` itself over a fixed test
scheme correspond to isomorphisms of their source curves: the target morphism
`pullback.snd (𝟙 B) T.hom` is an isomorphism, hence a monomorphism, so the map to the target
carries no extra data. -/
theorem nonempty_iso_stableMapSlice_iff {B : Scheme.{u}} {r : ℕ} {T : Over B}
    (x y : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op T⟩) :
    Nonempty (x ≅ y) ↔ Nonempty (x.obj.of.obj.curve ≅ y.obj.of.obj.curve) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨prestableCurveIsoOfIso ((ObjectProperty.ι _).mapIso e.hom.hom.iso)⟩
  · rintro ⟨e⟩
    exact ⟨ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _
      (prestableMap_isoMk_of_mono e)))⟩

/-- Two isomorphisms between stable marked maps to `B` itself over a fixed test scheme with
the same underlying curve morphism are equal. -/
theorem stableMapSlice_iso_eq_of_curve_hom_eq {B : Scheme.{u}} {r : ℕ} {T : Over B}
    {x y : (stableMapSlicePseudofunctor (𝟙 B) r).obj ⟨op T⟩} (a b : x ≅ y)
    (h : a.hom.hom.iso.hom.hom.curve.hom = b.hom.hom.iso.hom.hom.curve.hom) : a = b := by
  have key := prestableMap_iso_eq_of_curve_hom_eq
    ((ObjectProperty.ι _).mapIso a.hom.hom.iso) ((ObjectProperty.ι _).mapIso b.hom.hom.iso) h
  exact Iso.ext (ObjectProperty.hom_ext _ (Core.hom_ext (ObjectProperty.hom_ext _
    (congrArg Iso.hom key))))

end HodgeAtoms.Stack
