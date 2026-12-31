module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Passing to the representable presheaves of two schemes preserves and reflects density
of the range of a scheme morphism. -/
@[blueprint "scheme_points_dense_range"]
theorem schemePointsDenseRange_iff {S T : Scheme.{u}} (f : S ⟶ T) :
    DenseRange (Points.map (yoneda.map f)) ↔ DenseRange f := by
  have fieldScheme_data (X : Scheme.{u}) (hX : IsSpecOfField X) :
      Subsingleton X ∧ Nonempty X := by
    obtain ⟨K, hK, ⟨e⟩⟩ := hX
    let _ := hK.toField
    let e : X ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  let fieldPoint (X : Scheme.{u}) (hX : IsSpecOfField X) : X :=
    Classical.choice (fieldScheme_data X hX).2
  let pointOfRep (X : Scheme.{u}) (a : FieldPoint (yoneda.obj X)) : X :=
    (show a.S ⟶ X from a.x) (fieldPoint a.S a.isSpecOfField)
  let pointOf (X : Scheme.{u}) : Points (yoneda.obj X) → X :=
    Points.lift (pointOfRep X) (by
      intro a b hab
      obtain ⟨L, hL, i, j, h⟩ := hab
      let ax : a.S ⟶ X := a.x
      let bx : b.S ⟶ X := b.x
      let z := fieldPoint L hL
      have hA : i z = fieldPoint a.S a.isSpecOfField :=
        (fieldScheme_data a.S a.isSpecOfField).1.elim _ _
      have hB : j z = fieldPoint b.S b.isSpecOfField :=
        (fieldScheme_data b.S b.isSpecOfField).1.elim _ _
      change i ≫ ax = j ≫ bx at h
      calc
        pointOfRep X a = ax (i z) := by change ax (fieldPoint a.S a.isSpecOfField) = _; rw [hA]
        _ = (i ≫ ax) z := by simp
        _ = (j ≫ bx) z := by rw [h]
        _ = bx (j z) := by simp
        _ = pointOfRep X b := by change _ = bx (fieldPoint b.S b.isSpecOfField); rw [hB])
  have pointOf_mk (X : Scheme.{u}) (a : FieldPoint (yoneda.obj X)) :
      pointOf X (Points.mk a) = pointOfRep X a := by
    exact Points.lift_mk _ _ _
  have pointOf_schemePoint (X : Scheme.{u}) (x : X) :
      pointOf X (schemePoint X x) = x := by
    rw [schemePoint, pointOf_mk]
    change X.fromSpecResidueField x
      (fieldPoint (Spec (X.residueField x))
        ⟨X.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩) = x
    exact Scheme.fromSpecResidueField_apply x
      (fieldPoint (Spec (X.residueField x))
        ⟨X.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩)
  have schemePoint_pointOf (X : Scheme.{u}) (p : Points (yoneda.obj X)) :
      schemePoint X (pointOf X p) = p := by
    induction p using Points.ind with
    | mk a =>
      let z := fieldPoint a.S a.isSpecOfField
      let v : a.S ⟶ X := a.x
      have hEq : schemePoint X (pointOfRep X a) = Points.mk a := by
        rw [schemePoint]
        apply Points.sound
        refine ⟨Spec (a.S.residueField z),
          ⟨a.S.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          Spec.map (v.residueFieldMap z), a.S.fromSpecResidueField z, ?_⟩
        change Spec.map (v.residueFieldMap z) ≫ X.fromSpecResidueField (v z) =
          a.S.fromSpecResidueField z ≫ v
        exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z
      simpa only [pointOf_mk] using hEq
  have schemePoint_map {U V : Scheme.{u}} (v : U ⟶ V) (z : U) :
      Points.map (yoneda.map v) (schemePoint U z) = schemePoint V (v z) := by
    simp only [schemePoint, Points.map_mk]
    refine Points.sound ⟨Spec (U.residueField z),
      ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (v.residueFieldMap z), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id,
      Quiver.Hom.unop_op, Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z).symm
  have continuous_schemePoint (X : Scheme.{u}) :
      Continuous (schemePoint X) := by
    have h : Continuous (fun y : X =>
        Points.map (𝟙 (yoneda.obj X)) (schemePoint X y)) :=
      continuous_iSup_rng (i := X)
        (continuous_iSup_rng (i := 𝟙 (yoneda.obj X)) continuous_coinduced_rng)
    have hEq : (fun y : X =>
        Points.map (𝟙 (yoneda.obj X)) (schemePoint X y)) = schemePoint X := by
      funext y
      exact pointsMap_id (yoneda.obj X) (schemePoint X y)
    rw [hEq] at h
    exact h
  have continuous_pointOf (X : Scheme.{u}) : Continuous (pointOf X) := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    let v : U ⟶ X := yonedaEquiv u
    have hu : u = yoneda.map v := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map]
    have hcomp : (fun y : U => pointOf X (Points.map u (schemePoint U y))) = v := by
      funext y
      rw [hu, schemePoint_map v y, pointOf_schemePoint]
    change Continuous (fun y : U => pointOf X (Points.map u (schemePoint U y)))
    rw [hcomp]
    exact v.continuous
  let pointEquiv (X : Scheme.{u}) : X ≃ Points (yoneda.obj X) :=
    ⟨schemePoint X, pointOf X, pointOf_schemePoint X, schemePoint_pointOf X⟩
  let pointHomeomorph (X : Scheme.{u}) : X ≃ₜ Points (yoneda.obj X) :=
    Homeomorph.mk (pointEquiv X) (continuous_schemePoint X) (continuous_pointOf X)
  have hrange' : Set.range (Points.map (yoneda.map f)) =
      schemePoint T '' Set.range f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨f (pointOf S x), ⟨pointOf S x, rfl⟩, ?_⟩
      calc
        schemePoint T (f (pointOf S x)) =
            Points.map (yoneda.map f) (schemePoint S (pointOf S x)) :=
          (schemePoint_map f (pointOf S x)).symm
        _ = Points.map (yoneda.map f) x := by rw [schemePoint_pointOf S x]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := hy
      exact ⟨schemePoint S x, schemePoint_map f x⟩
  have hrange : Set.range (Points.map (yoneda.map f)) =
      (pointHomeomorph T) '' Set.range f := by
    change Set.range (Points.map (yoneda.map f)) = schemePoint T '' Set.range f
    exact hrange'
  unfold DenseRange
  rw [dense_iff_closure_eq, dense_iff_closure_eq, hrange,
    ← (pointHomeomorph T).image_closure]
  constructor
  · intro h
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : pointHomeomorph T x ∈
        pointHomeomorph T '' closure (Set.range f) := by
      rw [h]
      exact Set.mem_univ _
    rcases hx with ⟨y, hy, hxy⟩
    exact (pointHomeomorph T).injective hxy ▸ hy
  · intro h
    rw [h]
    ext x
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      obtain ⟨y, rfl⟩ := (pointHomeomorph T).surjective x
      exact ⟨y, Set.mem_univ _, rfl⟩

end HodgeAtoms.Stack
