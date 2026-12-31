module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target.stable
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- A system of marked curves with locally lifted stable evaluations
defines a diagram in the relative stable map category if the orbit maps
agree along each curve arrow. The curve comparison and both coordinates
are retained on every test. -/
theorem associatedBundleStableDiagram {S : Scheme.{0}} {G U X B : Over S}
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X} {π : U ⟶ B} {Y : Over B.left}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (ha : IsAlgebraicAssociatedBundle actU actX π Y cover)
    {D : Type*} [Category* D] (V : D ⥤ Scheme.{0})
    (v : ∀ x, V.obj x ⟶ S) (u : ∀ x, V.obj x ⟶ U.left)
    (hu : ∀ x, u x ≫ U.hom = v x)
    (hb : ∀ {x y} (f : x ⟶ y), V.map f ≫ u y ≫ π.left = u x ≫ π.left)
    {n : ℕ} (ξ : ∀ x, MarkedMapObject X.hom (v x) n)
    (hξ : ∀ x, (ξ x).of.obj.IsStableMap)
    (c : ∀ {x y}, (x ⟶ y) → ((ξ x).of.obj.curve.total ⟶ (ξ y).of.obj.curve.total))
    (cid : ∀ x, c (𝟙 x) = 𝟙 _)
    (ccomp : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g)
    (hc : ∀ {x y} (f : x ⟶ y), IsPullback (c f) (ξ x).of.obj.curve.toBase
      (ξ y).of.obj.curve.toBase (V.map f))
    (hm : ∀ {x y} (f : x ⟶ y) i, (ξ x).of.obj.curve.marking i ≫ c f =
      V.map f ≫ (ξ y).of.obj.curve.marking i)
    (he : ∀ {x y} (f : x ⟶ y)
      (j : (ξ x).of.obj.curve.total ⟶ (U ⊗ X).left)
      (k : (ξ y).of.obj.curve.total ⟶ (U ⊗ X).left),
      j ≫ (fst U X).left = (ξ x).of.obj.curve.toBase ≫ u x →
      j ≫ (snd U X).left = (ξ x).of.obj.map ≫ pullback.fst X.hom (v x) →
      k ≫ (fst U X).left = (ξ y).of.obj.curve.toBase ≫ u y →
      k ≫ (snd U X).left = (ξ y).of.obj.map ≫ pullback.fst X.hom (v y) →
      c f ≫ k ≫ cover.left = j ≫ cover.left) :
    let P := stableMapObjectProperty Y.hom n
    ∃ (W : D ⥤ P.fullsubcategory.CoGrothendieck)
      (b : ∀ x, (W.obj x).base = Over.mk (u x ≫ π.left))
      (e : ∀ x, (W.obj x).fiber.obj.of.obj.curve.total ≅ (ξ x).of.obj.curve.total),
      (∀ {x y} (f : x ⟶ y), (W.map f).base.left ≫ (eqToHom (b y)).left =
        (eqToHom (b x)).left ≫ V.map f) ∧
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap P (W.map f) ≫ (e y).hom =
        (e x).hom ≫ c f) ∧
      ∀ x, (e x).hom ≫ (ξ x).of.obj.curve.toBase =
          (W.obj x).fiber.obj.of.obj.curve.toBase ≫ (eqToHom (b x)).left ∧
        (∀ i, (W.obj x).fiber.obj.of.obj.curve.marking i ≫ (e x).hom =
          (eqToHom (b x)).left ≫ (ξ x).of.obj.curve.marking i) ∧
        ∃ j : (ξ x).of.obj.curve.total ⟶ (U ⊗ X).left,
          j ≫ (fst U X).left = (ξ x).of.obj.curve.toBase ≫ u x ∧
          j ≫ (snd U X).left = (ξ x).of.obj.map ≫ pullback.fst X.hom (v x) ∧
          (W.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (W.obj x).base.hom =
            (e x).hom ≫ j ≫ cover.left := by
  intro P
  choose m hw hs hj using fun x => associatedBundleStableTest ha (v x) (u x) (hu x) _ (hξ x)
  choose j hU hX hY using hj
  let Z (x : D) : P.fullsubcategory.CoGrothendieck :=
    ⟨Over.mk (u x ≫ π.left), ⟨⟨⟨⟨(ξ x).of.obj.curve, m x, hw x⟩, (ξ x).of.property⟩⟩, hs x⟩⟩
  have lift (x y : D) (f : x ⟶ y) : ∃ g : Z x ⟶ Z y,
      g.base = Over.homMk (V.map f) (hb f) ∧ markedMapTotalCurveMap P g = c f := by
    apply (exists_markedMapTotalCurveMap_iff P _ _).mpr
    refine ⟨hc f, hm f, ?_⟩
    change c f ≫ m y ≫ pullback.fst Y.hom (u y ≫ π.left) =
      m x ≫ pullback.fst Y.hom (u x ≫ π.left)
    rw [hY, hY]
    exact he f _ _ (hU x) (hX x) (hU y) (hX y)
  choose g gb gc using lift
  let W : D ⥤ P.fullsubcategory.CoGrothendieck :=
    { obj := Z
      map := fun f => g _ _ f
      map_id := by
        intro x
        apply markedMapTotalCurveMap_ext P
        · rw [gb]; exact V.map_id x
        · rw [gc, markedMapTotalCurveMap_id, cid]
      map_comp := by
        intro x y z f k
        apply markedMapTotalCurveMap_ext P
        · change _ = ((g _ _ f).base ≫ (g _ _ k).base).left
          rw [gb, gb, gb]
          exact V.map_comp f k
        · rw [gc, markedMapTotalCurveMap_comp, gc, gc, ccomp] }
  refine ⟨W, fun _ => rfl, fun _ => Iso.refl _, ?_, ?_, ?_⟩
  · intro x y f
    change (g x y f).base.left ≫ 𝟙 _ = 𝟙 _ ≫ V.map f
    rw [gb, Category.comp_id, Category.id_comp]
    rfl
  · intro x y f
    change markedMapTotalCurveMap P (g x y f) ≫ 𝟙 _ = 𝟙 _ ≫ c f
    rw [gc, Category.comp_id, Category.id_comp]
  · intro x
    refine ⟨?_, fun i => ?_, j x, hU x, hX x, ?_⟩
    · change 𝟙 _ ≫ (ξ x).of.obj.curve.toBase = (ξ x).of.obj.curve.toBase ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp]
    · change (ξ x).of.obj.curve.marking i ≫ 𝟙 _ = 𝟙 _ ≫ (ξ x).of.obj.curve.marking i
      rw [Category.comp_id, Category.id_comp]
    · rw [Iso.refl_hom, Category.id_comp]
      exact hY x

end HodgeAtoms
