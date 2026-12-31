module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.point

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
universe u v r w z

/-- A relation on ordinary and labelled arrows holds whenever the
base, fibre target and fibre morphism match after transport. -/
def UnitLabelledArrowTest {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} (A : CoherentGroupPresheafAction G F)
    {D : Type*} [Category* D] (R : D ⥤ C)
    (m : ∀ x, F.obj ⟨op (R.obj x)⟩)
    (m' : ∀ x, A.action.obj ⟨G.singleObjSection.toFunctor.obj (op (R.obj x))⟩) :
    let J := G.singleObjSection.toFunctor
    let P := A.action
    let X (x : D) : F.CoGrothendieck := ⟨R.obj x, m x⟩
    let Z (x : D) : LabelledTotal P := ⟨op (J.obj (op (R.obj x))), m' x⟩
    (∀ x y, (X x ⟶ X y) → (Z x ⟶ Z y) → Prop) → Prop := by
  intro J P X Z Q
  exact ∀ x y (k : X x ⟶ X y) (g : Z x ⟶ Z y),
    k.base = g.base.unop.base.unop →
    HEq ((F.map k.base.op.toLoc).toFunctor.obj (m y))
      ((P.map g.base.unop.toLoc).toFunctor.obj (m' y)) →
    HEq k.fiber g.fiber → Q x y k g

def unitLabelledPointRecovery {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} (A : CoherentGroupPresheafAction G F)
    {D : Type*} [Category* D] (R : D ⥤ C)
    (m : ∀ x, F.obj ⟨op (R.obj x)⟩)
    (m' : ∀ x, A.action.obj ⟨G.singleObjSection.toFunctor.obj (op (R.obj x))⟩) :
    let J := G.singleObjSection.toFunctor
    let P := A.action
    let X (x : D) : F.CoGrothendieck := ⟨R.obj x, m x⟩
    let Z (x : D) : LabelledTotal P := ⟨op (J.obj (op (R.obj x))), m' x⟩
    (∀ x y, (X x ⟶ X y) → (Z x ⟶ Z y) → Prop) → Prop := by
  intro J P X Z Q
  exact ∀ (I : ∀ b, IsGroupoid (P.obj b))
    (E : Dᵒᵖ ⥤ P.Grothendieck)
    (hE : E ⋙ Pseudofunctor.Grothendieck.forget P = R.op ⋙ J),
    let L := grothSectionFunctor P (unopUnop _)
    ∀ (hF : ∀ b : Cᵒᵖ, IsGroupoid (F.obj ⟨b⟩)),
      ∀ (c : ∀ {x y : D}, (x ⟶ y) → (Z x ⟶ Z y))
        (_hi : ∀ x, c (𝟙 x) = 𝟙 _)
        (_hc : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g)
        (e : ∀ x, L.obj (op (Z x)) = E.obj (op x))
        (_he : ∀ {x y} (f : x ⟶ y), L.map (c f).op ≫ eqToHom (e x) =
          eqToHom (e y) ≫ E.map f.op),
      let B := coherentActionUnitLabelledDiagram A hF R E hE
      ∃ i : ∀ x, B.val.obj x ≅ X x,
        (∀ x, (i x).hom.base = eqToHom (Functor.congr_obj B.property x)) ∧
        ∀ {x y} (f : x ⟶ y), Q x y ((i x).inv ≫ B.val.map f ≫ (i y).hom) (c f)

theorem unitLabelledPointComparison_of_test {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} (A : CoherentGroupPresheafAction G F)
    {D : Type*} [Category* D] (R : D ⥤ C)
    (m : ∀ x, F.obj ⟨op (R.obj x)⟩)
    (m' : ∀ x, A.action.obj ⟨G.singleObjSection.toFunctor.obj (op (R.obj x))⟩) :
    let J := G.singleObjSection.toFunctor
    let P := A.action
    let X (x : D) : F.CoGrothendieck := ⟨R.obj x, m x⟩
    let Z (x : D) : LabelledTotal P := ⟨op (J.obj (op (R.obj x))), m' x⟩
    ∀ Q : ∀ x y, (X x ⟶ X y) → (Z x ⟶ Z y) → Prop,
      (∀ x, HEq (m x) (m' x)) → UnitLabelledArrowTest G A R m m' Q →
        unitLabelledPointRecovery G A R m m' Q := by
  intro J P X Z Q hm q
  unfold unitLabelledPointRecovery
  intro I E hE L hF c hi hc e he
  exact unitLabelledPointComparison G A R E hE hF m m' hm c hi hc e he Q q


variable {S : Scheme.{0}} (T : Grp (Over S)) (Y : Over S)
    (A : TargetPresheafAction Y.hom (yonedaGrp.obj T)) (n : ℕ)
    (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

set_option quotPrecheck false

local notation "Bₘ" => (restrictMarkedMapCoherentAction A n P hP).action
local notation "Jₘ" => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "πₘ" => markedLabelCurve T Y A n P hP

/-- Transport of arrows from the unit section compares the two curve maps. -/
theorem unitCurveTransportLaw {D : Type*} [Category* D] (R : D ⥤ Over S) :
    let J := (yonedaGrp.obj T).singleObjSection.toFunctor
    let P₀ := (restrictMarkedMapCoherentAction A n P hP).action
    ∀ (m : ∀ x, P.fullsubcategory.obj ⟨op (R.obj x)⟩),
      let X (x : D) : P.fullsubcategory.CoGrothendieck := ⟨R.obj x, m x⟩
      let Z (x : D) : LabelledTotal P₀ := ⟨op (J.obj (op (R.obj x))), m x⟩
      let Q : ∀ x y, (X x ⟶ X y) → (Z x ⟶ Z y) → Prop :=
        fun _ _ k g => markedMapTotalCurveMap P k = πₘ g
      UnitLabelledArrowTest (yonedaGrp.obj T) (restrictMarkedMapCoherentAction A n P hP) R m m Q := by
  intro J P₀ m X Z Q
  unfold UnitLabelledArrowTest
  exact fun _ _ k g => markedLabelCurve_restriction T Y A n P hP k g

/-- The canonical unit recovery of a labelled diagram of marked maps
has vertical isomorphisms under which each curve arrow is the prescribed one. -/
theorem markedLabelledPointComparison {D : Type*} [Category* D] (R : D ⥤ Over S) :
    let J := (yonedaGrp.obj T).singleObjSection.toFunctor
    let P₀ := (restrictMarkedMapCoherentAction A n P hP).action
    ∀ (m : ∀ x, P.fullsubcategory.obj ⟨op (R.obj x)⟩),
      let X (x : D) : P.fullsubcategory.CoGrothendieck := ⟨R.obj x, m x⟩
      let Z (x : D) : LabelledTotal P₀ := ⟨op (J.obj (op (R.obj x))), m x⟩
      let Q : ∀ x y, (X x ⟶ X y) → (Z x ⟶ Z y) → Prop :=
        fun _ _ k g => markedMapTotalCurveMap P k = πₘ g
      unitLabelledPointRecovery (yonedaGrp.obj T) (restrictMarkedMapCoherentAction A n P hP) R m m Q := by
  intro J P₀ m X Z Q
  exact unitLabelledPointComparison_of_test (yonedaGrp.obj T)
    (restrictMarkedMapCoherentAction A n P hP) R m m Q (fun _ => HEq.rfl)
    (unitCurveTransportLaw T Y A n P hP R m)

end HodgeAtoms
