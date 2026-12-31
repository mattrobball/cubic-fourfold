module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.api
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target.orbit

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S) [ModObj T.X Y]
    (n : ℕ) (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
local notation "A₀" => TargetPresheafAction.ofModObj T Y

/-- A labelled curve arrow descends to the associated target whenever
its inverse label is the transition between the two torsor coordinates. -/
theorem markedLabelCurve_orbit
    (h : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A₀ n U g).obj X))
    {U B : Over S} [ModObj T.X U] {π : U ⟶ B} {Z : Over B.left}
    {cover : U ⊗ Y ⟶ (Over.map B.hom).obj Z}
    (ha : IsAlgebraicAssociatedBundle (ModObj.smul (M := T.X) (X := U))
      (ModObj.smul (M := T.X) (X := Y)) π Z cover)
    {x y : LabelledTotal (restrictMarkedMapCoherentAction A₀ n P h).action} (f : x ⟶ y)
    (p : x.base.unop.base.unop ⟶ U) (q : y.base.unop.base.unop ⟶ U)
    (g : x.base.unop.base.unop ⟶ T.X)
    (hl : (yonedaGrp.obj T).singleObjFiber f.base.unop =
      (show x.base.unop.base.unop ⟶ T.X from g⁻¹))
    (hp : g • p = f.base.unop.base.unop ≫ q)
    (j : x.fiber.obj.of.obj.curve.total ⟶ (U ⊗ Y).left)
    (k : y.fiber.obj.of.obj.curve.total ⟶ (U ⊗ Y).left)
    (hj : j ≫ (fst U Y).left = x.fiber.obj.of.obj.curve.toBase ≫ p.left)
    (hx : j ≫ (snd U Y).left = x.fiber.obj.of.obj.map ≫ pullback.fst Y.hom x.base.unop.base.unop.hom)
    (hk : k ≫ (fst U Y).left = y.fiber.obj.of.obj.curve.toBase ≫ q.left)
    (hy : k ≫ (snd U Y).left = y.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y.base.unop.base.unop.hom) :
    markedLabelCurve T Y A₀ n P h f ≫ k ≫ cover.left = j ≫ cover.left := by
  let V := x.base.unop.base.unop
  let D : Over S := Over.mk (x.fiber.obj.of.obj.curve.toBase ≫ V.hom)
  let v : D ⟶ V := Over.homMk x.fiber.obj.of.obj.curve.toBase rfl
  let c := markedLabelCurve T Y A₀ n P h f
  obtain ⟨t, ht, he⟩ := markedLabelCurve_evaluation T Y n P h f
  have hl' : (show V ⟶ T.X from (yonedaGrp.obj T).singleObjFiber f.base.unop) = g⁻¹ := hl
  change _ = ((v ≫ (show V ⟶ T.X from (yonedaGrp.obj T).singleObjFiber f.base.unop)) • t).left at he
  rw [hl', GrpObj.comp_inv] at he
  refine associatedBundleOrbitEquation ha c j k (v ≫ g) (v ≫ p) ((v ≫ g)⁻¹ • t)
    hj (hx.trans he) ?_ ?_
  · have hw := (markedLabelCurve_cartesian T Y A₀ n P h f).1.w
    have hu : (v ≫ g) • (v ≫ p) = v ≫ f.base.unop.base.unop ≫ q := by
      rw [← ModObj.comp_smul, hp]
    rw [hk, ← Category.assoc, hw, Category.assoc]
    exact congrArg Over.Hom.left hu.symm
  · rw [hy, ht]
    exact congrArg Over.Hom.left (smul_inv_smul (v ≫ g) t).symm

end HodgeAtoms
