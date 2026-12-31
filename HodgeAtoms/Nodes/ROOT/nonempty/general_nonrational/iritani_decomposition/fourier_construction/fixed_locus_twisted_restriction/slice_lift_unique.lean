module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_projection
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api

import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.fiber.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_lift_unique
public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

open AlgebraicTopology.Singular
/-- On slice fibres the glued projection lifts arrows preserving the
ordered nodes uniquely if its projections have independent arrows. -/
theorem bigJFixed_slice_lift_unique (Y : SmoothProjectiveComplexVariety)
    (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) {n k : ℕ} {m : Fin (n+1) → ℕ}
    (W : Fin (n+1) → SmoothProjectiveComplexVariety)
    (f : ∀ i, (W i).over ⟶ Y.over) [∀ i, IsClosedImmersion (f i).left]
    (β : ∀ i, IntegralSingularHomology 2 (ComplexPoint (W i).over))
    (u : Fin n ↪ Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (c : Fin k → Fin (n+1)) (a : ∀ j, Fin (m (c j)))
    (δ : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let Q := fun i => degreeStableMapProperty (W i) (m i) (β i)
    let _hQ : ∀ i, (Q i).IsClosedUnderMapObj := fun i =>
      degreeStableMapProperty_isClosed (W i) (m i) (β i)
    ∀ p : ∀ i, X ⟶ (Q i).fullsubcategory,
    let L := fun i => Pseudofunctor.CoGrothendieck.map (p i)
    let A := fun x i => ((L i).obj x).fiber.obj.of.obj
    let r := fun {x y : X.CoGrothendieck} (h : x ⟶ y) i =>
      markedMapTotalCurveMap (Q i) ((L i).map h)
    let P := degreeStableMapProperty Y k δ
    let _hP := degreeStableMapProperty_isClosed Y k δ
    ∀ (α : X ⟶ P.fullsubcategory),
    let J := Pseudofunctor.CoGrothendieck.map α
    let G := fun x => (J.obj x).fiber.obj.of.obj
    ∀ b : ∀ x i, (A x i).curve.total ⟶ (G x).curve.total,
      (∀ {x y} (h : x ⟶ y) i, b x i ≫ markedMapTotalCurveMap P (J.map h) = r h i ≫ b y i) →
      (∀ x, (∀ i, IsClosedImmersion (b x i)) ∧
        (∀ i, b x i ≫ (G x).curve.toBase = (A x i).curve.toBase) ∧
        (∀ i, b x i ≫ (G x).map ≫ pullback.fst _ _ = (A x i).map ≫ pullback.fst _ _ ≫ (f i).left) ∧
        (∀ w, (A x 0).curve.marking (u w) ≫ b x 0 =
          (A x w.succ).curve.marking (v w) ≫ b x w.succ) ∧
        (∀ j, (A x (c j)).curve.marking (a j) ≫ b x (c j) = (G x).curve.marking j) ∧
        ∀ (Z : Scheme.{0}) (f : ∀ i, (A x i).curve.total ⟶ Z),
        (∀ w, (A x 0).curve.marking (u w) ≫ f 0 =
          (A x w.succ).curve.marking (v w) ≫ f w.succ) →
        ∃! l : (G x).curve.total ⟶ Z, ∀ i, b x i ≫ l = f i) →
    (∀ i (y : Fin (m i)), (∃ j, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨c j,a j⟩) ∨
      (∃ w, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨0,u w⟩) ∨
      ∃ w : Fin n, (⟨i,y⟩ : Σ i, Fin (m i)) = ⟨w.succ,v w⟩) →
    ∀ (a₀ : Fin (m 0)), a₀ ∉ Set.range u →
    ∀ (U : Over S) (x y : X.obj ⟨op U⟩),
    let I := Pseudofunctor.CoGrothendieck.ι X U
    let F := (α.app ⟨op U⟩).toFunctor
    let node := fun z w => (A (I.obj z) 0).curve.marking (u w) ≫ b (I.obj z) 0
    Function.Bijective (fun h : x ⟶ y => fun i => ((p i).app ⟨op U⟩).toFunctor.map h) →
    ∀ g : F.obj x ⟶ F.obj y,
    (∀ w (z : U.left), (node x w ≫ g.hom.iso.hom.hom.curve.hom) z = node y w z) →
    ∃! h : x ⟶ y, F.map h = g := by
  intro Q _ p L A r P _ α J G b compat gl full a₀ ha U x y I F node bij g hn
  obtain ⟨cx,px,hx,ix,mx,ux⟩ := gl (I.obj x)
  obtain ⟨cy,py,hy,iy,my,uy⟩ := gl (I.obj y)
  let D := fun i => ((p i).app ⟨op U⟩).toFunctor
  let q := fun h : x ⟶ y => fun i => ((D i).map h).hom
  have hq : Function.Bijective q := by
    constructor
    · intro h l e
      exact bij.1 (funext fun i => ObjectProperty.hom_ext _ (congrFun e i))
    · intro l
      obtain ⟨h,he⟩ := bij.2 (fun i => ObjectProperty.homMk (l i))
      exact ⟨h,funext fun i => congrArg (fun t => t.hom) (congrFun he i)⟩
  have out : (A (I.obj x) 0).curve.marking a₀ ≫ b (I.obj x) 0 ≫ g.hom.iso.hom.hom.curve.hom =
      (A (I.obj y) 0).curve.marking a₀ ≫ b (I.obj y) 0 := by
    rcases full 0 a₀ with ⟨l,h⟩|⟨w,h⟩|⟨w,h⟩
    · have m (z : X.obj ⟨op U⟩) : (A (I.obj z) 0).curve.marking a₀ ≫ b (I.obj z) 0 =
          (G (I.obj z)).curve.marking l := by
        let val : (Σ i, Fin (m i)) → (U.left ⟶ (G (I.obj z)).curve.total) := fun t : Σ i, Fin (m i) => (A (I.obj z) t.1).curve.marking t.2 ≫ b (I.obj z) t.1
        exact (congrArg val h).trans ((gl (I.obj z)).2.2.2.2.1 l)
      rw [← Category.assoc,m,m]
      exact g.hom.iso.hom.hom.curve.marking_comp_hom l
    · exact (ha ⟨w,(eq_of_heq (Sigma.mk.inj h).2).symm⟩).elim
    · exact (w.succ_ne_zero (Sigma.mk.inj h).1.symm).elim
  have cp (h : x ⟶ y) i : b (I.obj x) i ≫ (F.map h).hom.iso.hom.hom.curve.hom =
      (q h i).iso.hom.hom.curve.hom ≫ b (I.obj y) i := by
    have he := compat (I.map h) i
    unfold J I r L at he
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      markedMapTotalCurveMap_ι,markedMapTotalCurveMap_ι] at he
    exact he
  let : ∀ i, Mono (f i).left := fun i => inferInstance
  obtain ⟨l,hl,unique⟩ := bigJFixed_ordered_lift_unique (fun i => (W i).structureMap)
    (fun i => (f i).left) (fun i => ((D i).obj x).obj) (fun i => ((D i).obj y).obj)
    (F.obj x).obj (F.obj y).obj q (fun h => (F.map h).hom) hq u v
    (b (I.obj x)) (b (I.obj y)) px py hx hy ix iy c a mx my ux uy full a₀ ha cp g.hom out hn
  exact ⟨l,ObjectProperty.hom_ext _ hl,fun h e => unique h (congrArg (fun t => t.hom) e)⟩
end HodgeAtoms
