module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.family_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve

/-!
# Total spaces of the large groupoids of marked families

The total space functor on the marked families with all their isomorphisms, and its comparison
over a slice with the total space functor on the small stack of marked families.
-/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- The functor of points of the total space of a marked family, on the large groupoids. -/
abbrev familiesTotal (n : ℕ) :
    (markedCurveFamilies.{0} n).CoGrothendieck ⥤ Scheme.{0}ᵒᵖ ⥤ Type where
  obj z := z.fiber.obj.of.space.left.obj
  map {z w} t := t.fiber.hom.iso.hom.1.left.hom ≫
    pullback.fst w.fiber.obj.of.space.hom.hom (AlgSpace.ofScheme.map t.base).hom
  map_id z := pullback.lift_fst _ _ _
  map_comp {x y z} f g := by
    let F := markedCurveFamilies.{0} n
    let c := (Cat.Hom.toNatIso (F.mapComp g.base.op.toLoc f.base.op.toLoc)).app z.fiber
    have h : c.hom.hom.iso.hom.1.left.hom ≫
          (pullback.fst ((F.map g.base.op.toLoc).toFunctor.obj z.fiber).obj.of.space.hom.hom
              (AlgSpace.ofScheme.map f.base).hom ≫
            pullback.fst z.fiber.obj.of.space.hom.hom (AlgSpace.ofScheme.map g.base).hom) =
        pullback.fst z.fiber.obj.of.space.hom.hom
          (AlgSpace.ofScheme.map (f.base ≫ g.base)).hom := by
      change (((MarkedCurveFamily.pullbackCompIso g.base f.base n).hom.app
        z.fiber.obj.of).1.left).hom ≫ _ ≫ _ = _
      dsimp only [MarkedCurveFamily.pullbackCompIso, NatIso.ofComponents_hom_app,
        MarkedCurveFamily.homMk, Over.homMk_left]
      repeat (first | erw [Category.assoc] | erw [pullback.lift_fst_assoc] |
        erw [pullback.lift_fst])
    have h1 : ((F.map f.base.op.toLoc).toFunctor.map g.fiber).hom.iso.hom.1.left.hom ≫
          pullback.fst ((F.map g.base.op.toLoc).toFunctor.obj z.fiber).obj.of.space.hom.hom
            (AlgSpace.ofScheme.map f.base).hom =
        pullback.fst y.fiber.obj.of.space.hom.hom (AlgSpace.ofScheme.map f.base).hom ≫
          g.fiber.hom.iso.hom.1.left.hom := pullback.lift_fst _ _ _
    have hi : c.inv.hom.iso.hom.1.left.hom ≫ c.hom.hom.iso.hom.1.left.hom = 𝟙 _ :=
      congrArg (fun φ => φ.hom.iso.hom.1.left.hom) c.inv_hom_id
    have hc := (congrArg (c.inv.hom.iso.hom.1.left.hom ≫ ·) h.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans (Category.id_comp _)))
    change (f.fiber.hom.iso.hom.1.left.hom ≫
      ((F.map f.base.op.toLoc).toFunctor.map g.fiber).hom.iso.hom.1.left.hom ≫
        c.inv.hom.iso.hom.1.left.hom) ≫ _ = _
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _))

/-- The structure map of the total space. -/
def familiesTotalBase (n : ℕ) :
    familiesTotal n ⟶ Pseudofunctor.CoGrothendieck.forget (markedCurveFamilies.{0} n) ⋙ yoneda where
  app z := z.fiber.obj.of.space.hom.hom
  naturality {z w} t := by
    refine (Category.assoc _ _ _).trans ?_
    rw [pullback.condition]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact congrArg (·.hom) (Over.w t.fiber.hom.iso.hom.1)

/-- The markings as sections of the total space. -/
def familiesTotalMarking (n : ℕ) (i : Fin n) :
    Pseudofunctor.CoGrothendieck.forget (markedCurveFamilies.{0} n) ⋙ yoneda ⟶ familiesTotal n where
  app z := (z.fiber.obj.of.marking i).hom
  naturality {z w} t := by
    have h := congrArg (·.hom) (t.fiber.hom.iso.hom.2 i)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      (pullback.lift_fst _ _ _))).symm

/-- The value of the structure map. -/
theorem familiesTotalBase_app (n : ℕ) (z : (markedCurveFamilies.{0} n).CoGrothendieck) :
    (familiesTotalBase n).app z = z.fiber.obj.of.space.hom.hom := by
  rfl

/-- The value of a marking. -/
theorem familiesTotalMarking_app (n : ℕ) (i : Fin n)
    (z : (markedCurveFamilies.{0} n).CoGrothendieck) :
    (familiesTotalMarking n i).app z = (z.fiber.obj.of.marking i).hom := by
  rfl

end HodgeAtoms.Stack
