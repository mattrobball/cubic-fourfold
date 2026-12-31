module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A marked curve family of genus zero that becomes a pointed prestable family after an etale
base change has genus zero in the sense of the structure morphism of that family. -/
theorem genusZero_of_markedChart {S T : Scheme.{u}} {n : ℕ}
    (F : MarkedCurveFamily S n) (h : F.GenusZero)
    (g : T ⟶ S) (hg : Etale g)
    (P : PointedPrestableFamily T n)
    (a : F.pullback g ≅ MarkedCurveFamily.ofPointed P) :
    Stack.GenusZero P.toBase := by
  let e : pullback F.space.hom.hom (yoneda.map g) ≅ yoneda.obj P.total :=
    { hom := a.hom.1.left.hom
      inv := a.inv.1.left.hom
      hom_inv_id := by
        have h' := congrArg (fun f : F.pullback g ⟶ F.pullback g => f.1.left.hom)
          a.hom_inv_id
        exact h'
      inv_hom_id := by
        have h' := congrArg (fun f : MarkedCurveFamily.ofPointed P ⟶
            MarkedCurveFamily.ofPointed P => f.1.left.hom) a.inv_hom_id
        exact h' }
  have hcomp : e.hom ≫ yoneda.map P.toBase =
      pullback.snd F.space.hom.hom (yoneda.map g) := by
    have h' := congrArg InducedCategory.Hom.hom (Over.w a.hom.1)
    exact h'
  have hmark : ∀ j, yoneda.map (P.marking j) ≫ e.inv ≫
      pullback.fst F.space.hom.hom (yoneda.map g) =
      yoneda.map g ≫ (F.marking j).hom := by
    intro j
    have h' := congrArg InducedCategory.Hom.hom (a.inv.2 j)
    rw [← Category.assoc]
    have hinv : yoneda.map (P.marking j) ≫ e.inv =
        ((F.pullback g).marking j).hom := h'
    rw [hinv]
    have hlift := pullback.lift_fst (f := F.space.hom.hom)
      (g := yoneda.map g)
      (AlgSpace.ofScheme.map g ≫ F.marking j).hom (𝟙 (yoneda.obj T))
      (by
        have hc := congrArg InducedCategory.Hom.hom
          (congrArg (AlgSpace.ofScheme.map g ≫ ·) (F.marking_comp_hom j))
        exact hc.trans (Category.comp_id _) |>.trans (Category.id_comp _).symm)
    have hmark : ((F.pullback g).marking j).hom ≫
        pullback.fst F.space.hom.hom (yoneda.map g) =
        (AlgSpace.ofScheme.map g ≫ F.marking j).hom := by
      change pullback.lift (AlgSpace.ofScheme.map g ≫ F.marking j).hom
          (𝟙 (yoneda.obj T)) _ ≫
          pullback.fst F.space.hom.hom (yoneda.map g) =
        (AlgSpace.ofScheme.map g ≫ F.marking j).hom
      exact hlift
    have hfinal : (AlgSpace.ofScheme.map g ≫ F.marking j).hom =
        yoneda.map g ≫ (F.marking j).hom := rfl
    exact hmark.trans hfinal
  exact h T g hg P e hcomp hmark

end HodgeAtoms.Stack
