module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack

/-- View a pointed prestable scheme family as an algebraic-space family. -/
def MarkedCurveFamily.ofPointed {T : Scheme.{u}} {n : ℕ} (F : PointedPrestableFamily T n) :
    MarkedCurveFamily T n where
  space := Over.mk (AlgSpace.ofScheme.map F.toBase)
  marking i := AlgSpace.ofScheme.map (F.marking i)
  marking_comp_hom := by
    intro i
    change AlgSpace.ofScheme.map (F.marking i) ≫ AlgSpace.ofScheme.map F.toBase = _
    rw [← CategoryTheory.Functor.map_comp, F.marking_comp_toBase,
      CategoryTheory.Functor.map_id]
  etaleLocally := by
    refine ⟨Scheme.Cover.mkOfCovers (P := @Etale) PUnit (fun _ => T) (fun _ => 𝟙 T)
      (fun t => ⟨PUnit.unit, t, rfl⟩) (fun _ => inferInstance), fun _ => ?_⟩
    let e : Limits.pullback (yoneda.map F.toBase) (yoneda.map (𝟙 T)) ≅ yoneda.obj F.total :=
      asIso (pullback.fst _ _)
    refine ⟨F, e, ?_, fun j => ?_⟩
    · change pullback.fst _ _ ≫ yoneda.map F.toBase =
        pullback.snd (yoneda.map F.toBase) (yoneda.map (𝟙 T))
      simpa using pullback.condition (f := yoneda.map F.toBase) (g := yoneda.map (𝟙 T))
    · change yoneda.map (F.marking j) ≫ e.inv ≫ e.hom =
        yoneda.map (𝟙 T) ≫ yoneda.map (F.marking j)
      simp








end HodgeAtoms.Stack
