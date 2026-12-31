module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torsor_diagram_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

/-- Lift a compatible diagram of points of a fixed torsor along a
classifying map of torsor diagrams. The result is a natural section and
its comparison with the prescribed points is an equality. -/
@[blueprint "torsor_diagram_section_lift"]
def torsorDiagramSectionLift {S : Scheme.{u}} (G : Grp (Over S))
    {D : Type*} [Category* D]
    {R : D ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    {B : Over S} (t : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (ρ : R ⟶ (Functor.const D).obj ⟨B, t⟩)
    (w : R ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S))) ⟶ (Functor.const D).obj t.E.left)
    (projection_eq : ∀ x, w.app x ≫ t.π.left = (ρ.app x).base.left) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let base := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    {s : base ⟶ R ⋙ E // s ≫ Functor.whiskerLeft R (torsorTotalProjection G) = 𝟙 base ∧
      ∀ x, ((s.app x) ≫ E.map (ρ.app x)).left = w.app x} := by
  intro H base E
  let Q : D ⥤ H.CoGrothendieck := (Functor.const D).obj ⟨B, t⟩
  let p : base ⟶ Q ⋙ E :=
    { app := fun x => Over.homMk (w.app x) (by
        change w.app x ≫ t.E.hom = (R.obj x).base.hom
        rw [← Over.w t.π, ← Category.assoc, projection_eq x]
        exact Over.w (ρ.app x).base)
      naturality := fun x y f => by
        apply CommaMorphism.ext
        · change (R.map f).base.left ≫ w.app y = w.app x ≫ (E.map (𝟙 (⟨B, t⟩ : H.CoGrothendieck))).left
          rw [E.map_id]
          exact w.naturality f
        · rfl }
  let pb := torsorDiagramCartesianSquare G ρ
  have h : p ≫ Functor.whiskerLeft ((Functor.const D).obj ⟨B, t⟩) (torsorTotalProjection G) =
      𝟙 base ≫ Functor.whiskerRight ρ (Pseudofunctor.CoGrothendieck.forget H) := by
    rw [Category.id_comp]
    apply NatTrans.ext
    funext x
    exact Over.OverMorphism.ext (projection_eq x)
  let s := pb.lift p (𝟙 base) h
  refine ⟨s, pb.lift_snd _ _ _, ?_⟩
  intro x
  exact congrArg Over.Hom.left (NatTrans.congr_app (pb.lift_fst p (𝟙 base) h) x)

end HodgeAtoms.Stack
