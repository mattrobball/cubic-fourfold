module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- A morphism of families carries the `j`-th marking of the source to that of the target, on
underlying presheaves. -/
theorem familyHom_marking_hom {n : ℕ} {T : Scheme.{u}} {X Y : Family n T} (f : X ⟶ Y)
    (j : Fin n) :
    ((familyOf X).marking j).hom ≫ (familyHom f).left.hom =
      ((familyOf Y).marking j).hom := by
  exact congrArg InducedCategory.Hom.hom
    ((((ShrinkHoms.inverse _).map f).hom.iso.hom).2 j)

/-- The `j`-th marking of a pulled-back family, followed by the first projection, is the base
map followed by the `j`-th marking, on underlying presheaves. -/
theorem pullback_marking_fst_hom {T T' : Scheme.{u}} {n : ℕ} (h : T' ⟶ T)
    (F : MarkedCurveFamily T n) (j : Fin n) :
    ((F.pullback h).marking j).hom ≫
        pullback.fst F.space.hom.hom
          (InducedCategory.Hom.hom (AlgSpace.ofScheme.map h)) =
      InducedCategory.Hom.hom (AlgSpace.ofScheme.map h) ≫ (F.marking j).hom := by
  dsimp only [MarkedCurveFamily.pullback]
  rw [ObjectProperty.homMk_hom, pullback.lift_fst]
  rfl

end HodgeAtoms
