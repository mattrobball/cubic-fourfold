module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- An isomorphism in the category of marked curve families gives an isomorphism of
the underlying total spaces. -/
noncomputable def curveModelSpaceIsoOfFamiliesIso {k : ℕ} {T : Scheme.{0}}
    {A B : (markedCurveFamilies k).obj ⟨op T⟩} (e : A ≅ B) :
    A.obj.of.space.left.obj ≅ B.obj.of.space.left.obj :=
  ⟨e.hom.hom.iso.hom.1.left.hom, e.inv.hom.iso.hom.1.left.hom,
    by
      have h := congrArg (fun f => f.hom.iso.hom.1.left.hom) e.hom_inv_id
      exact h,
    by
      have h := congrArg (fun f => f.hom.iso.hom.1.left.hom) e.inv_hom_id
      exact h⟩

/-- An isomorphism of marked curves gives an isomorphism of their total spaces. -/
noncomputable def curveModelSpaceIsoOfIso {k : ℕ} {T : Scheme.{0}}
    {X Y : (markedCurveStack k).obj ⟨op T⟩} (e : X ≅ Y) :
    (familyOf X).space.left.obj ≅ (familyOf Y).space.left.obj :=
  curveModelSpaceIsoOfFamiliesIso
    ((ShrinkHoms.inverse ((markedCurveFamilies k).obj ⟨op T⟩)).mapIso e)

/-- The total-space isomorphism from an isomorphism of marked curve families respects
the structure maps to the base. -/
theorem curveModelSpaceHomCompOfFamiliesIso {k : ℕ} {T : Scheme.{0}}
    {A B : (markedCurveFamilies k).obj ⟨op T⟩} (e : A ≅ B) :
    (curveModelSpaceIsoOfFamiliesIso e).hom ≫ B.obj.of.space.hom.hom =
      A.obj.of.space.hom.hom := by
  have h := congrArg InducedCategory.Hom.hom e.hom.hom.iso.hom.1.w
  exact h

/-- The total-space isomorphism from an isomorphism of marked curves respects the
structure maps to the base. -/
theorem curveModelSpaceHomCompOfIso {k : ℕ} {T : Scheme.{0}}
    {X Y : (markedCurveStack k).obj ⟨op T⟩} (e : X ≅ Y) :
    (curveModelSpaceIsoOfIso e).hom ≫ (familyOf Y).space.hom.hom =
      (familyOf X).space.hom.hom :=
  curveModelSpaceHomCompOfFamiliesIso
    ((ShrinkHoms.inverse ((markedCurveFamilies k).obj ⟨op T⟩)).mapIso e)

/-- The total-space isomorphism from an isomorphism of marked curve families preserves
the markings. -/
theorem curveModelMarkingCompOfFamiliesIso {k : ℕ} {T : Scheme.{0}}
    {A B : (markedCurveFamilies k).obj ⟨op T⟩} (e : A ≅ B) (j : Fin k) :
    (A.obj.of.marking j).hom ≫ (curveModelSpaceIsoOfFamiliesIso e).hom =
      (B.obj.of.marking j).hom := by
  have h := congrArg InducedCategory.Hom.hom (e.hom.hom.iso.hom.2 j)
  exact h

/-- The hom of the total-space isomorphism of marked curve families is the
total-space map of the hom of the family isomorphism. -/
theorem curveModelSpaceIsoOfFamiliesIso_hom {k : ℕ} {T : Scheme.{0}}
    {A B : (markedCurveFamilies k).obj ⟨op T⟩} (e : A ≅ B) :
    (curveModelSpaceIsoOfFamiliesIso e).hom = e.hom.hom.iso.hom.1.left.hom := by
  rfl

/-- The hom of the total-space isomorphism of marked curves is the total-space
map of the hom. -/
theorem curveModelSpaceIsoOfIso_hom {k : ℕ} {T : Scheme.{0}}
    {X Y : (markedCurveStack k).obj ⟨op T⟩} (e : X ≅ Y) :
    (curveModelSpaceIsoOfIso e).hom = (familyHom e.hom).left.hom := by
  rfl

/-- The total-space isomorphism from an isomorphism of marked curves preserves the
markings. -/
theorem curveModelMarkingCompOfIso {k : ℕ} {T : Scheme.{0}}
    {X Y : (markedCurveStack k).obj ⟨op T⟩} (e : X ≅ Y) (j : Fin k) :
    ((familyOf X).marking j).hom ≫ (curveModelSpaceIsoOfIso e).hom =
      ((familyOf Y).marking j).hom :=
  curveModelMarkingCompOfFamiliesIso
    ((ShrinkHoms.inverse ((markedCurveFamilies k).obj ⟨op T⟩)).mapIso e) j

end HodgeAtoms.Stack
