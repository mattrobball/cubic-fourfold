module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.bundle
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.extension_along_inclusion
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

/-- Presenting the source of a natural comparison by schemes also presents
its target, with the base marking transported by that comparison. -/
theorem verticalModelAlongIso {D : Type*} [Category* D] {n : ℕ}
    (A : D ⥤ (markedCurveStack.{0} n).CoGrothendieck)
    (v : D → (markedCurveStack.{0} n).CoGrothendieck)
    (w : ∀ {x y : D}, (x ⟶ y) → (v x ⟶ v y))
    (α : ∀ x, v x ≅ A.obj x)
    (hn : ∀ {x y} (g : x ⟶ y), w g ≫ (α y).hom = (α x).hom ≫ A.map g)
    {B : D → Scheme.{0}} (C : ∀ x, PointedPrestableFamily (B x) n)
    (u : ∀ {x y : D}, (x ⟶ y) → ((C x).total ⟶ (C y).total))
    (b : ∀ x, B x ⟶ (v x).base) (b' : ∀ x, B x ⟶ (A.obj x).base)
    (hb : ∀ x, b x ≫ (α x).hom.base = b' x) :
    let M (x : D) := MarkedCurveSections.familyOf (T := (v x).base) (v x).fiber
    (∃ e : ∀ x, yoneda.obj (C x).total ≅ (M x).space.left.obj,
      (∀ x, (e x).hom ≫ (M x).space.hom.hom = yoneda.map ((C x).toBase ≫ b x)) ∧
      (∀ x i, yoneda.map ((C x).marking i) ≫ (e x).hom =
        yoneda.map (b x) ≫ ((M x).marking i).hom) ∧
      ∀ {x y} (f : x ⟶ y), yoneda.map (u f) ≫ (e y).hom =
        (e x).hom ≫ Stack.markedCurveTotalMap (w f)) →
    VerticalCurveModel A C u b' := by
  intro M h
  obtain ⟨e, hp, hm, he⟩ := h
  let i (x : D) : (M x).space.left.obj ≅
      (MarkedCurveSections.familyOf (T := (A.obj x).base) (A.obj x).fiber).space.left.obj :=
    ⟨Stack.markedCurveTotalMap (α x).hom, Stack.markedCurveTotalMap (α x).inv,
      by rw [← Stack.markedCurveTotalMap_comp, Iso.hom_inv_id, Stack.markedCurveTotalMap_id],
      by rw [← Stack.markedCurveTotalMap_comp, Iso.inv_hom_id, Stack.markedCurveTotalMap_id]⟩
  refine (VerticalCurveModel_iff _ _ _ _).mpr ⟨fun x => e x ≪≫ i x, ?_, ?_, ?_⟩
  · intro x
    dsimp only [Iso.trans_hom, i]
    rw [Category.assoc, Stack.markedCurveTotalMap_over, ← Category.assoc, hp,
      ← yoneda.map_comp, Category.assoc, hb]
  · intro x j
    dsimp only [Iso.trans_hom, i]
    rw [← Category.assoc, hm, Category.assoc, Stack.markedCurveTotalMap_marking,
      ← Category.assoc, ← yoneda.map_comp, hb]
  · intro x y g
    dsimp only [Iso.trans_hom, i]
    rw [← Category.assoc, he, Category.assoc, ← Stack.markedCurveTotalMap_comp,
      hn, Stack.markedCurveTotalMap_comp, Category.assoc]

/-- Transport a model from the slice to its extension along the actual
inclusion, preserving the specified comparison on all test arrows. -/
theorem verticalSliceModel {S : Scheme.{0}} {n : ℕ}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i) (a : sliceExtension F ⟶ markedCurveStack n)
    (d : F ⟶ (Over.forget S).op.toPseudofunctor.comp (markedCurveStack n))
    (e : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft a ≅ d)
    {D : Type*} [Category* D] (I : D ⥤ (sliceExtension F).CoGrothendieck)
    {B : D → Scheme.{0}} (C : ∀ x, PointedPrestableFamily (B x) n)
    (u : ∀ {x y : D}, (x ⟶ y) → ((C x).total ⟶ (C y).total))
    (b : ∀ x, B x ⟶ ((sliceExtensionTotalComparison F).obj (I.obj x)).base.left)
    (b' : ∀ x, B x ⟶ (I.obj x).base)
    (hb : ∀ x, b x ≫ eqToHom (I.obj x).fiber.2 = b' x) :
    let J := I ⋙ sliceExtensionTotalComparison F ⋙ map d
    let v := fun x => (⟨(J.obj x).base.left, (J.obj x).fiber⟩ : (markedCurveStack n).CoGrothendieck)
    let w := fun {x y} (f : x ⟶ y) => Pseudofunctor.CoGrothendieck.Hom.mk
      (X := v x) (Y := v y) (J.map f).base.left (J.map f).fiber
    let M (x : D) := MarkedCurveSections.familyOf (T := (v x).base) (v x).fiber
    (∃ e : ∀ x, yoneda.obj (C x).total ≅ (M x).space.left.obj,
      (∀ x, (e x).hom ≫ (M x).space.hom.hom = yoneda.map ((C x).toBase ≫ b x)) ∧
      (∀ x i, yoneda.map ((C x).marking i) ≫ (e x).hom =
        yoneda.map (b x) ≫ ((M x).marking i).hom) ∧
      ∀ {x y} (f : x ⟶ y), yoneda.map (u f) ≫ (e y).hom =
        (e x).hom ≫ Stack.markedCurveTotalMap (w f)) →
    VerticalCurveModel (I ⋙ map a) C u b' := by
  intro J v w M h
  obtain ⟨α, hα, hn⟩ := contact_slice_forget_iso hi a d e
  refine verticalModelAlongIso (I ⋙ map a) v w (fun x => α (I.obj x))
    (fun g => hn (I.map g)) C u b b' ?_ h
  intro x
  rw [hα]
  exact hb x

end HodgeAtoms
