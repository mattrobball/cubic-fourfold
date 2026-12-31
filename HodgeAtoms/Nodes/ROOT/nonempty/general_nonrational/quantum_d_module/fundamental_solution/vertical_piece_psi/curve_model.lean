module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.bundle
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A presentation of the curve classifier on a diagram by marked scheme families,
including the maps on total spaces for every arrow. -/
def VerticalCurveModel {D : Type*} [Category* D] {n : ℕ}
    (A : D ⥤ (markedCurveStack.{0} n).CoGrothendieck)
    {B : D → Scheme.{0}} (C : ∀ x, PointedPrestableFamily (B x) n)
    (u : ∀ {x y : D}, (x ⟶ y) → ((C x).total ⟶ (C y).total))
    (b : ∀ x, B x ⟶ (A.obj x).base) : Prop :=
  let M (x : D) := MarkedCurveSections.familyOf (T := (A.obj x).base) (A.obj x).fiber
  ∃ e : ∀ x, yoneda.obj (C x).total ≅ (M x).space.left.obj,
    (∀ x, (e x).hom ≫ (M x).space.hom.hom = yoneda.map ((C x).toBase ≫ b x)) ∧
    (∀ x i, yoneda.map ((C x).marking i) ≫ (e x).hom =
      yoneda.map (b x) ≫ ((M x).marking i).hom) ∧
    ∀ {x y} (f : x ⟶ y), yoneda.map (u f) ≫ (e y).hom =
      (e x).hom ≫ Stack.markedCurveTotalMap (A.map f)

/-- Two classifiers of the same diagram over the same test schemes agree vertically. -/
theorem verticalCurveModel_iso {D : Type*} [Category* D] {n : ℕ}
    {M : SchPseudofunctor.{0}} (J : D ⥤ M.CoGrothendieck)
    (F G : M ⟶ markedCurveStack n)
    {B : D → Scheme.{0}} (C : ∀ x, PointedPrestableFamily (B x) n)
    (u : ∀ {x y : D}, (x ⟶ y) → ((C x).total ⟶ (C y).total))
    (b : ∀ x, B x ⟶ (J.obj x).base) (hb : ∀ x, IsIso (b x))
    (ha : VerticalCurveModel (J ⋙ Pseudofunctor.CoGrothendieck.map F) C u b)
    (ha' : VerticalCurveModel (J ⋙ Pseudofunctor.CoGrothendieck.map G) C u b) :
    ∃ e : J ⋙ Pseudofunctor.CoGrothendieck.map F ≅ J ⋙ Pseudofunctor.CoGrothendieck.map G,
      ∀ x, (e.hom.app x).base = 𝟙 (J.obj x).base := by
  let A := J ⋙ Pseudofunctor.CoGrothendieck.map F
  let A' := J ⋙ Pseudofunctor.CoGrothendieck.map G
  obtain ⟨e, h, hm, hn⟩ := ha
  obtain ⟨e', h', hm', hn'⟩ := ha'
  have comp (x : D) : ∃ i : A.obj x ≅ A'.obj x, i.hom.base = 𝟙 (J.obj x).base ∧
      Stack.markedCurveTotalMap i.hom = (e x).inv ≫ (e' x).hom := by
    refine exists_iso_of_markedCurve_total_iso (x := A.obj x) (y := A'.obj x) rfl
      ((e x).symm ≪≫ e' x) ?_ ?_
    · apply (cancel_epi (e x).hom).mp
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
        eqToHom_refl]
      exact (h' x).trans (h x).symm
    · intro i
      haveI := hb x
      apply (cancel_epi (yoneda.map (b x))).mp
      simp only [Iso.trans_hom, Iso.symm_hom, eqToHom_refl]
      rw [← Category.assoc, ← hm x i, Category.assoc, Iso.hom_inv_id_assoc, hm']
      erw [yoneda.map_id, Category.id_comp]
  choose i hi hi' using comp
  refine ⟨NatIso.ofComponents i ?_, hi⟩
  intro x y f
  apply Stack.markedCurveTotalMap_ext
  · change (J.map f).base ≫ (i y).hom.base = (i x).hom.base ≫ (J.map f).base
    rw [hi, hi]
    exact (Category.comp_id (J.map f).base).trans (Category.id_comp (J.map f).base).symm
  · rw [Stack.markedCurveTotalMap_comp, Stack.markedCurveTotalMap_comp, hi', hi']
    apply (cancel_epi (e x).hom).mp
    rw [← Category.assoc, ← hn f, Category.assoc, Iso.hom_inv_id_assoc, hn' f,
      Category.assoc, Iso.hom_inv_id_assoc]

end HodgeAtoms
