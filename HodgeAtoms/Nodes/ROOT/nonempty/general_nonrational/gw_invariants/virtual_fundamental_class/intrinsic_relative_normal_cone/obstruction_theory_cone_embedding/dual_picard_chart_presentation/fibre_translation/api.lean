module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_coordinates
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_pull_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.mapcomp_coordinates

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u

private theorem coordinates_conjugate {C D : Type*} [Category* C] [Category* D]
    (I : C ⥤ D) {x y x' y' : C} {a b a' b' : D}
    (i : x ≅ x') (j : y ≅ y') (l : I.obj x' ≅ a) (r : I.obj y' ≅ b)
    (s : a ≅ a') (t : b ≅ b') (g : x ⟶ y) :
    (I.mapIso i ≪≫ l ≪≫ s).inv ≫ I.map g ≫ (I.mapIso j ≪≫ r ≪≫ t).hom =
      s.inv ≫ (l.inv ≫ I.map (i.inv ≫ g ≫ j.hom) ≫ r.hom) ≫ t.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]

/-- Include a slice arrow between direct pullbacks and express both endpoints
as iterated pullbacks through the coordinate map. -/
noncomputable def sliceCoordinateArrow {U : Scheme.{u}}
    (Q : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {P C T : Over U} (e : C ⟶ P) (x y : T ⟶ C)
    (M : Q.obj ⟨op P⟩)
    (v : (Q.map (x ≫ e).op.toLoc).toFunctor.obj M ⟶
      (Q.map (y ≫ e).op.toLoc).toFunctor.obj M) :
    let X := sliceExtension Q
    let ξ := SliceExtension.mk (F := Q) P.hom M
    let pt := (X.map e.left.op.toLoc).toFunctor.obj ξ
    (X.map x.left.op.toLoc).toFunctor.obj pt ⟶ (X.map y.left.op.toLoc).toFunctor.obj pt := by
  intro X ξ pt
  exact
      (X.mapComp e.left.op.toLoc x.left.op.toLoc).inv.toNatTrans.app ξ ≫
        lam (F := Q) (x₁ := M) (x₂ := M) (x ≫ e) (y ≫ e) v ≫
        (X.mapComp e.left.op.toLoc y.left.op.toLoc).hom.toNatTrans.app ξ

private noncomputable def fibreCoordinates {U : Scheme.{u}}
    (Q : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {P C T : Over U} (e : C ⟶ P) (x : T ⟶ C)
    (M : Q.obj ⟨op P⟩) {a : Q.obj ⟨op T⟩}
    (i : a ≅ (Q.map (x ≫ e).op.toLoc).toFunctor.obj M) :
    let X := sliceExtension Q
    let ξ := SliceExtension.mk (F := Q) P.hom M
    (inclFibre (F := Q) T.left T.hom).obj a ≅
      (X.map x.left.op.toLoc).toFunctor.obj ((X.map e.left.op.toLoc).toFunctor.obj ξ) := by
  intro X ξ
  exact (inclFibre (F := Q) T.left T.hom).mapIso i ≪≫ isoP (F := Q) (x ≫ e) M ≪≫
    (Cat.Hom.toNatIso (X.mapComp e.left.op.toLoc x.left.op.toLoc)).app ξ

private theorem trivialQuotientFibreCoordinates_eq {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    {C T : Over U} (e : C ⟶ P) (x : T ⟶ C) :
    trivialQuotientFibreCoordinates G P e x =
      fibreCoordinates (quotientSlice G P) e x (trivialQuotientStackObj G P)
        (a := trivialQuotientStackObjAt G P T (x ≫ e))
        (trivialQuotientStackObjAtIsoPullback G P T (x ≫ e)) := by
  unfold fibreCoordinates
  erw [isoP_eq]
  rfl

private theorem lam_coordinates_conjugate {U : Scheme.{u}}
    (Q : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {P C T : Over U} (e : C ⟶ P) (x y : T ⟶ C)
    (M : Q.obj ⟨op P⟩) {a b : Q.obj ⟨op T⟩}
    (i : a ≅ (Q.map (x ≫ e).op.toLoc).toFunctor.obj M)
    (j : b ≅ (Q.map (y ≫ e).op.toLoc).toFunctor.obj M)
    (t : a ⟶ b) :
    let X := sliceExtension Q
    let ξ := SliceExtension.mk (F := Q) P.hom M
    let I := inclFibre (F := Q) T.left T.hom
    ∀ (l : I.obj a ≅ (X.map x.left.op.toLoc).toFunctor.obj
        ((X.map e.left.op.toLoc).toFunctor.obj ξ))
      (r : I.obj b ≅ (X.map y.left.op.toLoc).toFunctor.obj
        ((X.map e.left.op.toLoc).toFunctor.obj ξ)),
      l = fibreCoordinates Q e x M i → r = fibreCoordinates Q e y M j →
      l.inv ≫ I.map t ≫ r.hom = sliceCoordinateArrow Q e x y M (i.inv ≫ t ≫ j.hom) := by
  intro X ξ I l r hl hr
  subst l r
  let L := (Cat.Hom.toNatIso (X.mapComp e.left.op.toLoc x.left.op.toLoc)).app ξ
  let R := (Cat.Hom.toNatIso (X.mapComp e.left.op.toLoc y.left.op.toLoc)).app ξ
  exact coordinates_conjugate I i j (isoP (F := Q) (x ≫ e) M)
    (isoP (F := Q) (y ≫ e) M) L R t

/-- Translation in the absolute fibre is the included slice arrow conjugated
by the composition comparisons of the coordinate map. -/
theorem trivialQuotientFibreTranslation_formula {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    {C : Over U} (e : C ⟶ P) (T : Over U) (x y : T ⟶ C)
    (g : T ⟶ G) (hg : y ≫ e = lift g (x ≫ e) ≫ γ[G, P]) :
    let Q := quotientSlice G P
    let M : Q.obj ⟨op P⟩ := trivialQuotientStackObj G P
    trivialQuotientFibreTranslation G P e T x y g hg =
      sliceCoordinateArrow Q e x y M
        ((trivialQuotientStackObjAtIsoPullback G P T (x ≫ e)).inv ≫
          (trivialQuotientStackObjAtTranslationIso G P T g (y ≫ e) (x ≫ e) hg).inv ≫
          (trivialQuotientStackObjAtIsoPullback G P T (y ≫ e)).hom) := by
  intro Q M
  exact lam_coordinates_conjugate Q e x y M (a := trivialQuotientStackObjAt G P T (x ≫ e))
    (b := trivialQuotientStackObjAt G P T (y ≫ e))
    (trivialQuotientStackObjAtIsoPullback G P T (x ≫ e))
    (trivialQuotientStackObjAtIsoPullback G P T (y ≫ e))
    (trivialQuotientStackObjAtTranslationIso G P T g (y ≫ e) (x ≫ e) hg).inv
    (trivialQuotientFibreCoordinates G P e x) (trivialQuotientFibreCoordinates G P e y)
    (trivialQuotientFibreCoordinates_eq G P e x) (trivialQuotientFibreCoordinates_eq G P e y)

/-- An arrow in absolute coordinates restricts to the arrow of the
restricted slice morphism in the new coordinates. -/
theorem sliceCoordinateArrow_pullHom {U : Scheme.{u}}
    (Q : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {P C T R : Over U} (e : C ⟶ P) (x y : T ⟶ C)
    (M : Q.obj ⟨op P⟩)
    (v : (Q.map (x ≫ e).op.toLoc).toFunctor.obj M ⟶
      (Q.map (y ≫ e).op.toLoc).toFunctor.obj M)
    (f : R ⟶ T) (x' y' : R ⟶ C) (hx : f ≫ x = x') (hy : f ≫ y = y') :
    let X := sliceExtension Q
    let ξ := SliceExtension.mk (F := Q) P.hom M
    let pt := (X.map e.left.op.toLoc).toFunctor.obj ξ
    pullHom (F := X) (M₁ := pt) (M₂ := pt) (f₁ := x.left) (f₂ := y.left)
      (sliceCoordinateArrow Q e x y M v) f.left x'.left y'.left
      (congrArg (fun t : R ⟶ C => t.left) hx) (congrArg (fun t : R ⟶ C => t.left) hy) =
    sliceCoordinateArrow Q e x' y' M
      (pullHom (F := Q) (M₁ := M) (M₂ := M) (f₁ := x ≫ e) (f₂ := y ≫ e) v f
        (x' ≫ e) (y' ≫ e) (by rw [← hx, Category.assoc]) (by rw [← hy, Category.assoc])) := by
  intro X ξ pt
  have h₁ := congrArg (fun t : R ⟶ C => t.left) hx
  have h₂ := congrArg (fun t : R ⟶ C => t.left) hy
  have h := lamG_pullHom (F := Q) (x₁ := M) (x₂ := M) (x ≫ e) (y ≫ e) v f
    (x' ≫ e) (y' ≫ e) (by rw [← hx, Category.assoc]) (by rw [← hy, Category.assoc])
  refine (pullHom_mapComp_coordinates X e.left ξ x.left y.left
    (lam (F := Q) (x₁ := M) (x₂ := M) (x ≫ e) (y ≫ e) v)
    f.left x'.left y'.left h₁ h₂).trans ?_
  exact congrArg (fun m => (X.mapComp e.left.op.toLoc x'.left.op.toLoc).inv.toNatTrans.app ξ ≫
    m ≫ (X.mapComp e.left.op.toLoc y'.left.op.toLoc).hom.toNatTrans.app ξ) h.symm

end HodgeAtoms.Stack
