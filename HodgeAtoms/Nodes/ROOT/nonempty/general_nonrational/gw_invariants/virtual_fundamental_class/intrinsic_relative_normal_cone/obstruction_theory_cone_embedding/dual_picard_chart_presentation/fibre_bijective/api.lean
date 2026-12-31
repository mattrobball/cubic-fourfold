module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.translation_bijective
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- For a smooth group scheme `G` over `U` acting on `P`, a coordinate morphism
`e : C ⟶ P`, test morphisms `x y : T ⟶ C`, and translations `g : T ⟶ G`
satisfying `y ≫ e = lift g (x ≫ e) ≫ γ[G, P]`, the induced arrow from the
`x`-coordinate fibre to the `y`-coordinate fibre is a bijection. -/
theorem trivialQuotientFibreTranslation_bijective {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    {C : Over U} (e : C ⟶ P) (T : Over U) (x y : T ⟶ C) :
    Function.Bijective
      (fun g : {g : T ⟶ G // y ≫ e = lift g (x ≫ e) ≫ γ[G, P]} =>
        trivialQuotientFibreTranslation G P e T x y g.val g.property) := by
  let Q := quotientSlice G P
  let X := sliceExtension Q
  let ξ := SliceExtension.mk (F := Q) P.hom (trivialQuotientStackObj G P)
  let pt := (X.map e.left.op.toLoc).toFunctor.obj ξ
  let qx := trivialQuotientStackObjAt G P T (x ≫ e)
  let qy := trivialQuotientStackObjAt G P T (y ≫ e)
  let αx : (inclFibre (F := Q) T.left T.hom).obj qx ≅
      (X.map x.left.op.toLoc).toFunctor.obj pt :=
    trivialQuotientFibreCoordinates G P e x
  let αy : (inclFibre (F := Q) T.left T.hom).obj qy ≅
      (X.map y.left.op.toLoc).toFunctor.obj pt :=
    trivialQuotientFibreCoordinates G P e y
  have h1 : Function.Bijective
      (fun g : {g : T ⟶ G // y ≫ e = lift g (x ≫ e) ≫ γ[G, P]} =>
        (trivialQuotientStackObjAtTranslationIso G P T g.1 (y ≫ e) (x ≫ e) g.2).hom) :=
    trivialQuotientStackObjAtTranslation_bijective G P T (y ≫ e) (x ≫ e)
  have hinv : ∀ e' : qy ≅ qx, (Groupoid.inv e'.hom : qx ⟶ qy) = e'.inv := by
    intro e'
    calc
      Groupoid.inv e'.hom = 𝟙 qx ≫ Groupoid.inv e'.hom := (Category.id_comp _).symm
      _ = (e'.inv ≫ e'.hom) ≫ Groupoid.inv e'.hom := by rw [e'.inv_hom_id]
      _ = e'.inv ≫ (e'.hom ≫ Groupoid.inv e'.hom) := Category.assoc _ _ _
      _ = e'.inv ≫ 𝟙 qy := by rw [Groupoid.comp_inv]
      _ = e'.inv := Category.comp_id _
  have h2 : Function.Bijective
      (fun f : qy ⟶ qx => (Groupoid.inv f : qx ⟶ qy)) := by
    constructor
    · intro f₁ f₂ h
      have h' := congrArg (fun k : qx ⟶ qy => (Groupoid.inv k : qy ⟶ qx)) h
      simpa only [Groupoid.inv_eq_inv, IsIso.inv_inv] using h'
    · intro f
      exact ⟨Groupoid.inv f, by simp only [Groupoid.inv_eq_inv, IsIso.inv_inv]⟩
  have h3 : Function.Bijective
      (fun f : qx ⟶ qy => (inclFibre (F := Q) T.left T.hom).map f) :=
    ⟨fun _ _ h => (inclFibre_faithful (F := Q) T.left T.hom).map_injective h,
     fun f => (inclFibre_full (F := Q) T.left T.hom).map_surjective f⟩
  have h4 : Function.Bijective
      (fun f : (inclFibre (F := Q) T.left T.hom).obj qx ⟶
          (inclFibre (F := Q) T.left T.hom).obj qy =>
        (Iso.homCongr αx αy) f) :=
    (Iso.homCongr αx αy).bijective
  have hComp : Function.Bijective
      (fun g : {g : T ⟶ G // y ≫ e = lift g (x ≫ e) ≫ γ[G, P]} =>
        (Iso.homCongr αx αy)
          ((inclFibre (F := Q) T.left T.hom).map
            (Groupoid.inv
              (trivialQuotientStackObjAtTranslationIso G P T g.1 (y ≫ e) (x ≫ e) g.2).hom))) :=
    h4.comp (h3.comp (h2.comp h1))
  have hEq :
      (fun g : {g : T ⟶ G // y ≫ e = lift g (x ≫ e) ≫ γ[G, P]} =>
        trivialQuotientFibreTranslation G P e T x y g.val g.property) =
      (fun g : {g : T ⟶ G // y ≫ e = lift g (x ≫ e) ≫ γ[G, P]} =>
        (Iso.homCongr αx αy)
          ((inclFibre (F := Q) T.left T.hom).map
            (Groupoid.inv
              (trivialQuotientStackObjAtTranslationIso G P T g.1 (y ≫ e) (x ≫ e) g.2).hom))) := by
    funext g
    dsimp only [αx, αy, qx, qy]
    simp only [trivialQuotientFibreTranslation, hinv]
    rfl
  rw [hEq]
  exact hComp

end HodgeAtoms.Stack
