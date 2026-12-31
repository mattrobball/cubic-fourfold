module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.translation_comp

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- Fibre translation arrows compose: the arrow for `h * g` is the composite of the arrow for `g`
and the arrow for `h`. -/
theorem trivialQuotientFibreTranslation_comp {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    {C : Over U} (e : C ⟶ P) (T : Over U) (x y z : T ⟶ C)
    (g h : T ⟶ G)
    (hg : y ≫ e = lift g (x ≫ e) ≫ γ[G, P])
    (hh : z ≫ e = lift h (y ≫ e) ≫ γ[G, P])
    (he : z ≫ e = lift (h * g) (x ≫ e) ≫ γ[G, P]) :
    trivialQuotientFibreTranslation G P e T x z (h * g) he =
      trivialQuotientFibreTranslation G P e T x y g hg ≫
        trivialQuotientFibreTranslation G P e T y z h hh := by
  let Q := quotientSlice G P
  let F := inclFibre (F := Q) T.left T.hom
  let Cx := trivialQuotientFibreCoordinates G P e x
  let Cy := trivialQuotientFibreCoordinates G P e y
  let Cz := trivialQuotientFibreCoordinates G P e z
  let Tg := trivialQuotientStackObjAtTranslationIso G P T g (y ≫ e) (x ≫ e) hg
  let Th := trivialQuotientStackObjAtTranslationIso G P T h (z ≫ e) (y ≫ e) hh
  let Tgh := trivialQuotientStackObjAtTranslationIso G P T (h * g) (z ≫ e) (x ≫ e) he
  have hcomp : Th.hom ≫ Tg.hom = Tgh.hom :=
    trivialQuotientStackObjAtTranslation_comp G P T h g (z ≫ e) (y ≫ e) (x ≫ e) hh hg he
  have htrans : Th.trans Tg = Tgh := by
    apply Iso.ext
    simpa only [Iso.trans_hom] using hcomp
  have hinv : Tg.inv ≫ Th.inv = Tgh.inv := by
    calc Tg.inv ≫ Th.inv = (Th.trans Tg).inv := (Iso.trans_inv Th Tg).symm
      _ = Tgh.inv := by rw [htrans]
  have hmap : F.map (Tg.inv ≫ Th.inv) = F.map Tgh.inv := congrArg F.map hinv
  have hmapcomp : F.map (Tg.inv ≫ Th.inv) = F.map Tg.inv ≫ F.map Th.inv :=
    F.map_comp _ _
  dsimp only [trivialQuotientFibreTranslation]
  change Cx.inv ≫ F.map Tgh.inv ≫ Cz.hom =
    (Cx.inv ≫ F.map Tg.inv ≫ Cy.hom) ≫ (Cy.inv ≫ F.map Th.inv ≫ Cz.hom)
  rw [← hmap, hmapcomp]
  let a := Cx.inv
  let p := F.map Tg.inv
  let q := F.map Th.inv
  let r := Cz.hom
  change a ≫ ((p ≫ q) ≫ r) = (a ≫ (p ≫ Cy.hom)) ≫ (Cy.inv ≫ (q ≫ r))
  rw [Category.assoc p q r]
  symm
  rw [← Category.assoc a p Cy.hom]
  rw [Category.assoc (a ≫ p) Cy.hom (Cy.inv ≫ (q ≫ r))]
  rw [Iso.hom_inv_id_assoc Cy (q ≫ r)]
  rw [Category.assoc a p (q ≫ r)]

end HodgeAtoms.Stack
