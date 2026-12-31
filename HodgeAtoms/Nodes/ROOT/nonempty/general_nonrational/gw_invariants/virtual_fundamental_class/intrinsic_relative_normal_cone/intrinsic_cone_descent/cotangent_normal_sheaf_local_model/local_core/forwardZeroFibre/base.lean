module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

open HodgeAtoms.Cones
open TauCeti.Stack.twoFiberProduct (fst snd)
namespace HodgeAtoms.Stack
namespace CotangentLocal

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartZeroSectionBase {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) {U : Scheme.{0}} (ground : U ⟶ Base)
    (q : AsSmall.{1} F.CoGrothendieck) (sameScheme : (AsSmall.down.obj q).base.left = U)
    {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    (hg : Scheme.Modules.isFiniteLocallyFree U H.obj) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    let toFlat : QuasicoherentSheaf U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    ∀ dual : Arrow Flq,
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dual
    let K := abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    let Z := conormalTranslationQuotient d
    let real := flatSlice_vectorModuleRealization F site q
    let W := Z.X.toSchPseudofunctor.CoGrothendieck
    ∀ (G : Z.X.toSchPseudofunctor.CoGrothendieck ≌ K.CoGrothendieck)
      (g : conormalQuotientPointModel d ad (normalSheafChartTests F q sameScheme) G.functor),
    let M := (moduleQuotient_linearPicard Oq dual.hom).choose
    let A := quotientScalarAction ground d hg
    let sm := quotientScalarModel ground d hg
    let u : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := 𝟙 _
    let tests := normalSheafChartTests F q sameScheme
    ∀ (D : (schemeStack U).toSchPseudofunctor.CoGrothendieck ⥤ Over q)
      (κ : D ⋙ Over.forget q ⋙ B ≅ Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor)
      (β : ∀ x : W, (G.functor.obj x).base ≅ D.obj ((map Z.toBase).obj x)),
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
        ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
      (∀ x : W, B.map (β x).hom.left ≫ κ.hom.app ((map Z.toBase).obj x) =
        (g.base.inv.app x).left ≫ eqToHom x.fiber.2) →
    let Q := conormalQuotientTotal d
    let p := map Z.toBase
    let S := map A.zeroSection
    ∀ (a : ∀ x, (Q.obj x).base ⟶ (Q.obj (S.obj (p.obj x))).base),
      (∀ x, (a x).left = eqToHom (x.fiber.2.trans (S.obj (p.obj x)).fiber.2.symm)) →
      ∀ x y, p.obj x = p.obj y →
        HEq (tests.map (β x).inv ≫ g.base.inv.app x ≫ a x)
          (tests.map (β y).inv ≫ g.base.inv.app y ≫ a y) := by
  intro O J B Oq Flq toFlat dual ad K Z real W G g M A sm u tests D κ β hβ Q p S a ha
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  have hAff : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  let k (x : W) := tests.map (β x).inv ≫ g.base.inv.app x ≫ a x
  let l (w : (schemeStack U).toSchPseudofunctor.CoGrothendieck) :
      (tests.obj (D.obj w)).left ⟶ (Q.obj (S.obj w)).base.left :=
    κ.hom.app w ≫ eqToHom (S.obj w).fiber.2.symm
  have hl (x : W) : (k x).left = l (p.obj x) := by
    change B.map (β x).inv.left ≫ (g.base.inv.app x).left ≫ (a x).left =
      κ.hom.app (p.obj x) ≫ eqToHom (S.obj (p.obj x)).fiber.2.symm
    have he := hβ x
    rw [ha, ← eqToHom_trans x.fiber.2 (S.obj (p.obj x)).fiber.2.symm,
      ← Category.assoc (g.base.inv.app x).left, ← he]
    erw [Category.assoc (B.map (β x).hom.left), ← Category.assoc, ← B.map_comp,
      ← Over.comp_left, Iso.inv_hom_id, Over.id_left, B.map_id, Category.id_comp]
  have aux {w w' : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (e : w = w')
      (b : tests.obj (D.obj w) ⟶ (Q.obj (S.obj w)).base)
      (b' : tests.obj (D.obj w') ⟶ (Q.obj (S.obj w')).base)
      (h : b.left = l w) (h' : b'.left = l w') : HEq b b' := by
    subst w'
    exact heq_of_eq (Over.OverMorphism.ext (h.trans h'.symm))
  exact fun x y e => aux e (k x) (k y) (hl x) (hl y)

end CotangentLocal
end HodgeAtoms.Stack
