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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardGeometricPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointBaseLaw
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarUnitMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility.api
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

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardGeometricScalars {Base : Scheme.{0}}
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
    dual = Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map (toFlat.map d).op) →
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dual
    let K := abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    let Z := conormalTranslationQuotient d
    let real := flatSlice_vectorModuleRealization F site q
    let W := Z.X.toSchPseudofunctor.CoGrothendieck
    ∀ (G : Z.X.toSchPseudofunctor.CoGrothendieck ≌ K.CoGrothendieck)
      (g : conormalQuotientPointModel d ad (normalSheafChartTests F q sameScheme) G.functor)
      (D : (schemeStack U).toSchPseudofunctor.CoGrothendieck ⥤ Over q)
      (κ : D ⋙ Over.forget q ⋙ B ≅ Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor)
      (β : ∀ x : W, (G.functor.obj x).base ≅ D.obj ((map Z.toBase).obj x))
      (r : ∀ x : W, Γ(x.base, ⊤) → O.obj.obj (op (G.functor.obj x).base.left))
      (R : Over q ⥤ K.CoGrothendieck),
      let M := (moduleQuotient_linearPicard Oq dual.hom).choose
      IsPicardUnitSection M R →
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      (∃ f, isChartFlatDualPointIdentification F site q sameScheme H f ∧
        ∀ V x, HEq (f V x) (g.groupPoints.hom.app (op V) (ULift.up x))) →
      (∃ f, isChartFlatDualPointIdentification F site q sameScheme E f ∧
        ∀ V x, HEq (f V x) (g.conePoints.hom.app (op V) (ULift.up x))) →
      ∀ (v : ∀ x : W, (G.functor.obj x).base.left ⟶ q)
        (r₀ : ∀ x : W, B.obj (G.functor.obj x).base.left ⟶ x.base),
        (∀ x, v x = (G.functor.obj x).base.hom) →
        (∀ x, r₀ x = (g.base.inv.app x).left ≫ eqToHom x.fiber.2) →
        (∀ x : W, B.map (β x).hom.left ≫ κ.hom.app ((map Z.toBase).obj x) = r₀ x) →
        (∀ (x : W) (s : Γ(x.base, ⊤)),
          (real.choose.hom.app (op (Over.mk (v x))) (r x s)).down = (r₀ x).appTop s) →
      ChartForwardScalarSource (X := schemeStack U) (Y := schemeStack U) (W := Z.X) (P := K)
        (quotientScalarAction ground d hg) M D (𝟙 (schemeStack U).toSchPseudofunctor) R
        G.functor β r := by
  intro O J B Oq Flq toFlat dual hd ad K Z real W G g D κ β r R M hR h₁ h₂ v r₀ hv hr₀ hβ hr
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  let : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  have hc : QuotientLinearScalarCompatibility Oq dual.hom M := by
    rw [show M = _ from (moduleQuotient_linearPicard Oq dual.hom).choose_spec.1]
    exact quotientPicardLinear_compatibility Oq dual.hom
  refine (exists_quotientScalarWitness Oq dual.hom M hc).elim fun l hl => ?_
  have h := chartForwardGeometricPoint F site ground q sameScheme d hg dual hd G g l r
    h₁ h₂ v r₀ hv hr₀ hr
  let a := fun z t => (h z t).choose
  have ha := fun z t => (h z t).choose_spec
  have hp := fun x => (hβ x).trans (hr₀ x)
  have laws := quotientScalarModel_laws ground d hg
  have hbase := chartForwardPointBaseLaw F site ground q sameScheme d hg dual G g D κ β r hp
    a (fun z t => (ha z t).1)
  have hunit := chartForwardScalarUnitMul F site ground q sameScheme d hg dual G g l hl laws
    r v r₀ hv hr₀ hr a ha
  refine (chartForwardScalarDescent F site ground q sameScheme d hg dual G g l hl laws
    D κ β r R hR hp v r₀ hv hr₀ hr a ha).elim fun d₀ h0 => h0.elim fun δ hδ => ?_
  exact ⟨a, d₀, δ, hbase, hδ.1, hδ.2.1, hδ.2.2, hunit⟩

end CotangentLocal
end HodgeAtoms.Stack
