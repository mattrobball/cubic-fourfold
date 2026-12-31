module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSliceLinearSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardGeometricScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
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
theorem chartForwardSliceComparison {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    (trunc : Arrow (SheafOfModules.{1} (ringCatSheaf site.structureSheafAsSmall.{0,1,1}))) :
    let X := (StackOver.ofSlice F hF hStk).X
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := site.structureSheafAsSmall.{0,1,1}
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let P := abelianQuotientStack J t.left t.right t.hom
    let e := cotangentBigFlatSiteEquivalence F
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let b := (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse) ⋙ e.functor
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    let j : b ≅ C := Functor.isoWhiskerLeft C e.counitIso
    let θ := Functor.isoWhiskerRight j B ≪≫ sliceExtensionTotalComparisonProjection F
    let M := (moduleQuotient_linearPicard O trunc.hom).choose
    ∀ R' : AsSmall.{1} F.CoGrothendieck ⥤ P.CoGrothendieck, IsPicardUnitSection M R' →
    ∀ {U : Scheme.{0}} (ground : U ⟶ Base)
      (u : StackInGroupoids.Hom (schemeStack U) X)
      {E H : QuasicoherentSheaf U} (d : E ⟶ H)
      (hg : Scheme.Modules.isFiniteLocallyFree U H.obj),
    let idU : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let w := (map u).obj idU
    let q := C.obj w
    let sameScheme : (AsSmall.down.obj q).base.left = U := w.fiber.2
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    let toFlat : QuasicoherentSheaf U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map (toFlat.map d).op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dual
    let K := abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    let Z := conormalTranslationQuotient d
    let real := flatSlice_vectorModuleRealization F site q
    let W := Z.X.toSchPseudofunctor.CoGrothendieck
    ∀ (G : Z.X.toSchPseudofunctor.CoGrothendieck ≌ K.CoGrothendieck)
      (g : conormalQuotientPointModel d ad (normalSheafChartTests F q sameScheme) G.functor)
      (c : K ⟶ (Over.forget q).op.toPseudofunctor.comp P),
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      isChartFlatDualPointIdentification F site q sameScheme H
        (fun V x => g.groupPoints.hom.app (op V) (ULift.up x)) →
      isChartFlatDualPointIdentification F site q sameScheme E
        (fun V x => g.conePoints.hom.app (op V) (ULift.up x)) →
      IsLinearQuotientSlice O q trunc dual c →
      let V := G.functor ⋙ map c ⋙ sliceTotalComparison P q
      let V' := V ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q
      ∀ (v : ∀ x : W, (V'.obj x).base ⟶ q)
        (r₀ : ∀ x : W, B.obj (V'.obj x).base ⟶ x.base),
        (∀ x, v x = (G.functor.obj x).base.hom) →
        (∀ x, r₀ x = (g.base.inv.app x).left ≫ eqToHom x.fiber.2) →
      (∀ (β : ∀ x : W, (V'.obj x).base ≅ b.obj ((map u).obj ((map Z.toBase).obj x)))
        (r : ∀ x : W, Γ(x.base, ⊤) → O.obj.obj (op (V'.obj x).base)),
        (∀ (x : W) (f : (map Z.toBase).obj x ⟶ idU),
          (β x).hom ≫ b.map ((map u).map f) ≫ j.hom.app w = v x) →
        (∀ x : W, B.map (β x).hom ≫ θ.hom.app ((map u).obj ((map Z.toBase).obj x)) = r₀ x) →
        (∀ (x : W) (t : Γ(x.base, ⊤)),
          (real.choose.hom.app (op (Over.mk (v x))) (r x t)).down = (r₀ x).appTop t) →
        ChartForwardScalarSource (X := X) (W := Z.X) (Y := schemeStack U) (P := P)
          (quotientScalarAction ground d hg) M b u R' V' β r) := by
  intro X O t J P e C b B j θ M R' hR' U ground u E H d hg idU w q sameScheme
    Oq Flq toFlat dual ad K Z real W G g c hg₁ hg₂ hc V V' v r₀ hv hv₀ β r hb hκ hr
  let : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have hgeom := @chartForwardGeometricScalars Base F (fun T => hF (op T)) site U ground q sameScheme E H d hg dual rfl
  have hg' := hgeom G g
  have hc' := chartForwardSliceLinear O q trunc dual c hc
  refine chartForwardSliceLinearSource (X := X) (Y := schemeStack U) (W := Z.X)
    (Base := Base) (C := AsSmall.{1} F.CoGrothendieck) (J := J) (O := O) (P := P)
    (ρ := Z.toBase) (pY := schemeStackMap ground) (K := K) (quotientScalarAction ground d hg) M q
    (moduleQuotient_linearPicard Oq dual.hom).choose c G.functor r u b β B ?_ idU
    (nonempty_isTerminal_schemeStack_id U).some (j.hom.app w) ?_ R' hR'
    hc' ?_
  · exact θ
  · exact fun x f => (hb x f).trans (hv x)
  intro D κ β' R hR hβ
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  let : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  refine hg' D κ β' r R hR ?_ ?_ v r₀ hv hv₀ (fun x => (hβ x).trans (hκ x)) hr
  · exact ⟨_, hg₁, fun _ _ => HEq.rfl⟩
  · exact ⟨_, hg₂, fun _ _ => HEq.rfl⟩

end CotangentLocal
end HodgeAtoms.Stack
