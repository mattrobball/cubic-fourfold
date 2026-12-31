module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSliceComparison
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
theorem chartForwardPresentationData {Base : Scheme.{0}}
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
    let Z := conormalTranslationQuotient d
    let ρ := Z.toBase
    ∀ (N : StackInGroupoids.{0}) (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (φ : StackInGroupoids.Hom Z.X (twoFibreProductStack π u))
      (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck),
      ChartForwardLinearModel F hF hStk site trunc π u d φ n →
    let idU : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let w := (map u).obj idU
    let W := Z.X.toSchPseudofunctor.CoGrothendieck
    let real := flatSlice_vectorModuleRealization F site (C.obj w)
    let L := map (fst.{1,0} π u)
    let R := map (snd.{1,0} π u)
    ∃ (V : W ⥤ P.CoGrothendieck)
      (v : ∀ x : W, (V.obj x).base ⟶ C.obj w)
      (r₀ : ∀ x : W, B.obj (V.obj x).base ⟶ x.base)
      (hh : (n) ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ b)
      (α : map φ ⋙ L ⋙ n ≅ V),
      (∀ x, let y := (map φ).obj x
        (∀ f : R.obj y ⟶ idU, (α.hom.app x).base ≫ v x =
          (eqToIso hh).hom.app (L.obj y) ≫ b.map
            ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫
              (map u).map f) ≫ j.hom.app w) ∧
        B.map (α.inv.app x).base ≫ B.map ((eqToIso hh).hom.app (L.obj y)) ≫
          θ.hom.app ((map π).obj (L.obj y)) = r₀ x) ∧
      (∀ (β : ∀ x : W, (V.obj x).base ≅ b.obj ((map u).obj ((map ρ).obj x)))
        (r : ∀ x : W, Γ(x.base, ⊤) → O.obj.obj (op (V.obj x).base)),
        (∀ (x : W) (f : (map ρ).obj x ⟶ idU),
          (β x).hom ≫ b.map ((map u).map f) ≫ j.hom.app w = v x) →
        (∀ x : W, B.map (β x).hom ≫ θ.hom.app ((map u).obj ((map ρ).obj x)) = r₀ x) →
        (∀ (x : W) (t : Γ(x.base, ⊤)),
          (real.choose.hom.app (op (Over.mk (v x))) (r x t)).down = (r₀ x).appTop t) →
        ChartForwardScalarSource (X := X) (W := Z.X) (Y := schemeStack U) (P := P)
          (quotientScalarAction ground d hg) M b u R' V β r) := by
  refine fun R' hR' {U} ground u {E H} d hg N π φ n hmodel => ?_
  let : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  let : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  refine hmodel.realizes.elim fun G hG => hG.elim fun g h => h.elim fun c hc => ?_
  refine hc.2.2.2.elim fun hh Hα => Hα.elim fun α hα => ?_
  refine ⟨_, ?_, ?_, hh, α, ?_, ?_⟩
  · exact fun x => (G.functor.obj x).base.hom
  · exact fun x => (g.base.inv.app x).left ≫ eqToHom x.fiber.2
  · exact hα
  · refine chartForwardSliceComparison F hF hStk site trunc R' hR' ground u d hg
      G g c hc.1 hc.2.1 hc.2.2.1 _ _ (fun x => rfl) (fun x => rfl)

end CotangentLocal
end HodgeAtoms.Stack
