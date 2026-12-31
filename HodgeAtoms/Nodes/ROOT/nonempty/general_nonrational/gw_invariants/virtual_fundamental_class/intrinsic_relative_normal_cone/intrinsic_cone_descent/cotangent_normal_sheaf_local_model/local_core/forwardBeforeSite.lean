module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardComparisonTransfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPresentationData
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
theorem chartForwardBeforeSite {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    (trunc : Arrow (SheafOfModules.{1} (ringCatSheaf site.structureSheafAsSmall.{0,1,1}))) :
  let Xover := StackOver.ofSlice F hF hStk
  let X := Xover.X
  let O := site.structureSheafAsSmall.{0,1,1}
  let forgetModules := SheafOfModules.toSheaf (ringCatSheaf O)
  let additiveTrunc := forgetModules.mapArrow.obj trunc
  let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
  let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
  letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  let Q := abelianQuotientStack J additiveTrunc.left additiveTrunc.right additiveTrunc.hom
  let e := cotangentBigFlatSiteEquivalence F
  let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse
  let P := e.functor.op.toPseudofunctor.comp Q
  ∀ (N : StackInGroupoids.{0}) (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck),
  let M := (moduleQuotient_linearPicard O trunc.hom).choose
  let n := m.functor ⋙ totalStackComparison P
  ∀ R' : AsSmall.{1} F.CoGrothendieck ⥤ Q.CoGrothendieck, IsPicardUnitSection M R' →
  ∀ {U : Scheme.{0}} (ground : U ⟶ Base)
    (u : StackInGroupoids.Hom (schemeStack U) X)
    {M₀ G : QuasicoherentSheaf U} (d : M₀ ⟶ G)
    (hg : Scheme.Modules.isFiniteLocallyFree U G.obj)
    (φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X (twoFibreProductStack π u))
    (σ : φ ≫ snd.{1,0} π u ≅ (conormalTranslationQuotient d).toBase),
    ChartForwardLinearModel F hF hStk site trunc π u d φ
      (m.functor ⋙ totalStackComparison P ⋙ coGrothendieckPrecomp e.functor Q) →
    let q := φ ≫ fst.{1,0} π u
    ∀ (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ E)
      (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
        (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf Base)).obj.obj
          (op (n.obj z).base.base)),
      (∀ z r, HEq (s z r).down r) →
      ChartForwardScalarSource (X := X) (W := (conormalTranslationQuotient d).X) (Y := schemeStack U) (P := Q) (quotientScalarAction ground d hg) M (E ⋙ e.functor) u R'
        ((map q ⋙ n) ⋙ coGrothendieckPrecomp e.functor Q)
        (fun w => e.functor.mapIso (chartForwardBaseIso (X := X) (Z := N) (Y := schemeStack U) (W := (conormalTranslationQuotient d).X) (π := π) (ρ := (conormalTranslationQuotient d).toBase) q n E u (chartForwardScalarOver (X := X) (N := N) (Y := schemeStack U) (Z := (conormalTranslationQuotient d).X) (π := π) (u := u) (q := (conormalTranslationQuotient d).toBase) φ σ) hn w))
        (fun w t => (cotangentBigFlatSiteEquivalence_ringIso F site).hom.app
          (op ((map q ⋙ n).obj w).base) (s ((map q).obj w) t)) := by
  refine fun N π m R' hR' {U} ground u {M₀ H} d hg φ σ hmodel hn s hs => ?_
  let : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  refine (chartForwardPresentationData F hF hStk site trunc R' hR' ground u d hg
    N π φ _ hmodel).elim fun V h => h.elim fun v h => h.elim fun r₀ h => ?_
  refine h.elim fun hh h => h.elim fun α hα => ?_
  refine chartForwardComparisonTransfer F hF hStk site
    (abelianQuotientStack ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology) _ _ ((SheafOfModules.toSheaf
      (ringCatSheaf site.structureSheafAsSmall.{0,1,1})).mapArrow.obj trunc).hom)
    N π m.functor (totalStackComparison _)
    (moduleQuotient_linearPicard site.structureSheafAsSmall.{0,1,1} trunc.hom).choose
    R' hR' (U := U) u (Z := (conormalTranslationQuotient d).X)
    (ρ := (conormalTranslationQuotient d).toBase) (p := schemeStackMap ground)
    (quotientScalarAction ground d hg) φ σ hn s hs
    V v r₀ hh α hα.1 hα.2

end CotangentLocal
end HodgeAtoms.Stack
