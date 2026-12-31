module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourceScalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardProjected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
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
theorem chartForwardModuleLift {Base : Scheme.{0}}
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
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    (h : m.functor ⋙ map (totalStackProj P) = map π ⋙ E),
  let M := (moduleQuotient_linearPicard O trunc.hom).choose
  let L := (linearPicard_siteEquivalence e
    (cotangentBigFlatSiteEquivalence_inducedTopology F site)
    ⟨_, cotangentBigFlatSiteEquivalence_isSheaf F⟩ O
    (cotangentBigFlatSiteEquivalence_ringIso F site) Q M).choose
  let n := m.functor ⋙ totalStackComparison P
  ∀ {U : Scheme.{0}} (ground : U ⟶ Base)
    (u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hu : (u ≫ (StackOver.ofSlice F hF hStk).toBase : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor) ≅ schemeStackMap ground)
    {M₀ G : QuasicoherentSheaf U} (d : M₀ ⟶ G)
    (hg : Scheme.Modules.isFiniteLocallyFree U G.obj)
    (φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X (twoFibreProductStack π u))
    (σ : φ ≫ snd.{1,0} π u ≅ (conormalTranslationQuotient d).toBase),
    ChartForwardLinearModel F hF hStk site trunc π u d φ
      (m.functor ⋙ totalStackComparison P ⋙ coGrothendieckPrecomp e.functor Q) →
    ∃ K : EquivariantMorphism (quotientScalarAction ground d hg)
      ((normalModuleActionOfTotal F hF hStk site trunc N π m h).pullback u (schemeStackMap ground) hu),
      K.φ = φ := by
  intro Xover X O forgetModules additiveTrunc J Fbig Q e E P N π m h M L n U ground u hu M₀ G d hg φ σ H
  have : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have : E.IsEquivalence := Functor.isEquivalence_trans
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}) e.inverse
  let A := normalModuleActionOfTotal F hF hStk site trunc N π m h
  let B := quotientScalarAction ground d hg
  obtain ⟨K, hk, ho⟩ := chartActionOfProjectedSections (Y := schemeStack U) (W := (conormalTranslationQuotient d).X) (X := X) (N := N) (F := Fbig) (P := P)
    π Xover.toBase L E m h A B u (φ ≫ fst.{1,0} π u) (chartForwardScalarOver (X := X) (N := N) (Y := schemeStack U) (Z := (conormalTranslationQuotient d).X) (π := π) (u := u) (q := (conormalTranslationQuotient d).toBase) φ σ)
    (normalModuleActionOfTotal_projected F hF hStk site trunc N π m h)
    (chartForwardSourceScalars F hF hStk site trunc N π m h ground u d hg φ σ H)
  exact chartForwardEquivariantOfLaws (X := X) (N := N) (Y := schemeStack U) (Z := (conormalTranslationQuotient d).X) (π := π) (u := u) (q := (conormalTranslationQuotient d).toBase) (A := A) (B := B) hu φ σ K hk ho

end CotangentLocal
end HodgeAtoms.Stack
