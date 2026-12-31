module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedChartSlice_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardAlongSquareOfNatural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChangeSquare

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Chart maps represented along normalized comparisons form the square of a change of
charts, for every transition of the two conormal quotients. -/
theorem chartForwardData_square {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mapComp v u)
    {Hu : QuasicoherentSheaf u.U} {Hv : QuasicoherentSheaf v.U}
    (du : @Scheme.Hom.conormal _ _ u.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion) ⟶ Hu)
    (dv : @Scheme.Hom.conormal _ _ v.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion) ⟶ Hv)
    (hHu : Scheme.Modules.isFiniteLocallyFree u.U Hu.obj)
    (hHv : Scheme.Modules.isFiniteLocallyFree v.U Hv.obj)
    (hdu : IsChartCotangentDifferential hS a u Hu.obj du.hom)
    (hdv : IsChartCotangentDifferential hS a v Hv.obj dv.hom)
    (dG : (Scheme.Modules.pullback kc.ambient.chartMap).obj Hu.obj ⟶ Hv.obj)
    (hG : IsInducedCotangentTransition hS a u.i v.i kc.ambient.chartMap kc.ambient.ambientMap
      u.toTarget v.toTarget u.smooth v.smooth kc.ambient.overTarget kc.ambient.commutingSquare
      Hu.obj Hv.obj dG)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1}))) ℤ)
    (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))).objPreimage
        ((DmStackDualComplex F hF hStk site hDM (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM)
          (derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op (A.cotangentObject hDM hS))))
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N (StackOver.ofSlice F hF hStk).X)
    (n :
      letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
      let O := site.structureSheafAsSmall.{0,1,1}
      let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj ((goodTruncationArrow _).obj Krep)
      let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
      N.toSchPseudofunctor.CoGrothendieck ⥤
        (abelianQuotientStack J t.left t.right t.hom).CoGrothendieck)
    [n.Full] [n.Faithful]
    (φu : StackInGroupoids.Hom (conormalTranslationQuotient du).X
      (twoFibreProductStack π u.toSource))
    (φv : StackInGroupoids.Hom (conormalTranslationQuotient dv).X
      (twoFibreProductStack π v.toSource))
    (hφu : Nonempty (φu ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u.toSource ≅
      (conormalTranslationQuotient du).toBase))
    (hφv : Nonempty (φv ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π v.toSource ≅
      (conormalTranslationQuotient dv).toBase))
    (dataU : ChartForwardData F hF hStk site hDM hS p A a u du Krep π φu n)
    (dataV : ChartForwardData F hF hStk site hDM hS p A a v dv Krep π φv n) :
    let h := kc.ambient.chartMap
    let dM := @conormalSquareMap _ _ _ _ u.i v.i h kc.ambient.ambientMap
      u.isClosedImmersion v.isClosedImmersion kc.ambient.commutingSquare
    ∀ onQC : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk du) ⟶ Arrow.mk dv,
      onQC.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app _ ≫ dM →
      onQC.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app Hu ≫ dG →
    ∀ g : (conormalTranslationQuotient dv).X.toSchPseudofunctor ⟶
        (conormalTranslationQuotient du).X.toSchPseudofunctor,
      conormalQuotientTransitionModel du dv h (specMap h Hu Hv dG)
        (specMap h (@Scheme.Hom.conormal _ _ u.i (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion)) (@Scheme.Hom.conormal _ _ v.i (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion)) dM) g →
      Nonempty (g ≫ φu ≅ φv ≫ normalFibreRestriction π u.toSource v.toSource h
        kc.sourceCell.symm) := by
  refine fun onQC h₁ h₂ g hg => ?_
  obtain ⟨pHu, pEu, su, idHu, idEu, addHu, addEu, naturalU, hu, alongU⟩ := dataU.exists_slice
  obtain ⟨pHv, pEv, sv, idHv, idEv, addHv, addEv, naturalV, hv, alongV⟩ := dataV.exists_slice
  have comm := conormalChange_comm du dv kc.ambient.chartMap _ dG onQC h₁ h₂
  exact chartForwardAlong_square_of_natural F hF hStk site _ π u.toSource v.toSource
    kc.ambient.chartMap kc.sourceCell du dv hHu hHv _ dG comm onQC h₁ h₂ n φu φv hφu hφv
    addHu addEu addHv addEv naturalU naturalV su sv alongU alongV
    (fun b₀ τ hτ change hc hc' => normalizedChartSlice_natural F hF hStk site hDM hS p A a u v kc
      du dv hHu hHv hdu hdv dG hG Krep hRep b₀ pHu pEu pHv pEv idHu idEu idHv idEv τ hτ su sv hu hv
      change hc hc') g hg

end HodgeAtoms.Stack.CotangentLocal
