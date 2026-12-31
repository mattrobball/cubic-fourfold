module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.left_evaluation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_frame_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
theorem coneSpecialization_liftEvaluation {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} (hX : IsDeligneMumford X)
    (W : RelativeConeEmbeddingChart p) (Y : Mod(X.toSchPseudofunctor)) :
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W).object
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let trivialChart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U trivialChart.v trivialChart.isEtale
  let opens : W.U.Opens ≌ AsSmall.{1} W.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  letI := W.isClosedImmersion
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (γ : pull.obj Y ⟶ M) (w : Y.val.obj (op Z) → Γ(W.i.conormal.obj, ⊤))
    (pt : (sectionPairPresheaf W.toSource Z hX hU).obj (op (opensSite.obj ⊤))),
    (∃ f : ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    (∀ t, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub W.toSource hX hU Y Z (opensSite.obj ⊤) pt t) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ (w t))))) →
    let f := ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom
    let tj : (sectionPairPresheaf W.toSource Z hX hU).obj (op (opensSite.obj ⊤)) :=
      ⟨EtaleSiteHom.φ f, (EtaleSiteHom.iso f).symm⟩
    ∀ t (d : Γ(W.i.ker.sheaf, ⊤)),
      w t = Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.inv ⊤ (W.i.pullbackSections W.i.ker.sheaf ⊤ d) →
      γ.val.app (op (opensSite.obj ⊤)) (etaleSectionPullbackPub W.toSource hX hU Y Z (opensSite.obj ⊤) tj t) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (W.i.pullbackSections W.i.ker.sheaf ⊤ d))) := by
  intro R Z hU RU η pull trivialChart opensSite opens eps uD M modelM γ w pt hp ev f tj t d hd
  have := W.isClosedImmersion
  have eq : pt = tj := by
    obtain ⟨_,rfl,h₁,h₂⟩ := hp
    exact sectionPair_ext_inv_app W.toSource hX hU Z (opensSite.obj ⊤) pt tj h₁ h₂
  have he := ev t
  have cancel := congrArg (fun m => Scheme.Modules.Hom.app m ⊤ (W.i.pullbackSections W.i.ker.sheaf ⊤ d))
    W.i.conormalObjIsoPullbackKer.inv_hom_id
  rw [eq,hd] at he
  refine he.trans ?_
  exact congrArg (fun x => (uD.hom.app M).hom.app (op (opens.functor.obj ⊤))
    (modelM.hom.app (op ⊤) (ULift.up x))) cancel
end HodgeAtoms.Stack
