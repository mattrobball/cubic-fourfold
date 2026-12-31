module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_section
public meta import HodgeAtoms.Blueprint.Attr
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

/-- A section pair is determined by its space map and the pointwise inverse comparison. -/
theorem sectionPair_ext_inv_app {A B : StackInGroupoids.{0}} (a : StackInGroupoids.Hom B A)
    (ha : IsDeligneMumford A) (hb : IsDeligneMumford B)
    (V : AlgebraicSpaceEtaleObject A.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject B.toSchPseudofunctor)
    (s t : (sectionPairPresheaf a V ha hb).obj (op U)) (h : s.1 = t.1)
    (h' : ∀ (Q : Scheme.{0}ᵒᵖ) (z : U.V.obj.obj Q),
      HEq (((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨Q⟩).hom.toNatTrans).app
        (ULift.up (Discrete.mk z)))
        (((Pseudofunctor.StrongTrans.isoApp t.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z)))) : s = t := by
  obtain ⟨s, α⟩ := s
  obtain ⟨t, β⟩ := t
  change s = t at h
  subst t
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hα : α.symm = β.symm := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro Q
    apply Cat.Hom₂.ext
    ext z
    rcases z with ⟨⟨z⟩⟩
    have he := h' Q.as z
    rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom] at he
    exact eq_of_heq he
  exact congrArg Iso.symm hα

/-- The direct image comparison is injective on sections over the whole scheme. -/
theorem chartTopSection_injective (U : Scheme.{0})
    (M : Mod((schemeStack U).toSchPseudofunctor))
    (x y : (schemeEtaleZariskiModulePresheaf U M).obj (op ⊤)) :
    let opens : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
    let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    let t := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let os := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U t.v t.isEtale
    @Eq (M.val.obj (op (os.obj ⊤)))
      ((uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) x)
      ((uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) y) → x = y := by
  dsimp only
  intro h
  exact h

/-- A model of the lifted conormal module detects equality of conormal sections. -/
theorem conormalModel_injective {U P : Scheme.{0}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i] {N : PresheafOfModules.{1} U.ringCatSheaf.obj}
    (modelM : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ N)
    (x y : Γ(i.conormal.obj, ⊤)) :
    modelM.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ x)) =
    modelM.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ y)) → x = y := by
  intro h
  have hm := ((PresheafOfModules.evaluation U.ringCatSheaf.obj (op ⊤)).mapIso modelM).toLinearEquiv.injective
  let a := Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤
  have h₂ := @hm (ULift.up (a x)) (ULift.up (a y)) h
  have he : Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ x =
      Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ y := ULift.up.inj h₂
  have he' := congrArg (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤) he
  have hix (t : Γ(i.conormal.obj, ⊤)) := congrArg
    (fun p : i.conormal.obj ⟶ i.conormal.obj => Scheme.Modules.Hom.app p ⊤ t)
    i.conormalObjIsoPullbackKer.hom_inv_id
  exact (hix x).symm.trans (he'.trans (hix y))

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- On the left summand, the evaluation of the adjusted chart map is the
conormal transport of the original evaluation. -/
theorem coneSpecialization_leftEvaluation (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W')
    (Y : Mod(X.toSchPseudofunctor)) (Y' : Mod(X'.toSchPseudofunctor))
    (f : (Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj Y ⟶ Y') :
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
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
  let R₂ := structureSheafCommRing X'.toSchPseudofunctor
  let Z₂ := (normalSheafChartEtaleObject W').object
  let hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  let RU₂ := structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor
  let η₂ : Sheaf.RingedToposMorphism R₂ RU₂ := inducedEtaleRingedToposMorphism W'.toSource hX' hU₂
  let pull₂ : Mod(X'.toSchPseudofunctor) ⥤ Mod((schemeStack W'.U).toSchPseudofunctor) := Sheaf.modulePullback R₂ RU₂ η₂
  let trivialChart₂ := ((schemeEtaleComparisonFunctor W'.U).obj (Scheme.Etale.mk (𝟙 W'.U))).object
  let opensSite₂ := zariskiRestrictionSiteFunctor (schemeStack W'.U).toSchPseudofunctor W'.U trivialChart₂.v trivialChart₂.isEtale
  let opens₂ : W'.U.Opens ≌ AsSmall.{1} W'.U.Opens := AsSmall.equiv
  let eps₂ := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W'.U
  let uD₂ := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps₂)
  let G := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hU₂
  let H := Sheaf.modulePullback.{1} _ _ G
  let T := inducedEtaleRingedToposMorphism g hX hX'
  let cmp := (Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso g W'.toSource hX hX' hU₂) ≪≫
      Sheaf.modulePullbackCompIso.{1} T η₂).symm ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposTwoCellIso hX hU₂ sq.c₁) ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso W.toSource (schemeStackMap sq.h) hX hU hU₂) ≪≫
    Sheaf.modulePullbackCompIso.{1} η G
  letI := W.isClosedImmersion
  letI := W'.isClosedImmersion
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
  ∀ (M₂ : Mod((schemeStack W'.U).toSchPseudofunctor))
    (modelM₂ : uliftModulePresheaf.{1} W'.U.ringCatSheaf.obj ((Scheme.Modules.pullback W'.i).obj W'.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W'.U M₂)
    (γ₂ : pull₂.obj Y' ⟶ M₂) (w₂ : Y'.val.obj (op Z₂) → Γ(W'.i.conormal.obj, ⊤))
    (pt₂ : (sectionPairPresheaf W'.toSource Z₂ hX' hU₂).obj (op (opensSite₂.obj ⊤))),
    (∃ f : ((sliceChartFunctor hX' Z₂).obj (opensSite₂.obj ⊤)).left ⟶ Z₂,
      f = ((sliceChartFunctor hX' Z₂).obj (opensSite₂.obj ⊤)).hom ∧ pt₂.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite₂.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt₂.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    (∀ t, γ₂.val.app (op (opensSite₂.obj ⊤))
        (etaleSectionPullbackPub W'.toSource hX' hU₂ Y' Z₂ (opensSite₂.obj ⊤) pt₂ t) =
      (uD₂.hom.app M₂).hom.app (op (opens₂.functor.obj ⊤)) (modelM₂.hom.app (op ⊤) (ULift.up
        (Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.hom ⊤ (w₂ t))))) →
  ∀ (c : H.obj M ⟶ M₂),
    (∀ (v : (sectionPairPresheaf (schemeStackMap sq.h) (opensSite.obj ⊤) hU hU₂).obj (op (opensSite₂.obj ⊤)))
      (w : letI := W.isClosedImmersion; Γ(W.i.conormal.obj, ⊤)),
      c.val.app (op (opensSite₂.obj ⊤)) (etaleSectionPullbackPub (schemeStackMap sq.h) hU hU₂ M
        (opensSite.obj ⊤) (opensSite₂.obj ⊤) v
        ((uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := W.isClosedImmersion; Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ w))))) =
      (uD₂.hom.app M₂).hom.app (op (opens₂.functor.obj ⊤)) (modelM₂.hom.app (op ⊤) (ULift.up
        (letI := W'.isClosedImmersion; Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.hom ⊤ (sq.conormalSection w))))) →
    pull₂.map f ≫ γ₂ = (cmp.hom.app Y ≫ H.map γ) ≫ c →
    ∀ {n l : ℕ} (y : Fin n → Y.val.obj (op Z)) (y' : Fin n ⊕ Fin l → Y'.val.obj (op Z₂)),
      (∀ j, y' (.inl j) = f.val.app (op Z₂) (etaleSectionPullbackPub g hX hX' Y Z Z₂ u (y j))) →
      ∀ j, w₂ (y' (.inl j)) = sq.conormalSection (w (y j)) := by
  intro Z₁ Z₂₀ u R Z hU RU η pull trivialChart opensSite opens eps uD
    R₂ Z₂ hU₂ RU₂ η₂ pull₂ trivialChart₂ opensSite₂ opens₂ eps₂ uD₂ G H T cmp
    M modelM γ w pt hp ev M₂ modelM₂ γ₂ w₂ pt₂ hp₂ ev₂ c hc hf n l y y' hy j
  have := W.isClosedImmersion
  have := W'.isClosedImmersion
  refine (EmbeddingChartMorphism.chartSquare_section hX hX' sq Y M γ pt hp).elim fun pt' a => a.elim fun v hv => ?_
  have hp' := hv.1
  have he := hv.2
  have hpt : pt' = pt₂ := by
    obtain ⟨_, rfl, h₁, h₂⟩ := hp'
    obtain ⟨_, rfl, h₃, h₄⟩ := hp₂
    exact sectionPair_ext_inv_app W'.toSource hX' hU₂ Z₂ (opensSite₂.obj ⊤) pt' pt₂
      (h₁.trans h₃.symm) (fun Q z => (h₂ Q z).trans (h₄ Q z).symm)
  have hx := he (y j)
  rw [hpt, ev (y j)] at hx
  have hr := (congrArg (fun z => c.val.app (op (opensSite₂.obj ⊤)) z) hx).trans (hc v (w (y j)))
  let x := etaleSectionPullbackPub g hX hX' Y Z Z₂ u (y j)
  let z := etaleSectionPullbackPub W'.toSource hX' hU₂
    ((Sheaf.modulePullback _ _ T).obj Y) Z₂ (opensSite₂.obj ⊤) pt₂ x
  have hz := congrArg (fun a => a.val.app (op (opensSite₂.obj ⊤)) z) hf
  have heq := (ev₂ (y' (.inl j))).symm
  rw [hy j, etaleSectionPullbackPub_naturality_pub W'.toSource hX' hU₂ f] at heq
  have hcomparison := heq.trans (hz.trans hr)
  rw [hy j]
  refine conormalModel_injective W'.i modelM₂ _ _ ?_
  refine chartTopSection_injective W'.U M₂ _ _ ?_
  dsimp only [uD₂, eps₂, opens₂, opensSite₂, trivialChart₂] at hcomparison
  with_reducible exact hcomparison

end HodgeAtoms.Stack
