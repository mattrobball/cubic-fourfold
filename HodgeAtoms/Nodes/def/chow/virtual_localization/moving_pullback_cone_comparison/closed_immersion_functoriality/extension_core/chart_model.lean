module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.assembly
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cech_flat
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.choose_arrow
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cartesian_projection.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_refinement
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_smooth
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_base_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces
attribute [local instance] CategoryTheory.uliftCategory
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
open CategoryTheory.Sheaf SimplicialSpaceEtaleSite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.SheafOfModules (ringCatSheaf)
open CochainComplex DerivedCategory
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] _root_.Child1 cechSiteHasDerivedCategory
set_option quotPrecheck false in
local notation "Mod₀(" Y ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor Y)))
set_option cleanup.letToHave false in
theorem coneSpecialization_chartModel
    {X U S : StackInGroupoids.{0}} {Y V T : Scheme.{0}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {u₀ : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hS : IsAlgebraicStack S)
    {i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    {ei : i ≫ f ≅ u₀}
    {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation u₀}
    (I : RelativeDmCotangentPresentationMap A B i (𝟙 S.toSchPseudofunctor) (ei ≪≫ (ρ_ u₀).symm))
    (hc : IsTwoCartesian B.source.map (schemeStackMap I.sourceMap) i A.source.map)
      (hBase : B.base = A.base)
    (hb : I.baseMap = eqToHom (congrArg SmoothAtlas.U hBase))
    (he :
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 A.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let ep := Bicategory.whiskerRightIso u₀ A.base.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map).symm
    HEq I.baseComm ep)
    (j : V ⟶ Y)
    (y : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (v : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (k : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hk : IsRepresentableWith (fun _ _ _ => True) k)
    (g : (schemeStack Y).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : (schemeStack V).toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    (j₀ : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor) (hj : j₀ = schemeStackMap j)
    (rx : h ≫ i ≅ j₀ ≫ g)
    (eg : g ≫ f ≅ y ≫ k)
    (ej : j₀ ≫ y ≅ v)
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford (schemeStack Y)) (hV : IsDeligneMumford (schemeStack V))
    (hT : IsAlgebraicStack (schemeStack T)) (hj₀ : HodgeAtoms.Stack.IsClosedImmersion j₀)
    (hh : IsRepresentableWith (HoldsViaSome @Etale) h) :
    let PI : RelativeDmCotangentPresentation i := ⟨A.source, B.source, I.sourceMap, I.sourceComm,
      etaleCover_of_closedCartesian i hi A.source.map B.source.map (schemeStackMap I.sourceMap) I.sourceComm hc⟩
    let ηI := inducedEtaleRingedToposMorphism i hX hU
    let ηJ := inducedEtaleRingedToposMorphism j₀ hY hV
    let ηG := inducedEtaleRingedToposMorphism g hX hY
    let ηH := inducedEtaleRingedToposMorphism h hU hV
    let top : RingedToposMorphism.Iso (ηI.comp ηH) (ηG.comp ηJ) := (ringedToposIsoSymm (etaleRingedToposCompositionIso i h hX hU hV)).trans
      ((etaleRingedToposTwoCellIso (f := h ≫ i) (g := j₀ ≫ g) hX hV rx).trans (etaleRingedToposCompositionIso g j₀ hX hY hV))
    let θ := ringedToposDerivedPullbackSquareIso.{1} ηI ηJ ηG ηH top
    let F := modulePullback.{1} _ _ ηH
    let G₂ := dmStackDerivedPullback h hU hV
    letI := (modulePullback_preserves_kflat_and_quasi_iso.{1} _ _ ηH).choose
    let R₂ := F.mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (ι : Q ⋙ G₂ ≅ R₂ ⋙ Q), ι.hom = ringedToposPullbackCochainComparison.{1} _ _ ηH →
    ∀ {K₀ L₀ : CochainComplex Mod₀(U) ℤ}
      (l : K₀ ⟶ L₀) (x : Q.obj K₀ ≅ (dmStackDerivedPullback i hX hU).obj (A.cotangentObject hX hS))
      (z : Q.obj L₀ ≅ B.cotangentObject hU hS)
      (π : Q.obj (mappingCone l) ⟶ PI.cotangentObject hU hX.isAlgebraicStack),
    RelativeDmCotangentPresentationMap.ConeModel hU hX hS i hi ei A B I hc l x z π →
    ∃ (eh : h ≫ u₀ ≅ v ≫ k), (∀ (W : Scheme.{0}ᵒᵖ) (t : (schemeStack V).toSchPseudofunctor.obj ⟨W⟩),
      (cell W (ei ≪≫ (ρ_ u₀).symm)).hom.app ((ev W h).obj t) ≫ (cell W eh).hom.app t =
        (ev W f).map ((cell W rx).hom.app t) ≫
        (cell W eg).hom.app ((ev W j₀).obj t) ≫ (ev W k).map ((cell W (ej ≪≫ (ρ_ v).symm)).hom.app t)) ∧
    ∃ (C : RelativeDmCotangentPresentation y) (D : RelativeDmCotangentPresentation v)
      (PJ : RelativeDmCotangentPresentation j₀)
      (K₁ L₁ : CochainComplex Mod₀(schemeStack V) ℤ)
      (l' : K₁ ⟶ L₁) (x' : Q.obj K₁ ≅ (dmStackDerivedPullback j₀ hY hV).obj (C.cotangentObject hY hT))
      (z' : Q.obj L₁ ≅ D.cotangentObject hV hT),
      Q.map l' ≫ z'.hom = x'.hom ≫
        (RelativeDmCotangentDescent hY hV hT hT y v j₀ (𝟙 _) (ej ≪≫ (ρ_ v).symm) C D).val ∧
    ∃ (π' : Q.obj (mappingCone l') ⟶ PJ.cotangentObject hV hY.isAlgebraicStack),
      Q.map (mappingCone.inr l') ≫ π' = z'.hom ≫
        (dmDerivedPullbackIdentityIso (schemeStack V) hV).inv.app (D.cotangentObject hV hT) ≫
        (RelativeDmCotangentDescent hV hV hT hY.isAlgebraicStack v j₀ (𝟙 _) y
          ((λ_ v) ≪≫ ej.symm) D PJ).val ∧
    ∃ c, CoherentConeMap (R₂.map l) l'
      ((ι.app K₀).inv ≫ G₂.map x.hom ≫
        (θ.inv.app (A.cotangentObject hX hS) ≫
          (dmStackDerivedPullback j₀ hY hV).map (RelativeDmCotangentDescent hX hY hS hT f y g k eg A C).val) ≫ x'.inv)
      ((ι.app L₀).inv ≫ G₂.map z.hom ≫
        (RelativeDmCotangentDescent hU hV hS hT u₀ v h k eh B D).val ≫ z'.inv) c ∧
      c ≫ π' = Q.map (mappingCone.mapHomologicalComplexIso l F).inv ≫ (ι.app (mappingCone l)).inv ≫
        G₂.map π ≫ (RelativeDmCotangentDescent hU hV hX.isAlgebraicStack hY.isAlgebraicStack i j₀ h g rx PI PJ).val := by
  subst j₀
  intro PI ηI ηJ ηG ηH top θ F G₂ R₂ ι hι K₀ L₀ l x z π model
  have hiB : IsIso I.baseMap := by rw [hb]; infer_instance
  obtain ⟨eh,ho,C,D,J,G,H,hD,hbJ,heJ,hcJ,hl,wSrc,rb,E,E',hsr,hba⟩ :=
    coneSpecialization_chartRefinement hS hi I hiB hc j y v k hk g h (schemeStackMap j) rfl
      rx eg (ej ≪≫ (ρ_ v).symm)
  have hlH := coneSpecialization_chartBaseSmooth (A := A.base) (B := B.base) (C := C.base) (D := D.base)
    k I.baseMap J.baseMap G.baseMap H.baseMap I.baseComm J.baseComm G.baseComm H.baseComm
    hBase hD hb hbJ rb E' hba hl he heJ
  have : Smooth H.sourceMap := coneSpecialization_chartSmooth H hh hlH
  obtain ⟨K₁,L₁,l',x',z',hl'⟩ := coneSpecialization_chooseArrow
    (RelativeDmCotangentDescent hY hV hT hT y v (schemeStackMap j) (𝟙 _) (ej ≪≫ (ρ_ v).symm) C D).val
  obtain ⟨π',mj,_,hr'⟩ := coneSpecialization_cartesianProjection hV hY hT (schemeStackMap j) hj₀ ej
    C D J hcJ hD hbJ heJ l' x' z' hl'
  let PJ : RelativeDmCotangentPresentation (schemeStackMap j) :=
    ⟨C.source, D.source, J.sourceMap, J.sourceComm, etaleCover_of_closedCartesian (schemeStackMap j)
      hj₀ C.source.map D.source.map (schemeStackMap J.sourceMap) J.sourceComm hcJ⟩
  refine ⟨eh,ho,C,D,PJ,K₁,L₁,l',x',z',hl',π',hr',?_⟩
  refine coneSpecialization_chartComparison i (schemeStackMap j) k g h I J G rx H hi hj₀ hc hcJ wSrc rb
    E E' hsr hba hX hU hY hV hS hT ?_ ι hι l x z π l' x' z' π' model mj
  exact coneSpecialization_cechFlat hU hV H hh
end HodgeAtoms.Stack
