module
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_outer
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_first
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_complete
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

/-- Simultaneous refinement of the two charts over a Cartesian source atlas.
The refined presentations share the ambient atlas, and the two maps down to
the original presentations commute on the atlases and comparison cells. -/
theorem coneSpecialization_chartRefinement
    {X U S : StackInGroupoids.{0}} {Y V T : Scheme.{0}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {u₀ : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hS : IsAlgebraicStack S)
    {i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    {ei : i ≫ f ≅ u₀ ≫ 𝟙 S.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation u₀}
    (I : RelativeDmCotangentPresentationMap A B i (𝟙 S.toSchPseudofunctor) ei)
    (hI : IsIso I.baseMap)
    (hc : IsTwoCartesian B.source.map (schemeStackMap I.sourceMap) i A.source.map)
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
    (ej : j₀ ≫ y ≅ v ≫ 𝟙 (schemeStack T).toSchPseudofunctor) :
    ∃ (eh : h ≫ u₀ ≅ v ≫ k), (∀ (W : Scheme.{0}ᵒᵖ) (t : (schemeStack V).toSchPseudofunctor.obj ⟨W⟩),
      (cell W ei).hom.app ((ev W h).obj t) ≫ (cell W eh).hom.app t =
        (ev W f).map ((cell W rx).hom.app t) ≫
        (cell W eg).hom.app ((ev W j₀).obj t) ≫ (ev W k).map ((cell W ej).hom.app t)) ∧
    ∃ (C : RelativeDmCotangentPresentation y) (D : RelativeDmCotangentPresentation v)
      (J : RelativeDmCotangentPresentationMap C D j₀ (𝟙 (schemeStack T).toSchPseudofunctor) ej)
      (G : RelativeDmCotangentPresentationMap A C g k eg)
      (H : RelativeDmCotangentPresentationMap B D h k eh)
      (hD : D.base = C.base),
    let u : (SM (𝟙 C.base.U) :
        (schemeStack C.base.U).toSchPseudofunctor ⟶ (schemeStack C.base.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id C.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj C.base.U)
    let ep := Bicategory.whiskerRightIso u C.base.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack C.base.U).toSchPseudofunctor) (b := (schemeStack T).toSchPseudofunctor) C.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack C.base.U).toSchPseudofunctor) (b := (schemeStack T).toSchPseudofunctor) C.base.map).symm
    J.baseMap = eqToHom (congrArg SmoothAtlas.U hD) ∧ HEq J.baseComm ep ∧
    IsTwoCartesian D.source.map (schemeStackMap J.sourceMap) (schemeStackMap j) C.source.map ∧
    IsSmoothAtlasLift k A.base C.base G.baseMap G.baseComm ∧
    ∃ (w₀ : SM H.sourceMap ≫ SM I.sourceMap ≅ SM J.sourceMap ≫ SM G.sourceMap)
      (rb : SM H.baseMap ≫ SM I.baseMap ≅ SM J.baseMap ≫ SM G.baseMap),
      H.sourceMap ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap ∧
      H.baseMap ≫ I.baseMap = J.baseMap ≫ G.baseMap ∧
    (∀ (W : Scheme.{0}ᵒᵖ) (x : (schemeStack D.source.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W I.sourceComm).hom.app ((ev W (SM H.sourceMap)).obj x) ≫
        (ev W i).map ((cell W H.sourceComm).hom.app x) ≫ (cell W rx).hom.app ((ev W D.source.map).obj x) =
      (ev W A.source.map).map ((cell W w₀).hom.app x) ≫
        (cell W G.sourceComm).hom.app ((ev W (SM J.sourceMap)).obj x) ≫
        (ev W g).map ((cell W J.sourceComm).hom.app x)) ∧
    (∀ (W : Scheme.{0}ᵒᵖ) (n : (schemeStack D.base.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W H.baseComm).inv.app n ≫ (cell W I.baseComm).inv.app ((ev W (SM H.baseMap)).obj n) ≫
        (ev W A.base.map).map ((cell W rb).hom.app n) =
      (ev W k).map ((cell W J.baseComm).inv.app n) ≫
        (cell W G.baseComm).inv.app ((ev W (SM J.baseMap)).obj n)) := by
  subst j₀
  obtain ⟨eh,hp⟩ := coneSpecialization_chartOuterCell ei rx eg ej
  obtain ⟨C,G,hl⟩ := coneSpecialization_chartFirst hS
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)).isAlgebraicStack A g k hk eg
  obtain ⟨D,J,hD,hb,he,hc'⟩ := relativeDmCotangentCartesianBaseLift C j ej
  obtain ⟨H,hw⟩ := CotangentLocal.coneSpecialization_chartComplete i (schemeStackMap j) k g h
    eh I J G rx hp hi hc
  exact ⟨eh,hp,C,D,J,G,H,hD,hb,he,hc',hl,hw⟩

end HodgeAtoms.Stack
