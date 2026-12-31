module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_fourth
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_base_lift
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_source_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
namespace HodgeAtoms.Stack.CotangentLocal
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
attribute [local instance] CategoryTheory.uliftCategory
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
/-- Complete a square of presentations for a closed immersion whose
source atlas is Cartesian. Both composites agree on source and base atlases. -/
theorem coneSpecialization_chartComplete
    {X U Y V S T : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {u₀ : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {y : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {v : V.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation u₀}
    {C : RelativeDmCotangentPresentation y} {D : RelativeDmCotangentPresentation v}
    (i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (j : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (k : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : V.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    {ei : i ≫ f ≅ u₀ ≫ 𝟙 S.toSchPseudofunctor}
    {ej : j ≫ y ≅ v ≫ 𝟙 T.toSchPseudofunctor}
    {eg : g ≫ f ≅ y ≫ k}
    (eh : h ≫ u₀ ≅ v ≫ k)
    (I : RelativeDmCotangentPresentationMap A B (i) (𝟙 S.toSchPseudofunctor) ei)
    (J : RelativeDmCotangentPresentationMap C D (j) (𝟙 T.toSchPseudofunctor) ej)
    (G : RelativeDmCotangentPresentationMap A C g k eg)
    (rx : h ≫ i ≅ j ≫ g)
    (he : ∀ (W : Scheme.{u}ᵒᵖ) (t : V.toSchPseudofunctor.obj ⟨W⟩),
      (cell W ei).hom.app ((ev W h).obj t) ≫ (cell W eh).hom.app t =
        (ev W f).map ((cell W rx).hom.app t) ≫
        (cell W eg).hom.app ((ev W (j)).obj t) ≫ (ev W k).map ((cell W ej).hom.app t))
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    [IsIso I.baseMap]
    (hc : IsTwoCartesian B.source.map (schemeStackMap I.sourceMap) i A.source.map) :
    ∃ (H : RelativeDmCotangentPresentationMap B D h k eh)
      (w₀ : SM H.sourceMap ≫ SM I.sourceMap ≅ SM J.sourceMap ≫ SM G.sourceMap)
      (rb : SM H.baseMap ≫ SM I.baseMap ≅ SM J.baseMap ≫ SM G.baseMap),
      H.sourceMap ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap ∧
      H.baseMap ≫ I.baseMap = J.baseMap ≫ G.baseMap ∧
    (∀ (W : Scheme.{u}ᵒᵖ) (x : (schemeStack D.source.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W I.sourceComm).hom.app ((ev W (SM H.sourceMap)).obj x) ≫
        (ev W i).map ((cell W H.sourceComm).hom.app x) ≫ (cell W rx).hom.app ((ev W D.source.map).obj x) =
      (ev W A.source.map).map ((cell W w₀).hom.app x) ≫
        (cell W G.sourceComm).hom.app ((ev W (SM J.sourceMap)).obj x) ≫
        (ev W g).map ((cell W J.sourceComm).hom.app x)) ∧
    (∀ (W : Scheme.{u}ᵒᵖ) (n : (schemeStack D.base.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W H.baseComm).inv.app n ≫ (cell W I.baseComm).inv.app ((ev W (SM H.baseMap)).obj n) ≫
        (ev W A.base.map).map ((cell W rb).hom.app n) =
      (ev W k).map ((cell W J.baseComm).inv.app n) ≫
        (cell W G.baseComm).inv.app ((ev W (SM J.baseMap)).obj n)) := by
  let l := (J.baseMap ≫ G.baseMap) ≫ inv I.baseMap
  have hl : l ≫ I.baseMap = J.baseMap ≫ G.baseMap := by
    dsimp only [l]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let sq : ∀ {L M N : Scheme.{u}} {a : L ⟶ M} {b : M ⟶ N}
      {M' : Scheme.{u}} {c : L ⟶ M'} {d : M' ⟶ N}, a ≫ b = c ≫ d →
      ((SM a ≫ SM b : (schemeStack L).toSchPseudofunctor ⟶ (schemeStack N).toSchPseudofunctor) ≅
        SM c ≫ SM d) := by
    intro L M N a b M' c d h'
    exact eqToIso ((schemeStackMap_comp_eq a b).symm.trans
      ((congrArg (fun k => schemeStackMap k) h').trans (schemeStackMap_comp_eq c d)))
  let rb := sq hl
  obtain ⟨lb, hb⟩ := coneSpecialization_chartBaseLift A.base.map B.base.map C.base.map D.base.map k
    (SM I.baseMap) (SM J.baseMap) (SM G.baseMap) (SM l) I.baseComm J.baseComm G.baseComm rb
  have lift : ∃ z : D.source.U ⟶ B.source.U, z ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap := by
      let x : (schemeStack D.source.U).toSchPseudofunctor ⟶ U.toSchPseudofunctor := D.source.map ≫ h
      let y' := J.sourceMap ≫ G.sourceMap
      let outer : ∀ {A C D U V X Y : SchPseudofunctor.{u}} (a : A ⟶ X)
          (c : C ⟶ Y) (d : D ⟶ V) (i : U ⟶ X) (j : V ⟶ Y) (g : Y ⟶ X) (h : V ⟶ U)
          (p : D ⟶ C) (q : C ⟶ A) (r : D ⟶ A), (h ≫ i ≅ j ≫ g) →
          (p ≫ c ≅ d ≫ j) → (q ≫ a ≅ c ≫ g) → (p ≫ q ≅ r) →
          ((d ≫ h) ≫ i ≅ r ≫ a) :=
        fun {_ _ _ _ _ _ _} a c d i j g h p q _ u v w t =>
          (α_ d h i) ≪≫ whiskerLeftIso d u ≪≫ (α_ d j g).symm ≪≫
          whiskerRightIso v.symm g ≪≫ (α_ p c g) ≪≫ whiskerLeftIso p w.symm ≪≫
          (α_ p q a).symm ≪≫ whiskerRightIso t a
      let e := outer A.source.map C.source.map D.source.map i j g h
        (SM J.sourceMap) (SM G.sourceMap) (SM y') rx J.sourceComm G.sourceComm
        (eqToIso (schemeStackMap_comp_eq J.sourceMap G.sourceMap).symm)
      obtain ⟨a, _, ⟨ha⟩⟩ := isTwoCartesian_lift_over_scheme hc x (schemeStackMap y') e
      let z : D.source.U ⟶ B.source.U := yoneda.preimage
        (homOfStrongTrans (X := yoneda.obj D.source.U) (Y := yoneda.obj B.source.U) a)
      have hz : schemeStackMap z = a := schemeStackMap_preimage_homOfStrongTrans a
      rw [← hz] at ha
      exact ⟨z, eq_of_schemeStackMap_iso (eqToIso (schemeStackMap_comp_eq z I.sourceMap) ≪≫ ha)⟩
  obtain ⟨z,hz⟩ := lift
  let w₀ := sq hz
  obtain ⟨zs, hs⟩ := coneSpecialization_chartSourceLift A.source.map B.source.map C.source.map D.source.map
    i j g h (SM I.sourceMap) (SM J.sourceMap) (SM G.sourceMap) (SM z)
    I.sourceComm J.sourceComm G.sourceComm rx w₀
    (fun n => (isClosedImmersion_fibrewise_fullyFaithful i hi n.as.unop).2)
    (fun n => (isClosedImmersion_fibrewise_fullyFaithful i hi n.as.unop).1)
  have hz' : z ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap := hz
  have hd : z ≫ B.chartMap = D.chartMap ≫ l := by
    apply (cancel_mono I.baseMap).mp
    rw [Category.assoc, Category.assoc, hl, ← I.chartsComm, ← Category.assoc, hz',
      Category.assoc, G.chartsComm, ← Category.assoc, J.chartsComm, Category.assoc]
  obtain ⟨H, h₁, h₂, h₃, h₄⟩ :=
    coneSpecialization_chartMapFourth i j k g h eh I J G z l zs lb hd rx rb w₀ hs he hb
  clear_value w₀ rb l
  subst z
  subst l
  cases eq_of_heq h₃
  cases eq_of_heq h₄
  exact ⟨H,w₀,rb,hz,hl,hs,hb⟩

end HodgeAtoms.Stack.CotangentLocal
