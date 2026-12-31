module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_coherence_at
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
/-- The remaining side of a compatible square of presentations satisfies coherence. -/
theorem coneSpecialization_chartMapFourth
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
    (z : D.source.U ⟶ B.source.U) (l : D.base.U ⟶ B.base.U)
    (zs : SM z ≫ B.source.map ≅ D.source.map ≫ h)
    (lb : SM l ≫ B.base.map ≅ D.base.map ≫ k)
    (hc : z ≫ B.chartMap = D.chartMap ≫ l)
    (rx : h ≫ i ≅ j ≫ g)
    (rb : SM l ≫ SM I.baseMap ≅ SM J.baseMap ≫ SM G.baseMap)
    (w₀ : SM z ≫ SM I.sourceMap ≅ SM J.sourceMap ≫ SM G.sourceMap)
    (hs : ∀ (W : Scheme.{u}ᵒᵖ) (x : (schemeStack D.source.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W I.sourceComm).hom.app ((ev W (SM z)).obj x) ≫
        (ev W i).map ((cell W zs).hom.app x) ≫ (cell W rx).hom.app ((ev W D.source.map).obj x) =
      (ev W A.source.map).map ((cell W w₀).hom.app x) ≫
        (cell W G.sourceComm).hom.app ((ev W (SM J.sourceMap)).obj x) ≫
        (ev W g).map ((cell W J.sourceComm).hom.app x))
    (he : ∀ (W : Scheme.{u}ᵒᵖ) (t : V.toSchPseudofunctor.obj ⟨W⟩),
      (cell W ei).hom.app ((ev W h).obj t) ≫ (cell W eh).hom.app t =
        (ev W f).map ((cell W rx).hom.app t) ≫
        (cell W eg).hom.app ((ev W (j)).obj t) ≫ (ev W k).map ((cell W ej).hom.app t))
    (hb : ∀ (W : Scheme.{u}ᵒᵖ) (n : (schemeStack D.base.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W lb).inv.app n ≫ (cell W I.baseComm).inv.app ((ev W (SM l)).obj n) ≫
        (ev W A.base.map).map ((cell W rb).hom.app n) =
      (ev W k).map ((cell W J.baseComm).inv.app n) ≫
        (cell W G.baseComm).inv.app ((ev W (SM J.baseMap)).obj n)) :
    ∃ H : RelativeDmCotangentPresentationMap B D h k eh,
      H.sourceMap = z ∧ H.baseMap = l ∧ HEq H.baseComm lb ∧ HEq H.sourceComm zs := by
  refine ⟨⟨z,l,zs,lb,hc,?_⟩,rfl,rfl,HEq.rfl,HEq.rfl⟩
  apply (coneSpecialization_chartCoherenceAt B D _ _ _ z l zs lb hc).mpr
  intro W x δ
  let sq : ∀ {L M N : Scheme.{u}} {a : L ⟶ M} {b : M ⟶ N}
      {M' : Scheme.{u}} {c : L ⟶ M'} {d : M' ⟶ N}, a ≫ b = c ≫ d →
      ((SM a ≫ SM b : (schemeStack L).toSchPseudofunctor ⟶ (schemeStack N).toSchPseudofunctor) ≅
        SM c ≫ SM d) := by
    intro L M N a b M' c d h'
    exact eqToIso ((schemeStackMap_comp_eq a b).symm.trans
      ((congrArg (fun k => schemeStackMap k) h').trans (schemeStackMap_comp_eq c d)))
  let xr := (ev W (SM z)).obj x
  let xs := (ev W (SM J.sourceMap)).obj x
  let w := (cell W w₀).hom.app x
  let di := (cell W (sq I.chartsComm.symm)).app xr
  let dj := (cell W (sq J.chartsComm.symm)).app x
  let dg := (cell W (sq G.chartsComm.symm)).app xs
  have hi := (coneSpecialization_chartCoherenceAt A B _ _ _ _ _ _ _ I.chartsComm).mp I.coherent W xr di.hom
  have hj := (coneSpecialization_chartCoherenceAt C D _ _ _ _ _ _ _ J.chartsComm).mp J.coherent W x dj.hom
  have hg := (coneSpecialization_chartCoherenceAt A C _ _ _ _ _ _ _ G.chartsComm).mp G.coherent W xs dg.hom
  let thin (T : Scheme.{u}) : Quiver.IsThin ((schemeStack T).toSchPseudofunctor.obj ⟨W⟩) :=
    fun (a b : ULift.{u+1} (Discrete ((yoneda.obj T).obj W))) => inferInstanceAs (Subsingleton (a ⟶ b))
  have : IsIso w := by unfold w; infer_instance
  have hsi := (cell W I.sourceComm).app xr |>.isIso_hom
  have hdii := di.isIso_hom
  have hsw : IsIso ((ev W (SM A.chartMap)).map w) := inferInstance
  have key := @coneSpecialization_chartCancelAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ev W f) (ev W u₀) ((ev W y) ⋙ (ev W k)) ((ev W v) ⋙ (ev W k))
    (ev W A.base.map) (ev W B.base.map) ((ev W C.base.map) ⋙ (ev W k)) ((ev W D.base.map) ⋙ (ev W k))
    (ev W (i)) (ev W (j)) (ev W g) (ev W h)
    (ev W (SM I.baseMap)) (ev W (SM J.baseMap)) (ev W (SM G.baseMap)) (ev W (SM l))
    (cell W ei) (Functor.isoWhiskerRight (cell W ej) (ev W k)) (cell W eg) (cell W eh)
    (cell W I.baseComm).symm (Functor.isoWhiskerRight (cell W J.baseComm).symm (ev W k)) (cell W G.baseComm).symm (cell W lb).symm
    _ _ _ _ _ _ _ _ _ _ ((ev W A.source.map).map w) ((ev W (SM A.chartMap)).map w)
    ((cell W I.sourceComm).hom.app xr) ((cell W J.sourceComm).hom.app x)
    ((cell W G.sourceComm).hom.app xs) ((cell W zs).hom.app x)
    di.hom dj.hom dg.hom δ ((cell W rx).hom.app _) ((cell W rb).hom.app _)
    ((cell W A.chartComm).inv.app _) ((cell W A.chartComm).inv.app _)
    ((cell W B.chartComm).inv.app xr) ((ev W k).map ((cell W C.chartComm).inv.app xs))
    ((ev W k).map ((cell W D.chartComm).inv.app x)) hsi hdii hsw (hs W x) ((cell W A.chartComm).inv.naturality w).symm (he W _) (hb W _)
      (by simp only [Iso.symm_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
            Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
          erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          exact hi)
      (by have hh := congrArg (ev W k).map hj
          erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at hh
          simpa only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
            Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
            Pseudofunctor.StrongTrans.isoApp_inv] using! hh)
      (by simp only [Iso.symm_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
            Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
          erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          exact hg)
  simp only [Iso.symm_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] at key
  erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] at key
  exact key
end HodgeAtoms.Stack.CotangentLocal
