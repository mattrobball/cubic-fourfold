module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasCancel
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
set_option backward.isDefEq.respectTransparency false in
/-- The remaining side of a compatible square of presentations satisfies coherence. -/
theorem presentationMap_of_three
    {X U Y V : Scheme.{u}} {S : StackInGroupoids.{u}}
    {f : (schemeStack X).toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {u₀ : (schemeStack U).toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {y : (schemeStack Y).toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {v : (schemeStack V).toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation u₀}
    {C : RelativeDmCotangentPresentation y} {D : RelativeDmCotangentPresentation v}
    (i : U ⟶ X) (j : V ⟶ Y)
    (g : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (h : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    {ei : SM i ≫ f ≅ u₀ ≫ 𝟙 S.toSchPseudofunctor}
    {ej : SM j ≫ y ≅ v ≫ 𝟙 S.toSchPseudofunctor}
    {eg : g ≫ f ≅ y ≫ 𝟙 S.toSchPseudofunctor}
    (eh : h ≫ u₀ ≅ v ≫ 𝟙 S.toSchPseudofunctor)
    (I : RelativeDmCotangentPresentationMap A B (SM i) (𝟙 S.toSchPseudofunctor) ei)
    (J : RelativeDmCotangentPresentationMap C D (SM j) (𝟙 S.toSchPseudofunctor) ej)
    (G : RelativeDmCotangentPresentationMap A C g (𝟙 S.toSchPseudofunctor) eg)
    (z : D.source.U ⟶ B.source.U) (l : D.base.U ⟶ B.base.U)
    (zs : SM z ≫ B.source.map ≅ D.source.map ≫ h)
    (lb : SM l ≫ B.base.map ≅ D.base.map ≫ 𝟙 S.toSchPseudofunctor)
    (hz : z ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap)
    (hc : z ≫ B.chartMap = D.chartMap ≫ l)
    (rx : h ≫ SM i ≅ SM j ≫ g)
    (rb : SM l ≫ SM I.baseMap ≅ SM J.baseMap ≫ SM G.baseMap)
    (he : ∀ (W : Scheme.{u}ᵒᵖ) (t : (schemeStack V).toSchPseudofunctor.obj ⟨W⟩),
      (cell W ei).hom.app ((ev W h).obj t) ≫ (cell W eh).hom.app t =
        (ev W f).map ((cell W rx).hom.app t) ≫
        (cell W eg).hom.app ((ev W (SM j)).obj t) ≫ (cell W ej).hom.app t)
    (hb : ∀ (W : Scheme.{u}ᵒᵖ) (n : (schemeStack D.base.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W lb).inv.app n ≫ (cell W I.baseComm).inv.app ((ev W (SM l)).obj n) ≫
        (ev W A.base.map).map ((cell W rb).hom.app n) =
      (cell W J.baseComm).inv.app n ≫
        (cell W G.baseComm).inv.app ((ev W (SM J.baseMap)).obj n)) :
    ∃ H : RelativeDmCotangentPresentationMap B D h (𝟙 S.toSchPseudofunctor) eh,
      H.sourceMap = z ∧ H.baseMap = l ∧ HEq H.baseComm lb := by
  refine ⟨⟨z,l,zs,lb,hc,?_⟩,rfl,rfl,HEq.rfl⟩
  apply (presentationCoherenceAt B D _ _ z l zs lb hc).mpr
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
  let w := (cell W (sq hz)).hom.app x
  let di := (cell W (sq I.chartsComm.symm)).app xr
  let dj := (cell W (sq J.chartsComm.symm)).app x
  let dg := (cell W (sq G.chartsComm.symm)).app xs
  have hi := (presentationCoherenceAt A B _ _ _ _ _ _ I.chartsComm).mp I.coherent W xr di.hom
  have hj := (presentationCoherenceAt C D _ _ _ _ _ _ J.chartsComm).mp J.coherent W x dj.hom
  have hg := (presentationCoherenceAt A C _ _ _ _ _ _ G.chartsComm).mp G.coherent W xs dg.hom
  let thin (T : Scheme.{u}) : Quiver.IsThin ((schemeStack T).toSchPseudofunctor.obj ⟨W⟩) :=
    fun (a b : ULift.{u+1} (Discrete ((yoneda.obj T).obj W))) => inferInstanceAs (Subsingleton (a ⟶ b))
  have : IsIso w := by unfold w; infer_instance
  have key := cartesianAtlasCancelAt (ev W f) (ev W u₀) (ev W y) (ev W v)
    (ev W A.base.map) (ev W B.base.map) (ev W C.base.map) (ev W D.base.map)
    (ev W (SM i)) (ev W (SM j)) (ev W g) (ev W h)
    (ev W (SM I.baseMap)) (ev W (SM J.baseMap)) (ev W (SM G.baseMap)) (ev W (SM l))
    (cell W ei) (cell W ej) (cell W eg) (cell W eh)
    (cell W I.baseComm).symm (cell W J.baseComm).symm (cell W G.baseComm).symm (cell W lb).symm
    ((ev W A.source.map).map w) ((ev W (SM A.chartMap)).map w)
    ((cell W I.sourceComm).hom.app xr) ((cell W J.sourceComm).hom.app x)
    ((cell W G.sourceComm).hom.app xs) ((cell W zs).hom.app x)
    di.hom dj.hom dg.hom δ ((cell W rx).hom.app _) ((cell W rb).hom.app _)
    ((cell W A.chartComm).inv.app _) ((cell W A.chartComm).inv.app _)
    ((cell W B.chartComm).inv.app xr) ((cell W C.chartComm).inv.app xs)
    ((cell W D.chartComm).inv.app x) ((cell W A.chartComm).inv.naturality w).symm (he W _) (hb W _)
      (by simpa only [Iso.symm_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using! hi)
      (by simpa only [Iso.symm_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using! hj)
      (by simpa only [Iso.symm_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using! hg)
  simpa only [Iso.symm_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using! key
end HodgeAtoms.Stack.CotangentLocal
