module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasThree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasBase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasPull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cechBase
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
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
set_option backward.isDefEq.respectTransparency false in
/-- A square of maps of schemes over a stack lifts to a square of presentations
when the first immersion lift is Cartesian with invertible base map. -/
theorem cartesianPresentationSquare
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
    (rx : h ≫ SM i ≅ SM j ≫ g)
    (he : ∀ (W : Scheme.{u}ᵒᵖ) (t : (schemeStack V).toSchPseudofunctor.obj ⟨W⟩),
      (cell W ei).hom.app ((ev W h).obj t) ≫ (cell W eh).hom.app t =
        (ev W f).map ((cell W rx).hom.app t) ≫
        (cell W eg).hom.app ((ev W (SM j)).obj t) ≫ (cell W ej).hom.app t)
    [IsIso I.baseMap]
    (hc : IsTwoCartesian B.source.map (schemeStackMap I.sourceMap) (schemeStackMap i) A.source.map) :
    ∃ H : RelativeDmCotangentPresentationMap B D h (𝟙 S.toSchPseudofunctor) eh,
      H.sourceMap ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap ∧
      H.baseMap ≫ I.baseMap = J.baseMap ≫ G.baseMap ∧
      ∀ hS : IsAlgebraicStack S,
      let idS := 𝟙 S.toSchPseudofunctor
      let hs := stackIdentity_isRepresentable S
      relativeCechSquareSourceMap hS hS idS idS hs hs idS idS (unitCell idS) B.base D.base H.baseMap H.baseComm ≫
        relativeCechSquareSourceMap hS hS idS idS hs hs idS idS (unitCell idS) A.base B.base I.baseMap I.baseComm =
      relativeCechSquareSourceMap hS hS idS idS hs hs idS idS (unitCell idS) C.base D.base J.baseMap J.baseComm ≫
        relativeCechSquareSourceMap hS hS idS idS hs hs idS idS (unitCell idS) A.base C.base G.baseMap G.baseComm := by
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
  obtain ⟨lb, hb⟩ := atlasBaseCompletion A.base.map B.base.map C.base.map D.base.map
    (SM I.baseMap) (SM J.baseMap) (SM G.baseMap) (SM l) I.baseComm J.baseComm G.baseComm rb
  have lift : ∃ z : D.source.U ⟶ B.source.U, Nonempty
      (SM z ≫ B.source.map ≅ D.source.map ≫ h) ∧ z ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap := by
    as_aux_lemma =>
      let x : (schemeStack D.source.U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := D.source.map ≫ h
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
      let e := outer A.source.map C.source.map D.source.map (SM i) (SM j) g h
        (SM J.sourceMap) (SM G.sourceMap) (SM y') rx J.sourceComm G.sourceComm
        (eqToIso (schemeStackMap_comp_eq J.sourceMap G.sourceMap).symm)
      exact cartesianAtlasSquare i I.sourceMap B.source.map A.source.map hc x y' e
  obtain ⟨z, ⟨zs⟩, hz⟩ := lift
  have hz' : z ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap := hz
  have hd : z ≫ B.chartMap = D.chartMap ≫ l := by
    apply (cancel_mono I.baseMap).mp
    rw [Category.assoc, Category.assoc, hl, ← I.chartsComm, ← Category.assoc, hz',
      Category.assoc, G.chartsComm, ← Category.assoc, J.chartsComm, Category.assoc]
  refine (presentationMap_of_three i j g h eh I J G z l zs lb hz' hd rx rb he hb).elim ?_
  rintro H ⟨hs, hb', hcomm⟩
  refine ⟨H, by rw [hs, hz'], by rw [hb', hl], ?_⟩
  intro hS
  clear_value l
  subst l
  cases eq_of_heq hcomm
  exact cechBaseSquare hS A.base B.base C.base D.base I.baseComm J.baseComm G.baseComm
    H.baseComm rb hb

end HodgeAtoms.Stack.CotangentLocal
