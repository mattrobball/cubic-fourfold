module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.simplicialPastes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_atlas_source_paste
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_coherence_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public noncomputable section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
open SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
attribute [local irreducible] ringedInverseImage relativeCechDiagram relativeCechAlgebraicSpaceModels strictifyRepresentedDiagram SimplicialSpaceEtaleSite.pullbackFunctor relativeCotangentAugmentation inducedEtaleRingedToposMorphism SimplicialSpaceEtaleSite.ringedToposMorphism SimplicialSpaceEtaleSite.structureSheaf
attribute [local instance] CategoryTheory.uliftCategory
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
/-- The pointwise base relation identifies the two pastings after the unitor. -/
theorem coneSpecialization_cechCell
    {S T A₀ B₀ C₀ D₀ : SchPseudofunctor.{u}}
    (k : T ⟶ S) (A : A₀ ⟶ S) (B : B₀ ⟶ S) (C : C₀ ⟶ T) (D : D₀ ⟶ T)
    {i : B₀ ⟶ A₀} {j : D₀ ⟶ C₀} {g : C₀ ⟶ A₀} {h : D₀ ⟶ B₀}
    {m : D₀ ⟶ A₀} (s : m ≅ j ≫ g)
    (ei : i ≫ A ≅ B ≫ 𝟙 S)
    (ej : j ≫ C ≅ D ≫ 𝟙 T)
    (eg : g ≫ A ≅ C ≫ k)
    (eh : h ≫ B ≅ D ≫ k)
    (rb : h ≫ i ≅ j ≫ g)
    (hba : ∀ (W : Scheme.{u}ᵒᵖ) (n : D₀.obj ⟨W⟩),
      (cell W eh).inv.app n ≫ (cell W ei).inv.app ((ev W (h)).obj n) ≫
        (ev W A).map ((cell W rb).hom.app n) =
      (ev W k).map ((cell W ej).inv.app n) ≫
        (cell W eg).inv.app ((ev W (j)).obj n)) :
  let b := 𝟙 S
  let b' := 𝟙 T
  let t := s ≪≫ rb.symm
  let r : m ≫ A ≅ D ≫ k ≫ b :=
    ((((whiskerRightIso (B := SchPseudofunctor.{u}) t A ≪≫
    (α_ _ _ _)) ≪≫ whiskerLeftIso (h) ei) ≪≫
    (α_ _ _ _).symm) ≪≫ whiskerRightIso eh b) ≪≫ (α_ _ _ _)
  let uK : k ≫ b ≅ b' ≫ k := unitCell k
  let r' := r ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) D uK
  r' = ((((whiskerRightIso (B := SchPseudofunctor.{u}) s A ≪≫
    (α_ _ _ _)) ≪≫ whiskerLeftIso (j) eg) ≪≫
    (α_ _ _ _).symm) ≪≫ whiskerRightIso ej k) ≪≫ (α_ _ _ _) := by
  intro b b' t r uK r'
  apply (show Function.Injective (fun e : m ≫ A ≅ D ≫ b' ≫ k => e.symm) from fun a b hab => congrArg CategoryTheory.Iso.symm hab)
  apply Iso.ext
  ext F x : 4
  let W := F.as
  have key := hba W x
  simp only [Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom] at key
  change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ (eh.inv.as.app ⟨W⟩).toNatTrans.app x ≫
    𝟙 _ ≫ (ei.inv.as.app ⟨W⟩).toNatTrans.app ((ev W (h)).obj x) ≫
    𝟙 _ ≫ (ev W A).map ((rb.hom.as.app ⟨W⟩).toNatTrans.app x ≫
      (s.inv.as.app ⟨W⟩).toNatTrans.app x) =
    𝟙 _ ≫ (ev W k).map ((ej.inv.as.app ⟨W⟩).toNatTrans.app x) ≫
    𝟙 _ ≫ (eg.inv.as.app ⟨W⟩).toNatTrans.app ((ev W (j)).obj x) ≫
    𝟙 _ ≫ (ev W A).map ((s.inv.as.app ⟨W⟩).toNatTrans.app x)
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Functor.map_comp]
  erw [← Category.assoc ((ei.inv.as.app ⟨W⟩).toNatTrans.app ((ev W h).obj x)),
    ← Category.assoc, key, Category.assoc]
  rfl

/-- Compatible squares of smooth atlas maps over a base change commute on Čech nerves. -/
theorem coneSpecialization_cechBase
    {S T : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (hT : IsAlgebraicStack T)
    (k : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (A B : SmoothAtlas S.toSchPseudofunctor) (C D : SmoothAtlas T.toSchPseudofunctor)
    {i : B.U ⟶ A.U} {j : D.U ⟶ C.U} {g : C.U ⟶ A.U} {h : D.U ⟶ B.U}
    (ei : SM i ≫ A.map ≅ B.map ≫ 𝟙 S.toSchPseudofunctor)
    (ej : SM j ≫ C.map ≅ D.map ≫ 𝟙 T.toSchPseudofunctor)
    (eg : SM g ≫ A.map ≅ C.map ≫ k)
    (eh : SM h ≫ B.map ≅ D.map ≫ k)
    (rb : SM h ≫ SM i ≅ SM j ≫ SM g)
    (hba : ∀ (W : Scheme.{u}ᵒᵖ) (n : (schemeStack D.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W eh).inv.app n ≫ (cell W ei).inv.app ((ev W (SM h)).obj n) ≫
        (ev W A.map).map ((cell W rb).hom.app n) =
      (ev W k).map ((cell W ej).inv.app n) ≫
        (cell W eg).inv.app ((ev W (SM j)).obj n)) :
    let b := 𝟙 S.toSchPseudofunctor
    let hs := stackIdentity_isRepresentable S
    let b' := 𝟙 T.toSchPseudofunctor
    let ht := stackIdentity_isRepresentable T
    let qI := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) A B i ei
    let qJ := relativeCechSquareSourceMap hT hT b' b' ht ht b' b' (unitCell b') C D j ej
    let qG := relativeCechSquareSourceMap hS hT b b' hs ht k k (unitCell k) A C g eg
    let qH := relativeCechSquareSourceMap hS hT b b' hs ht k k (unitCell k) B D h eh
    qH ≫ qI = qJ ≫ qG := by
  intro b hs b' ht qI qJ qG qH
  let m := j ≫ g
  let s : SM m ≅ SM j ≫ SM g :=
    eqToIso (schemeStackMap_comp_eq j g)
  let t := s ≪≫ rb.symm
  let r : SM m ≫ A.map ≅ D.map ≫ k ≫ b :=
    ((((whiskerRightIso (B := SchPseudofunctor.{u}) t A.map ≪≫
    (α_ _ _ _)) ≪≫ whiskerLeftIso (SM h) ei) ≪≫
    (α_ _ _ _).symm) ≪≫ whiskerRightIso eh b) ≪≫ (α_ _ _ _)
  let uK : k ≫ b ≅ b' ≫ k := unitCell k
  let r' := r ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) D.map uK
  have first := relativeCechAtlasSource_paste hS hS hT b k A B D
    ei eh r t rfl
  have second := relativeCechAtlasSource_paste hS hT hT k b' A C D
    eg ej r' s (coneSpecialization_cechCell k A.map B.map C.map D.map s ei ej eg eh rb hba)
  refine first.symm.trans (Eq.trans ?_ second)
  obtain ⟨_, v₁⟩ := relativeCechSquareSourceMap_hasPoints hS hT b b' hs ht
    (k ≫ b) (k ≫ b) (unitCell (k ≫ b)) A D m r
  obtain ⟨_, v₂⟩ := relativeCechSquareSourceMap_hasPoints hS hT b b' hs ht
    (b' ≫ k) (b' ≫ k) (unitCell (b' ≫ k)) A D m r'
  have compat : whiskerRightIso (B := SchPseudofunctor.{u}) uK b ≪≫ (unitCell (b' ≫ k)) =
      (unitCell (k ≫ b)) ≪≫ whiskerLeftIso b' uK := by
    apply Iso.ext
    exact CategoryTheory.Bicategory.rightUnitor_trans_leftUnitor_symm_naturality uK.hom
  have v₁' := RelativeDmCotangentPresentationMap.relativeCechSquareHasPoints_whiskerLeft
    (hS := hS) (hS' := hT) (α := uK) (β := uK) (hcomm := compat) (e := r) v₁
  exact (relativeCechSquareHasPoints_unique hS hT b b' hs ht
    (b' ≫ k) (b' ≫ k) (unitCell (b' ≫ k)) A D m r' v₁' v₂).1

set_option cleanup.letToHave false in
/-- The square of refined closed charts induces a compatible square on Čech base rings. -/
theorem coneSpecialization_cechSquare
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
    {eh : h ≫ u₀ ≅ v ≫ k}
    (I : RelativeDmCotangentPresentationMap A B (i) (𝟙 S.toSchPseudofunctor) ei)
    (J : RelativeDmCotangentPresentationMap C D (j) (𝟙 T.toSchPseudofunctor) ej)
    (G : RelativeDmCotangentPresentationMap A C g k eg)
    (rx : h ≫ i ≅ j ≫ g)
    (H : RelativeDmCotangentPresentationMap B D h k eh)
    (hi : HodgeAtoms.Stack.IsClosedImmersion i) (hj : HodgeAtoms.Stack.IsClosedImmersion j)
    (hc : IsTwoCartesian B.source.map (schemeStackMap I.sourceMap) i A.source.map)
    (hcJ : IsTwoCartesian D.source.map (schemeStackMap J.sourceMap) j C.source.map)
    (wSrc : SM H.sourceMap ≫ SM I.sourceMap ≅ SM J.sourceMap ≫ SM G.sourceMap)
    (rb : SM H.baseMap ≫ SM I.baseMap ≅ SM J.baseMap ≫ SM G.baseMap)
    (E : H.sourceMap ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap)
    (_E' : H.baseMap ≫ I.baseMap = J.baseMap ≫ G.baseMap)
    (hsr : ∀ (W : Scheme.{u}ᵒᵖ) (x : (schemeStack D.source.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W I.sourceComm).hom.app ((ev W (SM H.sourceMap)).obj x) ≫
        (ev W i).map ((cell W H.sourceComm).hom.app x) ≫ (cell W rx).hom.app ((ev W D.source.map).obj x) =
      (ev W A.source.map).map ((cell W wSrc).hom.app x) ≫
        (cell W G.sourceComm).hom.app ((ev W (SM J.sourceMap)).obj x) ≫
        (ev W g).map ((cell W J.sourceComm).hom.app x))
    (hba : ∀ (W : Scheme.{u}ᵒᵖ) (n : (schemeStack D.base.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W H.baseComm).inv.app n ≫ (cell W I.baseComm).inv.app ((ev W (SM H.baseMap)).obj n) ≫
        (ev W A.base.map).map ((cell W rb).hom.app n) =
      (ev W k).map ((cell W J.baseComm).inv.app n) ≫
        (cell W G.baseComm).inv.app ((ev W (SM J.baseMap)).obj n))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (hV : IsDeligneMumford V)
    (hS : IsAlgebraicStack S) (hT : IsAlgebraicStack T) :
    let b := 𝟙 S.toSchPseudofunctor
    let hs := stackIdentity_isRepresentable S
    let b' := 𝟙 T.toSchPseudofunctor
    let ht := stackIdentity_isRepresentable T
    let PI : RelativeDmCotangentPresentation i := ⟨A.source, B.source, I.sourceMap, I.sourceComm,
      etaleCover_of_closedCartesian i hi A.source.map B.source.map (schemeStackMap I.sourceMap) I.sourceComm hc⟩
    let PJ : RelativeDmCotangentPresentation j := ⟨C.source, D.source, J.sourceMap, J.sourceComm,
      etaleCover_of_closedCartesian j hj C.source.map D.source.map (schemeStackMap J.sourceMap) J.sourceComm hcJ⟩
    ∃ hcoh,
    let K : RelativeDmCotangentPresentationMap PI PJ h g rx :=
      ⟨H.sourceMap, G.sourceMap, H.sourceComm, G.sourceComm, E, hcoh⟩
    let pI := relativeCechSquareSourceMap hX.isAlgebraicStack hU.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 U.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable U) i i (unitCell i)
      A.source B.source I.sourceMap I.sourceComm
    let pJ := relativeCechSquareSourceMap hY.isAlgebraicStack hV.isAlgebraicStack (𝟙 Y.toSchPseudofunctor) (𝟙 V.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) (stackIdentity_isRepresentable V) j j (unitCell j)
      C.source D.source J.sourceMap J.sourceComm
    let pG := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) g g (unitCell g)
      A.source C.source G.sourceMap G.sourceComm
    let pH := relativeCechSquareSourceMap hU.isAlgebraicStack hV.isAlgebraicStack (𝟙 U.toSchPseudofunctor) (𝟙 V.toSchPseudofunctor)
      (stackIdentity_isRepresentable U) (stackIdentity_isRepresentable V) h h (unitCell h)
      B.source D.source H.sourceMap H.sourceComm
    let qI := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) A.base B.base I.baseMap I.baseComm
    let qJ := relativeCechSquareSourceMap hT hT b' b' ht ht b' b' (unitCell b') C.base D.base J.baseMap J.baseComm
    let qG := relativeCechSquareSourceMap hS hT b b' hs ht k k (unitCell k) A.base C.base G.baseMap G.baseComm
    let qH := relativeCechSquareSourceMap hS hT b b' hs ht k k (unitCell k) B.base D.base H.baseMap H.baseComm
    let dA := relativeCechSquareSourceMap hS hX.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      f f (unitCell f) A.base A.source A.chartMap A.chartComm
    let dB := relativeCechSquareSourceMap hS hU.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      u₀ u₀ (unitCell u₀) B.base B.source B.chartMap B.chartComm
    let dC := relativeCechSquareSourceMap hT hY.isAlgebraicStack b' (𝟙 _) ht (stackIdentity_isRepresentable _)
      y y (unitCell y) C.base C.source C.chartMap C.chartComm
    let dD := relativeCechSquareSourceMap hT hV.isAlgebraicStack b' (𝟙 _) ht (stackIdentity_isRepresentable _)
      v v (unitCell v) D.base D.source D.chartMap D.chartComm
    let δI : RingedToposMorphism.Iso ((R dA).comp (R pI)) ((R qI).comp (R dB)) :=
      (I.totalSquares hX hU hS hS).1.choose_spec.choose
    let δJ : RingedToposMorphism.Iso ((R dC).comp (R pJ)) ((R qJ).comp (R dD)) :=
      (J.totalSquares hY hV hT hT).1.choose_spec.choose
    let δG : RingedToposMorphism.Iso ((R dA).comp (R pG)) ((R qG).comp (R dC)) :=
      (G.totalSquares hX hY hS hT).1.choose_spec.choose
    let δH : RingedToposMorphism.Iso ((R dB).comp (R pH)) ((R qH).comp (R dD)) :=
      (H.totalSquares hU hV hS hT).1.choose_spec.choose
    let sq : RingedToposMorphism.Iso ((R pI).comp (R pH)) ((R pG).comp (R pJ)) :=
      (K.totalSquares hU hV hX.isAlgebraicStack hY.isAlgebraicStack).1.choose_spec.choose
    let Z := (ringedInverseImage (R dA).geometric).obj (SimplicialSpaceEtaleSite.structureSheaf _)
    (ringedInverseImage (R pH).geometric).map (squareBaseRingMap (R dA) (R dB) (R qI) (R pI) δI).1 ≫
        (squareBaseRingMap (R dB) (R dD) (R qH) (R pH) δH).1 =
    ((inverseImageCompositionComparison (R pI).geometric (R pH).geometric).inv.app Z ≫
      (inverseImageTwoMorphismComparison sq.toGeometricIso).hom.app Z ≫
      (inverseImageCompositionComparison (R pG).geometric (R pJ).geometric).hom.app Z ≫
      (ringedInverseImage (R pJ).geometric).map (squareBaseRingMap (R dA) (R dC) (R qG) (R pG) δG).1) ≫
        (squareBaseRingMap (R dC) (R dD) (R qJ) (R pJ) δJ).1 := by
  intro b hs b' ht PI PJ
  refine ⟨?_, ?_⟩
  · apply (CotangentLocal.coneSpecialization_chartCoherenceAt PI PJ h g rx _ _ _ _ E).mpr
    intro W x δ
    let a := (cell W I.sourceComm).app ((ev W (SM H.sourceMap)).obj x)
    let c := (cell W G.sourceComm).app ((ev W (SM J.sourceMap)).obj x)
    let d := (ev W g).mapIso ((cell W J.sourceComm).app x)
    let e := (ev W A.source.map).mapIso ((cell W wSrc).app x)
    have hd : δ = (cell W wSrc).inv.app x := Subsingleton.elim _ _
    subst δ
    let l := (ev W i).map ((cell W H.sourceComm).hom.app x)
    let m := (cell W rx).hom.app ((ev W D.source.map).obj x)
    have key : a.hom ≫ l ≫ m = e.hom ≫ c.hom ≫ d.hom := hsr W x
    have goal : l ≫ m ≫ d.inv ≫ c.inv ≫ e.inv = a.inv := by
      apply (cancel_epi a.hom).mp
      erw [← Category.assoc l, ← Category.assoc, key]
      erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
        Iso.hom_inv_id, Iso.hom_inv_id]
    change l ≫ m ≫ (ev W g).map ((cell W J.sourceComm).inv.app x) ≫
      (cell W G.sourceComm).inv.app ((ev W (SM J.sourceMap)).obj x) ≫
      (ev W A.source.map).map ((cell W wSrc).inv.app x) =
      (cell W I.sourceComm).inv.app ((ev W (SM H.sourceMap)).obj x) at goal
    simp only [l,m, Cat.Hom.toNatIso_hom,
      Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv] at goal ⊢
    exact goal
  intro K pI pJ pG pH qI qJ qG qH dA dB dC dD δI δJ δG δH sq Z
  have hq : qH ≫ qI = qJ ≫ qG := by
    exact coneSpecialization_cechBase hS hT k A.base B.base C.base D.base
      I.baseComm J.baseComm G.baseComm H.baseComm rb hba
  have tK := K.totalSquares hU hV hX.isAlgebraicStack hY.isAlgebraicStack
  have wp : pH ≫ pI = pJ ≫ pG := tK.1.choose
  have tI := I.totalSquares hX hU hS hS
  have tJ := J.totalSquares hY hV hT hT
  have tG := G.totalSquares hX hY hS hT
  have tH := H.totalSquares hU hV hS hT
  have hsq := tK.1.choose_spec.choose_spec
  symm
  exact CotangentLocal.simplicialSquarePastes dA dB dC dD pI pH pG pJ qI qH qG qJ
      tI.1.choose tH.1.choose tG.1.choose tJ.1.choose wp hq
      δI tI.1.choose_spec.choose_spec δH tH.1.choose_spec.choose_spec
      δG tG.1.choose_spec.choose_spec δJ tJ.1.choose_spec.choose_spec sq hsq
end HodgeAtoms.Stack
