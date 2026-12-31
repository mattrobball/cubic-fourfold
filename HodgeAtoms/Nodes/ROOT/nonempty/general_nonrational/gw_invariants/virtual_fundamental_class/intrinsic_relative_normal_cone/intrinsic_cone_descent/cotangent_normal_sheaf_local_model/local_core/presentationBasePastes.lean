module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.simplicialPastes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public noncomputable section
namespace HodgeAtoms.Stack.CotangentLocal
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
open SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
attribute [local irreducible] ringedInverseImage relativeCechDiagram relativeCechAlgebraicSpaceModels strictifyRepresentedDiagram SimplicialSpaceEtaleSite.pullbackFunctor relativeCotangentAugmentation inducedEtaleRingedToposMorphism SimplicialSpaceEtaleSite.ringedToposMorphism SimplicialSpaceEtaleSite.structureSheaf
set_option cleanup.letToHave false in
/-- The base ring maps chosen by the four total squares agree after
transport by the canonical comparison of a commuting source Čech square. -/
theorem presentationBasePastes
    {X U Y V : StackInGroupoids.{u}} {S : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {u₀ : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {y : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {v : V.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation u₀}
    {C : RelativeDmCotangentPresentation y} {D : RelativeDmCotangentPresentation v}
    (i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (j : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : V.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    {ei : i ≫ f ≅ u₀ ≫ 𝟙 S.toSchPseudofunctor}
    {ej : j ≫ y ≅ v ≫ 𝟙 S.toSchPseudofunctor}
    {eg : g ≫ f ≅ y ≫ 𝟙 S.toSchPseudofunctor}
    (eh : h ≫ u₀ ≅ v ≫ 𝟙 S.toSchPseudofunctor)
    (I : RelativeDmCotangentPresentationMap A B i (𝟙 S.toSchPseudofunctor) ei)
    (J : RelativeDmCotangentPresentationMap C D j (𝟙 S.toSchPseudofunctor) ej)
    (G : RelativeDmCotangentPresentationMap A C g (𝟙 S.toSchPseudofunctor) eg)
    (H : RelativeDmCotangentPresentationMap B D h (𝟙 S.toSchPseudofunctor) eh)
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (hV : IsDeligneMumford V)
    (hS : IsAlgebraicStack S) :
    let b := 𝟙 S.toSchPseudofunctor
    let hs := stackIdentity_isRepresentable S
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
    let qJ := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) C.base D.base J.baseMap J.baseComm
    let qG := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) A.base C.base G.baseMap G.baseComm
    let qH := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) B.base D.base H.baseMap H.baseComm
    let dA := relativeCechSquareSourceMap hS hX.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      f f (unitCell f) A.base A.source A.chartMap A.chartComm
    let dB := relativeCechSquareSourceMap hS hU.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      u₀ u₀ (unitCell u₀) B.base B.source B.chartMap B.chartComm
    let dC := relativeCechSquareSourceMap hS hY.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      y y (unitCell y) C.base C.source C.chartMap C.chartComm
    let dD := relativeCechSquareSourceMap hS hV.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
      v v (unitCell v) D.base D.source D.chartMap D.chartComm
    let δI : RingedToposMorphism.Iso ((R dA).comp (R pI)) ((R qI).comp (R dB)) :=
      (I.totalSquares hX hU hS hS).1.choose_spec.choose
    let δJ : RingedToposMorphism.Iso ((R dC).comp (R pJ)) ((R qJ).comp (R dD)) :=
      (J.totalSquares hY hV hS hS).1.choose_spec.choose
    let δG : RingedToposMorphism.Iso ((R dA).comp (R pG)) ((R qG).comp (R dC)) :=
      (G.totalSquares hX hY hS hS).1.choose_spec.choose
    let δH : RingedToposMorphism.Iso ((R dB).comp (R pH)) ((R qH).comp (R dD)) :=
      (H.totalSquares hU hV hS hS).1.choose_spec.choose
    qH ≫ qI = qJ ≫ qG →
    ∀ (w : pH ≫ pI = pJ ≫ pG),
    let sq : RingedToposMorphism.Iso ((R pI).comp (R pH)) ((R pG).comp (R pJ)) :=
      (ringedToposMorphism_square_iso pI pH pG pJ w).choose
    let Z := (ringedInverseImage (R dA).geometric).obj (SimplicialSpaceEtaleSite.structureSheaf _)
    ((inverseImageCompositionComparison (R pI).geometric (R pH).geometric).inv.app Z ≫
      (inverseImageTwoMorphismComparison sq.toGeometricIso).hom.app Z ≫
      (inverseImageCompositionComparison (R pG).geometric (R pJ).geometric).hom.app Z ≫
      (ringedInverseImage (R pJ).geometric).map (squareBaseRingMap (R dA) (R dC) (R qG) (R pG) δG).1) ≫
        (squareBaseRingMap (R dC) (R dD) (R qJ) (R pJ) δJ).1 =
      (ringedInverseImage (R pH).geometric).map (squareBaseRingMap (R dA) (R dB) (R qI) (R pI) δI).1 ≫
        (squareBaseRingMap (R dB) (R dD) (R qH) (R pH) δH).1 := by
  intro b hs pI pJ pG pH qI qJ qG qH dA dB dC dD δI δJ δG δH hq wp sq
  have tI := I.totalSquares hX hU hS hS
  have tJ := J.totalSquares hY hV hS hS
  have tG := G.totalSquares hX hY hS hS
  have tH := H.totalSquares hU hV hS hS
  have hsq := (ringedToposMorphism_square_iso pI pH pG pJ wp).choose_spec
  exact simplicialSquarePastes dA dB dC dD pI pH pG pJ qI qH qG qJ
      tI.1.choose tH.1.choose tG.1.choose tJ.1.choose wp hq
      δI tI.1.choose_spec.choose_spec δH tH.1.choose_spec.choose_spec
      δG tG.1.choose_spec.choose_spec δJ tJ.1.choose_spec.choose_spec sq hsq
end HodgeAtoms.Stack.CotangentLocal
