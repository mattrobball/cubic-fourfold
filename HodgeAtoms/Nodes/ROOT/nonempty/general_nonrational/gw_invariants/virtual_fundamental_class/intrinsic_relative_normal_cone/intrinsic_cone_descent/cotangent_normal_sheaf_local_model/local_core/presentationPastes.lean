module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasCubeCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_to_stack_module.ringed_iso_formal
public noncomputable section
namespace HodgeAtoms.Stack.CotangentLocal
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry CategoryTheory.Sheaf
open SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
attribute [local irreducible] ringedInverseImage relativeCechDiagram relativeCechAlgebraicSpaceModels strictifyRepresentedDiagram SimplicialSpaceEtaleSite.pullbackFunctor relativeCotangentAugmentation inducedEtaleRingedToposMorphism SimplicialSpaceEtaleSite.ringedToposMorphism SimplicialSpaceEtaleSite.structureSheaf
set_option cleanup.letToHave false in
/-- For a coherent square of relative presentations of stacks with thin target over the same stack,
the augmentation cells paste with the canonical comparison of direct images. -/
theorem presentationSquarePastes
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
    (hS : IsAlgebraicStack S) (e : h ≫ i ≅ j ≫ g)
    (thin : ∀ T, Quiver.IsThin (X.toSchPseudofunctor.obj T)) (ha : H.sourceMap ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap) :
    let pI := relativeCechSquareSourceMap hX.isAlgebraicStack hU.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 U.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable U) i i (unitCell i)
      A.source B.source I.sourceMap I.sourceComm
    let ηI := inducedEtaleRingedToposMorphism i hX hU
    let pJ := relativeCechSquareSourceMap hY.isAlgebraicStack hV.isAlgebraicStack (𝟙 Y.toSchPseudofunctor) (𝟙 V.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) (stackIdentity_isRepresentable V) j j (unitCell j)
      C.source D.source J.sourceMap J.sourceComm
    let ηJ := inducedEtaleRingedToposMorphism j hY hV
    let pG := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) g g (unitCell g)
      A.source C.source G.sourceMap G.sourceComm
    let ηG := inducedEtaleRingedToposMorphism g hX hY
    let pH := relativeCechSquareSourceMap hU.isAlgebraicStack hV.isAlgebraicStack (𝟙 U.toSchPseudofunctor) (𝟙 V.toSchPseudofunctor)
      (stackIdentity_isRepresentable U) (stackIdentity_isRepresentable V) h h (unitCell h)
      B.source D.source H.sourceMap H.sourceComm
    let ηH := inducedEtaleRingedToposMorphism h hU hV
    let εA := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source hX
    let εB := relativeCotangentAugmentation hU.isAlgebraicStack (𝟙 U.toSchPseudofunctor) (stackIdentity_isRepresentable U) B.source hU
    let εC := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) C.source hY
    let εD := relativeCotangentAugmentation hV.isAlgebraicStack (𝟙 V.toSchPseudofunctor) (stackIdentity_isRepresentable V) D.source hV
    let cI : RingedToposMorphism.Iso (εA.comp (R pI)) (ηI.comp εB) := (I.totalSquares hX hU hS hS).2.choose_spec.choose_spec.choose
    let cJ : RingedToposMorphism.Iso (εC.comp (R pJ)) (ηJ.comp εD) := (J.totalSquares hY hV hS hS).2.choose_spec.choose_spec.choose
    let cG : RingedToposMorphism.Iso (εA.comp (R pG)) (ηG.comp εC) := (G.totalSquares hX hY hS hS).2.choose_spec.choose_spec.choose
    let cH : RingedToposMorphism.Iso (εB.comp (R pH)) (ηH.comp εD) := (H.totalSquares hU hV hS hS).2.choose_spec.choose_spec.choose
    let top : RingedToposMorphism.Iso (ηI.comp ηH) (ηG.comp ηJ) := (ringedToposIsoSymm (etaleRingedToposCompositionIso i h hX hU hV)).trans
      ((etaleRingedToposTwoCellIso (f := h ≫ i) (g := j ≫ g) hX hV e).trans (etaleRingedToposCompositionIso g j hX hY hV))
    ∀ (w : pH ≫ pI = pJ ≫ pG),
    let sq : RingedToposMorphism.Iso ((R pI).comp (R pH)) ((R pG).comp (R pJ)) :=
      (ringedToposMorphism_square_iso pI pH pG pJ w).choose
    ∃
      (cube : RingedToposMorphism.Iso (ηI.comp (ηH.comp εD)) ((ηG.comp εC).comp (R pJ))),
      RingedToposChartCellPastes (F := ηI) (Fm := R pI) (F' := R pJ) (p₁ := εB) (p₂ := R pH)
        (q₁ := εA) (q₂ := R pG) cube (ringedToposIsoSymm cI) sq (ringedToposIsoSymm cH) (ringedToposIsoSymm cG) ∧
      RingedToposChartCellPastes (F := ηI) (Fm := ηJ) (F' := R pJ) (p₁ := ηH) (p₂ := εD)
        (q₁ := ηG) (q₂ := εC) cube top (ringedToposIsoSymm cJ)
        ((ringedToposIsoSymm cH).trans cH) ((ringedToposIsoSymm cG).trans cG) := by
  intro pI ηI pJ ηJ pG ηG pH ηH εA εB εC εD cI cJ cG cH top wp
  have tI := (I.totalSquares hX hU hS hS).2
  have tJ := (J.totalSquares hY hV hS hS).2
  have tG := (G.totalSquares hX hY hS hS).2
  have tH := (H.totalSquares hU hV hS hS).2
  intro sq
  have hsq := (ringedToposMorphism_square_iso pI pH pG pJ wp).choose_spec
  refine (atlasSquare_cube_cell hU hX hV hY thin A.source B.source C.source D.source
    I.sourceComm J.sourceComm H.sourceComm G.sourceComm ha e wp sq hsq
    tH.choose_spec.choose cH tH.choose_spec.choose_spec.choose_spec
    tI.choose_spec.choose tJ.choose_spec.choose tG.choose_spec.choose
    cI (ringedToposIsoSymm cI) cJ (ringedToposIsoSymm cJ) cG
    (ringedToposIsoSymm_alpha _) (ringedToposIsoSymm_alpha _) tI.choose_spec.choose_spec.choose_spec
    tJ.choose_spec.choose_spec.choose_spec tG.choose_spec.choose_spec.choose_spec).elim fun cube hc => ?_
  refine ⟨cube, hc.2, ?_⟩
  · rw [ringedIsoSymm_trans, ringedIsoSymm_trans]
    exact hc.1
end HodgeAtoms.Stack.CotangentLocal
