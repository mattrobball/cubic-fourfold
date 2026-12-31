module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicial_cotangent_base_change_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_smooth_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- On total Čech sites, cotangent base change is invertible for a compatible
lift of the square of a smooth base chart and a representable étale source chart. -/
@[blueprint "relative_dm_cotangent_chart_total"]
theorem relativeDmCotangentChart_totalBaseChangeIsIso
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {V : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    {U : Scheme.{u}} (hU : IsDeligneMumford (schemeStack U))
    (hV : IsAlgebraicStack (schemeStack V))
    (a : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack f v))
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (g : U ⟶ V)
    (hg : @Iso ((schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor)
      (Bicategory.homCategory (schemeStack U).toSchPseudofunctor
        (schemeStack V).toSchPseudofunctor)
      (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v)) (schemeStackMap g))
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation (schemeStackMap g)} :
    let p₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v
    let p₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v
    let e := Bicategory.associator (B := SchPseudofunctor.{u}) a p₁ f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a (twoFibreProductComm.{u, u + 1} f v) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) a p₂ v).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hg v
    ∀ (P : RelativeDmCotangentPresentationMap (X := X) (S := S)
        (X' := schemeStack U) (S' := schemeStack V) A B (a.vcomp p₁) v e),
      P.TotalBaseChangeIsIso hX hU hS hV := by
  intro p₁ p₂ e P
  let diagram (Z : StackInGroupoids.{u}) (hZ : IsAlgebraicStack Z)
      (att : SmoothAtlas Z.toSchPseudofunctor) :
      SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
    let models := relativeCechAlgebraicSpaceModels hZ idZ (stackIdentity_isRepresentable Z) att
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idZ att.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let R₁ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X hX.isAlgebraicStack A.source))
  let M₁ := SheafOfModules.{u + 1} R₁
  let _ := derivedSheafLocallySmall R₁
  let _ : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  let R₂ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram (schemeStack U) hU.isAlgebraicStack B.source))
  let M₂ := SheafOfModules.{u + 1} R₂
  let _ := derivedSheafLocallySmall R₂
  let _ : HasDerivedCategory.{u + 1} M₂ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idU : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let idV : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdU := stackIdentity_isRepresentable (schemeStack U)
  let hIdS := stackIdentity_isRepresentable S
  let hIdV := stackIdentity_isRepresentable (schemeStack V)
  let gp := a.vcomp p₁
  let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) gp).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) gp).symm
  let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) v).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) v).symm
  let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
  let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap g)).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap g)).symm
  let p := relativeCechSquareSourceMap hX.isAlgebraicStack hU.isAlgebraicStack
    idX idU hIdX hIdU gp gp cellX A.source B.source P.sourceMap P.sourceComm
  let q := relativeCechSquareSourceMap hS hV idS idV hIdS hIdV v v cellS
    A.base B.base P.baseMap P.baseComm
  let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
    hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
  let d' := relativeCechSquareSourceMap hV hU.isAlgebraicStack idV idU
    hIdV hIdU (schemeStackMap g) (schemeStackMap g) cellF' B.base B.source B.chartMap B.chartComm
  have hw : p ≫ d = d' ≫ q := by
    rcases (P.totalSquares hX hU hS hV).1 with ⟨w, _⟩
    exact w
  unfold RelativeDmCotangentPresentationMap.TotalBaseChangeIsIso
  dsimp only
  refine simplicialCotangentBaseChange_isIso_of_levelwise d d' p q hw _ ?_ ?_
  · exact (conjugateIsoEquiv _ _).apply_symm_apply _
  · intro n _ _
    dsimp only
    have hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n :=
      congrArg (fun m => m.app n) hw
    let en := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
      (congrArg (fun k : _ ⟶ _ => InducedCategory.Hom.hom k) hwn)
    let hVn := algebraicSpace_isDeligneMumford ((diagram S hS A.base).obj n)
    let hU'n := algebraicSpace_isDeligneMumford ((diagram (schemeStack U) hU.isAlgebraicStack B.source).obj n)
    let θ := etaleRingedToposTwoCellIso hVn hU'n en
    obtain ⟨β, hβ, hθ⟩ := etaleRingedToposTwoCellIso_toGeometricIso hVn hU'n en
    obtain ⟨δn, hδn⟩ :=
      simplicialSpaceEtaleDegreeRingedSquareIso d d' p q hw n θ
    refine ⟨δn, θ, β, hβ, congrArg (fun e => e.alpha) hθ, hδn, ?_⟩
    obtain ⟨hπ, r, hr, hrSnd⟩ :=
      relativeDmCotangentPresentation_cechLevel_etale hX hS A n
    obtain ⟨hπ', hq, hlift⟩ :=
      relativeDmCotangentChart_level_etale hX hS v hv hU hV a ha g hg P n hwn
    exact algSpaceCotangentBaseChange_isIso_of_smoothBase_etaleSource hX hS
      (d.app n) (d'.app n) (p.app n) (q.app n) hwn
      (relativeCechSourceAugmentation hS idS hIdS A.base n)
      ((relativeCechSourceAugmentation hV idV hIdV B.base n).vcomp v)
      hπ hπ' hq r hr hrSnd hlift δn hδn

end HodgeAtoms.Stack
