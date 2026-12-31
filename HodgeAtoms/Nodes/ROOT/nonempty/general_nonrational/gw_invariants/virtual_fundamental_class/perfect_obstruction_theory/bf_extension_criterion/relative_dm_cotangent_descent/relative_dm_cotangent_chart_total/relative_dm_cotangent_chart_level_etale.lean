module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_source_map_exists_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_augmentation_lift_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_coherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- At each semisimplicial degree `n` and for each equality witnessing commutativity of
the induced Čech square, the composite target augmentation `V'_n → V → S` is
representable smooth, there is an invertible 2-morphism between the base Čech map
followed by the target augmentation and `π' ≫ v`, and the induced map of
algebraic spaces `U'_n → U_n ×_{V_n} V'_n` is étale. -/
@[blueprint "relative_dm_cotangent_chart_level_etale"]
theorem relativeDmCotangentChart_level_etale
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
    {B : RelativeDmCotangentPresentation (schemeStackMap g)}
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S)
      (X' := schemeStack U) (S' := schemeStack V) A B
      (a.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)) v
      (Bicategory.associator (B := SchPseudofunctor.{u}) a (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a (twoFibreProductComm.{u, u + 1} f v) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) a (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) v).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hg v))
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idU : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idV : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdU := stackIdentity_isRepresentable (schemeStack U)
    let hIdS := stackIdentity_isRepresentable S
    let hIdV := stackIdentity_isRepresentable (schemeStack V)
    let gp := a.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)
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
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    let π' := relativeCechSourceAugmentation hV idV hIdV B.base n
    ∀ (hw : p.app n ≫ d.app n = d'.app n ≫ q.app n),
      let Z : AlgSpace.{u} :=
        ⟨pullback (d.app n).hom (q.app n).hom,
          isAlgebraicSpace_pullback (d.app n).hom (q.app n).hom
            ((relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.1).property
            ((relativeCechAlgebraicSpaceModels hV idV hIdV B.base n).1.1).property
            ((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.1).property⟩
      let lift :
          (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idU B.source.map)
            (fun m => (relativeCechAlgebraicSpaceModels hU.isAlgebraicStack idU hIdU B.source m).1.1)
            (fun m => (relativeCechAlgebraicSpaceModels hU.isAlgebraicStack idU hIdU B.source m).1.2)).obj n ⟶ Z :=
        ObjectProperty.homMk (pullback.lift (p.app n).hom (d'.app n).hom
          (congrArg InducedCategory.Hom.hom hw))
      IsRepresentableWith (HoldsViaSome @Smooth) (π'.vcomp v) ∧
      Nonempty (HodgeAtoms.Stack.ofPresheafHom (q.app n).hom ≫ π ≅
        π'.vcomp v) ∧
      IsEtaleSpaceHom lift := by
  dsimp only
  intro hw
  have hqiso := relativeCechSquareSourceAugmentationCell hS hV (𝟙 S.toSchPseudofunctor)
    (𝟙 (schemeStack V).toSchPseudofunctor) (stackIdentity_isRepresentable S)
    (stackIdentity_isRepresentable (schemeStack V)) v v
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) v).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) v).symm)
    A.base B.base P.baseMap P.baseComm n
  refine ⟨?_, ⟨hqiso⟩, ?_⟩
  · exact compositionRepresentableSmooth _
      v (relativeDmCotangentPresentation_cechTarget_smooth hV B.base n) hv
  · obtain ⟨rA, er1, er2, hrA, hrAComm⟩ :=
      cechSourceAugmentation_lift_etale hX.isAlgebraicStack hS A n
    obtain ⟨rB, hrB, ⟨erB₂⟩, ⟨erB₁⟩⟩ :=
      relativeDmCotangentPresentation_cechSourceMap_exists_fst hU.isAlgebraicStack hV B n
    have hThin (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        ∀ {x y : (schemeStack V).toSchPseudofunctor.obj T} (s t : x ⟶ y), s = t := by
      rw [schemeStack_toSchPseudofunctor]
      intro x y s t
      exact Discrete.hom_eq
    obtain ⟨amap, hamap, ea1, ea2, hA⟩ := relativeDmCotangentChart_level_source
      hX hS v hv hU hV a ha g hg P n rB hrB erB₁ erB₂ (by
        ext T x
        exact hThin T _ _)
    obtain ⟨c, hc, ec1, ec2, hC⟩ := relativeDmCotangentChart_level_target
      hX hS v hv hU hV a ha g hg P n rA hrA er1 er2 hrAComm
    obtain ⟨e⟩ := relativeDmCotangentChart_level_coherent
      hX hS v hv hU hV a ha g hg P n hw amap c ea1 ea2 ec1 ec2 hA hC
    exact isEtaleSpaceHom_of_stackMaps_repEtale _ amap c e hamap hc

end HodgeAtoms.Stack
