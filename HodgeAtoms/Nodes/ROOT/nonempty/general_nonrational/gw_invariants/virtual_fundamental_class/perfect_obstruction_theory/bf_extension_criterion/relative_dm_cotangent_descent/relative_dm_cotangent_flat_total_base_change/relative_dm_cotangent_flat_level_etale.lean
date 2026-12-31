module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.relative_dm_cotangent_flat_level_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.relative_dm_cotangent_flat_level_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.relative_dm_cotangent_flat_level_coherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_augmentation_lift_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.equivalence_hom_repr_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- At each semisimplicial degree `n` and for each equality witnessing
commutativity of the induced Čech square, the induced map of algebraic
spaces `U'_n → U_n ×_{V_n} V'_n` is étale, when the presentation map lifts
a 2-Cartesian square of algebraic stacks. -/
@[blueprint "relative_dm_cotangent_flat_level_etale"]
theorem relativeDmCotangentFlat_level_etale
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (hX : IsAlgebraicStack X) (hX' : IsAlgebraicStack X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (hcart : HodgeAtoms.IsTwoCartesianWithCell f h g f' e)
    {A : RelativeDmCotangentPresentation f}
    {A' : RelativeDmCotangentPresentation f'}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let p := relativeCechSquareSourceMap hX hX'
      idX idX' hIdX hIdX' g g cellX A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX' idS' idX'
      hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
    ∀ (hw : p.app n ≫ d.app n = d'.app n ≫ q.app n),
      let Z : AlgSpace.{u} :=
        ⟨pullback (d.app n).hom (q.app n).hom,
          isAlgebraicSpace_pullback (d.app n).hom (q.app n).hom
            ((relativeCechAlgebraicSpaceModels hX idX hIdX A.source n).1.1).property
            ((relativeCechAlgebraicSpaceModels hS' idS' hIdS' A'.base n).1.1).property
            ((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.1).property⟩
      let lift :
          (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX' A'.source.map)
            (fun m => (relativeCechAlgebraicSpaceModels hX' idX' hIdX' A'.source m).1.1)
            (fun m => (relativeCechAlgebraicSpaceModels hX' idX' hIdX' A'.source m).1.2)).obj n ⟶ Z :=
        ObjectProperty.homMk (pullback.lift (p.app n).hom (d'.app n).hom
          (congrArg InducedCategory.Hom.hom hw))
      IsEtaleSpaceHom lift := by
  intro idX idX' idS idS' hIdX hIdX' hIdS hIdS' cellX cellS cellF cellF'
    p q d d' hw Z lift
  obtain ⟨Q, hapex, hfst, hsnd, hcomm⟩ :=
    HodgeAtoms.IsTwoCartesianWithCell.exists_square hcart
  have key : ∀ {Y : SchPseudofunctor.{u}} (Q : TwoCartesianSquare f h)
      (k : Y ⟶ X.toSchPseudofunctor) (p : Y ⟶ S'.toSchPseudofunctor)
      (ha : Q.apex = Y) (hk : HEq Q.fst k) (hp : HEq Q.snd p)
      (e0 : k ≫ f ≅ p ≫ h), HEq Q.comm e0 →
      (TwoCartesianSquareAt.mk Q ha hk hp).comm = e0 := by
    intro Y Q k p ha hk hp e0 hce
    subst ha
    cases eq_of_heq hk
    cases eq_of_heq hp
    have hcc : Q.comm = e0 := eq_of_heq hce
    subst hcc
    exact TwoCartesianSquareAt.comm_mk_self Q rfl HEq.rfl HEq.rfl
  have hcommEq : (TwoCartesianSquareAt.mk Q hapex hfst hsnd).comm = e :=
    key Q g f' hapex hfst hsnd e hcomm
  have hach : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h g f' e) := by
    have hEquiv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h g f' e).app b).toFunctor.IsEquivalence := by
      intro b
      have h := twoCartesianSquareAt_lift_app_isEquivalence Q g f' hapex hfst hsnd b
      rw [hcommEq] at h
      exact h
    haveI := hEquiv
    have hrep := equivalenceHom_reprEtale
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h g f' e).equivalenceOfIsEquivalence
      (fun T => X'.isGroupoid T)
      (by intro T; haveI := X'.isGroupoid T; haveI := S'.isGroupoid T; infer_instance)
    rwa [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at hrep
  obtain ⟨rA, er1, er2, hrA, hrAComm⟩ := cechSourceAugmentation_lift_etale hX hS A n
  obtain ⟨rB, erB₁, erB₂, hrB, hrBComm⟩ := cechSourceAugmentation_lift_etale hX' hS' A' n
  obtain ⟨c, hc, ec1, ec2, hC⟩ :=
    relativeDmCotangentFlat_level_target hX hS hS' P n rA hrA er1 er2 hrAComm
  obtain ⟨amap, hamap, ea1, ea2, hA⟩ :=
    relativeDmCotangentFlat_level_source hX hX' hS hS' hach P n rB hrB erB₁ erB₂ hrBComm
  obtain ⟨eiso⟩ := relativeDmCotangentFlat_level_coherent hX hX' hS hS' P n hw
    amap c ea1 ea2 ec1 ec2 hA hC
  exact isEtaleSpaceHom_of_stackMaps_repEtale _ amap c eiso hamap hc

end HodgeAtoms.Stack
