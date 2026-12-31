module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_map_two_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_left_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport_augmentation

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite RelativeDmCotangentPresentationMap
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a
local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

/-- **Transport of the smooth coefficient comparison, for given total squares.** Let `P` be a
map of presentations over `g₁` and `h₁`, and `P₂` its transport along 2-isomorphisms
`α : g₁ ≅ g₂` and `β : h₁ ≅ h₂`. For any total Čech maps equal to those of `P` and of `P₂`
and any witnesses `H₁`, `H₂` of their total squares, the smooth coefficient comparison built
from `H₂` is the one built from `H₁` preceded by the inverse of the derived pullback
comparison of `α`. -/
theorem bigJFixed_smooth_map_transport_of_squares
    {X S X' S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f' β) :
    let P₂ := P.transport α β e₂ hcompat
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cell₁ : g₁ ≫ idX ≅ idX' ≫ g₁ :=
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g₁).symm)
    let cell₂ : g₂ ≫ idX ≅ idX' ≫ g₂ :=
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g₂).symm)
    let cellS₁ : h₁ ≫ idS ≅ idS' ≫ h₁ :=
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) h₁).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) h₁).symm)
    let cellS₂ : h₂ ≫ idS ≅ idS' ≫ h₂ :=
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) h₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) h₂).symm)
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX hIdS hId f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f).symm)
      A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX' hIdS' hId' f' f'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f').symm)
      A'.base A'.source A'.chartMap A'.chartComm
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hId A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hId' A'.source hX'
    let η₁ := inducedEtaleRingedToposMorphism g₁ hX hX'
    let η₂ := inducedEtaleRingedToposMorphism g₂ hX hX'
    ∀ (pT₁ : _) (qT₁ : _)
      (_ : relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        idX idX' hId hId' g₁ g₁ cell₁ A.source A'.source P.sourceMap P.sourceComm = pT₁)
      (_ : relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h₁ h₁ cellS₁
        A.base A'.base P.baseMap P.baseComm = qT₁)
      (H₁ :
        (∃ (w : pT₁ ≫ d = d' ≫ qT₁)
            (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed pT₁))
              ((Ringed qT₁).comp (Ringed d'))),
            δ.toGeometricIso.beta = @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
              (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d pT₁) (Type (1)) _
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pT₁).1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (pT₁ ≫ d)).1 ≪≫
              eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
              (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
                (SimplicialSpaceEtaleSite.pullbackFunctorCompIso qT₁ d') (Type (1)) _
                (SimplicialSpaceEtaleSite.topology _)
                (SimplicialSpaceEtaleSite.topology _)
                (SimplicialSpaceEtaleSite.topology _)
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qT₁).1
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ qT₁)).1).symm) ∧
          ∃ (qAux : strictifyRepresentedDiagram
              (relativeCechDiagram.{1, 0, 0, 1} (C := Scheme.{0})
                (𝟙 X'.toSchPseudofunctor) A'.source.map)
              (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hId' A'.source n).2.1)
              (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hId' A'.source n).2.2) ⟶
              strictifyRepresentedDiagram
              (relativeCechDiagram.{1, 0, 0, 1} (C := Scheme.{0})
                (𝟙 X.toSchPseudofunctor) A.source.map)
              (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hId A.source n).2.1)
              (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hId A.source n).2.2))
            (points : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
              idX idX' hId hId' g₁ g₁ cell₁ A.source A'.source P.sourceMap P.sourceComm pT₁ qAux)
            (cmp : Sheaf.RingedToposMorphism.Iso (ε.comp (Ringed pT₁)) (η₁.comp ε')),
            relativeCechSquareAugmentationOnRepresentables hX hX'
              hX.isAlgebraicStack hX'.isAlgebraicStack idX idX' hId hId' g₁ g₁ cell₁
              A.source A'.source P.sourceMap P.sourceComm (p := pT₁) (q := qAux) points cmp
      )
      (pT₂ : _) (qT₂ : _)
      (_ : relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        idX idX' hId hId' g₂ g₂ cell₂ A.source A'.source P₂.sourceMap P₂.sourceComm = pT₂)
      (_ : relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h₂ h₂ cellS₂
        A.base A'.base P₂.baseMap P₂.baseComm = qT₂)
      (H₂ :
        (∃ (w : pT₂ ≫ d = d' ≫ qT₂)
            (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed pT₂))
              ((Ringed qT₂).comp (Ringed d'))),
            δ.toGeometricIso.beta = @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
              (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d pT₂) (Type (1)) _
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pT₂).1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (pT₂ ≫ d)).1 ≪≫
              eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
              (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
                (SimplicialSpaceEtaleSite.pullbackFunctorCompIso qT₂ d') (Type (1)) _
                (SimplicialSpaceEtaleSite.topology _)
                (SimplicialSpaceEtaleSite.topology _)
                (SimplicialSpaceEtaleSite.topology _)
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qT₂).1
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ qT₂)).1).symm) ∧
          ∃ (qAux : strictifyRepresentedDiagram
              (relativeCechDiagram.{1, 0, 0, 1} (C := Scheme.{0})
                (𝟙 X'.toSchPseudofunctor) A'.source.map)
              (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hId' A'.source n).2.1)
              (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hId' A'.source n).2.2) ⟶
              strictifyRepresentedDiagram
              (relativeCechDiagram.{1, 0, 0, 1} (C := Scheme.{0})
                (𝟙 X.toSchPseudofunctor) A.source.map)
              (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hId A.source n).2.1)
              (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hId A.source n).2.2))
            (points : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
              idX idX' hId hId' g₂ g₂ cell₂ A.source A'.source P₂.sourceMap P₂.sourceComm pT₂ qAux)
            (cmp : Sheaf.RingedToposMorphism.Iso (ε.comp (Ringed pT₂)) (η₂.comp ε')),
            relativeCechSquareAugmentationOnRepresentables hX hX'
              hX.isAlgebraicStack hX'.isAlgebraicStack idX idX' hId hId' g₂ g₂ cell₂
              A.source A'.source P₂.sourceMap P₂.sourceComm (p := pT₂) (q := qAux) points cmp
      )
      (ha : representedSmoothCech S' hS' A'.base = representedSmoothCech S hS A.base)
      (hi₁ : HEq qT₁ (𝟙 (representedSmoothCech S hS A.base)))
      (hi₂ : HEq qT₂ (𝟙 (representedSmoothCech S hS A.base)))
      (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (Str (representedSmoothCech S hS A.base)))))
      (L' : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (Str (representedSmoothCech S' hS' A'.base)))))
      (hl : HEq L' L),
      bigJFixed_smooth_map hX hX' g₂ ε ε' (Ringed pT₂) H₂.2.choose_spec.choose_spec.choose
          (Ringed d) (Ringed d') qT₂ H₂.1.choose_spec.choose ha hi₂ L L' hl =
        (dmEtaleDerivedTwoMorphism hX hX' α).inv.app _ ≫
          bigJFixed_smooth_map hX hX' g₁ ε ε' (Ringed pT₁) H₁.2.choose_spec.choose_spec.choose
            (Ringed d) (Ringed d') qT₁ H₁.1.choose_spec.choose ha hi₁ L L' hl := by
  dsimp only
  intro pT₁ qT₁ hp₁ hq₁ H₁ pT₂ qT₂ hp₂ hq₂ H₂ ha hi₁ hi₂ L L' hl
  have hpTotal : pT₁ = pT₂ := hp₁.symm.trans
    ((relativeCechSquareSourceMap_transport hX.isAlgebraicStack hX'.isAlgebraicStack
      P α β e₂ hcompat).trans hp₂)
  have hqTotal : qT₁ = qT₂ := hq₁.symm.trans
    ((relativeCechSquareBaseMap_transport hS hS' P α β e₂ hcompat).trans hq₂)
  let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable X') A'.source hX'
  let cSpec := (CategoryTheory.Sheaf.modulePullback_coherence.2.2.2.2
    (inducedEtaleRingedToposMorphism g₁ hX hX') (inducedEtaleRingedToposMorphism g₂ hX hX')
    ε' ε').1 (etaleRingedToposTwoCellIso hX hX' α)
  have hc := cSpec.choose_spec
  have hχ : HEq H₂.1.choose_spec.choose H₁.1.choose_spec.choose := by
    cases hpTotal
    cases hqTotal
    have hSquares : H₁.1 = H₂.1 := Subsingleton.elim _ _
    have hChosen : H₁.1.choose_spec.choose = H₂.1.choose_spec.choose :=
      congrArg (fun h => h.choose_spec.choose) hSquares
    exact heq_of_eq hChosen.symm
  have hAug : HEq H₂.2.choose_spec.choose_spec.choose
      (H₁.2.choose_spec.choose_spec.choose.trans cSpec.choose) := by
    have hSpecComp := augmentationOnRepresentables_transport hX hX' hS hS' P α β e₂ hcompat
      (p₁ := pT₁) (p₂ := pT₂) (q₁ := H₁.2.choose) (q₂ := H₂.2.choose)
      hpTotal H₂.2.choose_spec.choose H₁.2.choose_spec.choose_spec.choose cSpec.choose hc.1
      H₁.2.choose_spec.choose H₁.2.choose_spec.choose_spec.choose_spec
    have hSpec₂ := H₂.2.choose_spec.choose_spec.choose_spec
    have heq := relativeCechSquareAugmentationOnRepresentables_unique hX hX'
      hX.isAlgebraicStack hX'.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable X)
      (stackIdentity_isRepresentable X') g₂ g₂
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g₂).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g₂).symm)
      A.source A'.source (P.transport α β e₂ hcompat).sourceMap
      (P.transport α β e₂ hcompat).sourceComm
      H₂.2.choose_spec.choose hSpec₂ hSpecComp
    cases hpTotal
    exact heq_of_eq heq
  exact bigJFixed_smooth_map_two_cell_heq hX hX' α _ _ _ _
    (congrArg (fun m => Ringed m) hpTotal) _ _ cSpec.choose hc.1 hAug _ _ _ _ hqTotal _ _ hχ
    ha hi₁ hi₂ L L' hl

/-- **The smooth coefficient comparison under 2-isomorphisms of the horizontal maps.** Let
`P` be a map of presentations over `g₁` and `h₁` and `P₂` its transport along 2-isomorphisms
`α : g₁ ≅ g₂` and `β : h₁ ≅ h₂`. When the two presentations have the same Čech nerve of the
base and the base maps are the identity, the smooth coefficient comparison of `P₂` is that
of `P` preceded by the inverse of the derived pullback comparison of `α`. -/
theorem bigJFixed_smooth_map_transport
    {X S X' S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f' β) :
    let P₂ := P.transport α β e₂ hcompat
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') A'.source hX'
    let D := Ringed (presentationCechMap hX hS A)
    let D' := Ringed (presentationCechMap hX' hS' A')
    let q₁ := smoothAtlasCechMap h₁ hS' hS A.base A'.base P.baseMap P.baseComm
    let q₂ := smoothAtlasCechMap h₂ hS' hS A.base A'.base P₂.baseMap P₂.baseComm
    ∀
      (ha : representedSmoothCech S' hS' A'.base = representedSmoothCech S hS A.base)
      (hi₁ : HEq q₁ (𝟙 (representedSmoothCech S hS A.base)))
      (hi₂ : HEq q₂ (𝟙 (representedSmoothCech S hS A.base)))
      (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (Str (representedSmoothCech S hS A.base)))))
      (L' : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (Str (representedSmoothCech S' hS' A'.base)))))
      (hl : HEq L' L),
      bigJFixed_smooth_map hX hX' g₂ ε ε'
          (Ringed (smoothAtlasCechMap g₂ hX'.isAlgebraicStack hX.isAlgebraicStack A.source
            A'.source P₂.sourceMap P₂.sourceComm))
          (P₂.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose D D' q₂
          (P₂.totalSquares hX hX' hS hS').1.choose_spec.choose ha hi₂ L L' hl =
        (dmEtaleDerivedTwoMorphism hX hX' α).inv.app _ ≫
          bigJFixed_smooth_map hX hX' g₁ ε ε'
            (Ringed (smoothAtlasCechMap g₁ hX'.isAlgebraicStack hX.isAlgebraicStack A.source
              A'.source P.sourceMap P.sourceComm))
            (P.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose D D' q₁
            (P.totalSquares hX hX' hS hS').1.choose_spec.choose ha hi₁ L L' hl :=
  bigJFixed_smooth_map_transport_of_squares hX hX' hS hS' P α β e₂ hcompat _ _ rfl rfl
    (P.totalSquares hX hX' hS hS') _ _ rfl rfl
    ((P.transport α β e₂ hcompat).totalSquares hX hX' hS hS')

end HodgeAtoms.Stack
