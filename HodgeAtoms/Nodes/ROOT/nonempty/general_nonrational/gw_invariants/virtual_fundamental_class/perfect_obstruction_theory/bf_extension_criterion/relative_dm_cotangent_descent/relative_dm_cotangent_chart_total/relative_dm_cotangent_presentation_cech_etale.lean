module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_source_map_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- At every semisimplicial degree `n` of a compatible relative DM cotangent presentation
`A` of `f : X → S`, the target Čech augmentation `V_n → S` is representable smooth and
the source Čech algebraic space `U_n` admits a representable étale map to `X ×_S V_n`
whose second projection is isomorphic to the level-`n` presentation map `U_n → V_n`. -/
@[blueprint "relative_dm_cotangent_presentation_cech_etale"]
theorem relativeDmCotangentPresentation_cechLevel_etale
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdS := stackIdentity_isRepresentable S
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    IsRepresentableWith (HoldsViaSome @Smooth) π ∧
      ∃ r : (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source m).1.2)).obj n)).toSchPseudofunctor ⟶
        (twoFibreProductStack f π).toSchPseudofunctor,
        IsRepresentableWith (HoldsViaSome @Etale) r ∧
        Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅
          HodgeAtoms.Stack.ofPresheafHom (d.app n).hom) := by
  refine ⟨?_, ?_⟩
  · exact relativeDmCotangentPresentation_cechTarget_smooth hS A.base n
  · exact relativeDmCotangentPresentation_cechSourceMap_exists hX.isAlgebraicStack hS A n

end HodgeAtoms.Stack
