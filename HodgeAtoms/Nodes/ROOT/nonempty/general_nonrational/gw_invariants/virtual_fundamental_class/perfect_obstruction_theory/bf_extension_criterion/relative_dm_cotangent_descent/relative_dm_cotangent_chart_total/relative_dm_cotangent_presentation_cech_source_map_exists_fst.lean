module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_source_map_rep_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_chart_map_eq_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_codomain_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_map_fst_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_map_snd_iso

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The source Čech level admits an étale map to the product with the target Čech level,
whose first projection is the source Čech augmentation. -/
@[blueprint "relative_dm_cotangent_presentation_cech_source_map_exists_fst"]
theorem relativeDmCotangentPresentation_cechSourceMap_exists_fst
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdS := stackIdentity_isRepresentable S
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    ∃ r : (ofAlgSpace ((strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
        (fun m => (relativeCechAlgebraicSpaceModels hX idX hIdX A.source m).1.1)
        (fun m => (relativeCechAlgebraicSpaceModels hX idX hIdX A.source m).1.2)).obj n)).toSchPseudofunctor ⟶
      (twoFibreProductStack f π).toSchPseudofunctor,
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅
        HodgeAtoms.Stack.ofPresheafHom (d.app n).hom) ∧
      Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π ≅
        relativeCechSourceAugmentation hX idX hIdX A.source n) := by
  dsimp only
  obtain ⟨c, r, hc1, hc2, hr_rep, hr_fst, hr_snd, hpoints⟩ :=
    cechLevel_sourceMap_repEtale hX hS A n
  obtain ⟨P, Q, hPfst, hPsnd, _hQfst, _hQsnd, hPQ, hQP⟩ :=
    cechCodomainTransport hX hS A n
  obtain ⟨hd⟩ := cechLevel_chartMap_eq_model hX hS A n c hc1.some hc2.some hpoints
  have hr1 : IsRepresentableWith (HoldsViaSome @Etale)
      ((relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n).1.2.inv ≫ r) :=
    IsRepresentableWith.comp_equivalence
      (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n).1.2.symm hr_rep
  have hr2 := isRepresentableWith_postcomp_of_equivalenceData hr1 P Q
    hPQ.some hQP.some
  refine ⟨((relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n).1.2.inv ≫ r) ≫ P,
    hr2, ?_, ?_⟩
  · exact cechSourceMap_snd_iso hX hS A n c r P hr_snd.some hPsnd.some hd
  · exact cechSourceMap_fst_iso hX hS A n r P hr_fst.some hPfst.some

end HodgeAtoms.Stack
