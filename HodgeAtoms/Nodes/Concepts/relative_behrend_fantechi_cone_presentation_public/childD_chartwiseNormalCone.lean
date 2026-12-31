module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow.api
public import HodgeAtoms.Nodes.Concepts.bf_cone_quotient_chart_on_slice.api
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone.chart_equivalence_of_cone_witnesses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {S : Scheme.{0}}

/-- A realized cone over a quotient part satisfies the chartwise
normal-cone condition, with the normal cone stack over `X` mapping to the
ambient quotient stack. -/
@[blueprint "bf_chartwise_normal_cone"]
theorem chartwiseNormalCone_of_realized {X B : StackOver S}
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX hB) {r₁ : ℕ}
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    (hQeq : Q.ambient.toBase = Q.ambientProj.vcomp X.toBase)
    (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
    (hp : cone.p = Q.ambientProj)
    (hreal : BfConeRealizesObstructionArrow.{0, 0} hX hB p E cone V₁
      (Q.bundleEq ▸ Q.quotient).left) :
    ∃ (atlas : SmoothAtlas B.X.toSchPseudofunctor)
      (normal : StackInGroupoids.{0})
      (normalProjection : StackInGroupoids.Hom normal X.X)
      (toAmbient : StackInGroupoids.Hom normal Q.ambient.X)
      (toAmbientOver : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := normal.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (toAmbient.vcomp cone.p) normalProjection),
      ChartwiseNormalCone hB atlas p.left Q.ambient cone Q.bundle Q.quotient Q.projection
        normal normalProjection toAmbient toAmbientOver := by
  -- Unpack the realization: on a slice model `M` of `S` presenting `X`, an equivalence
  -- `e : M ≌ X` over `S`, a smooth atlas of `B`, a cotangent presentation and a two-term
  -- presentation of the pulled-back resolution, with the marked quotient chart condition.
  rw [bfConeRealizesObstructionArrow_iff] at hreal
  obtain ⟨F, hF, hStk, site, e, overBase, hM, a,
    _hComp, _hSheaf, _hLoc, hFl, hAb, A, P, h⟩ := hreal
  haveI := _hComp
  haveI := _hSheaf
  haveI := _hLoc
  haveI := hFl
  haveI := hAb
  dsimp only at h
  have h2 := @bfConeQuotientChartOnSlice_toRealizesConeEmbedding S X B F hF hStk site
    _hComp _hSheaf _hLoc hFl hAb hX hB hM e.inv overBase _ a A _ _ P _ cone _ _ V₁ _ h
  -- Keep only the witnesses needed: the intrinsic cone package over the slice model, the
  -- equivalence to the inverse image of the ambient equivalence, the graded chart
  -- identification and their compatibility equations.
  obtain ⟨Krep, eK, KrepE, eKE, maps, chain, -, hAssign,
      representativeMap, coneWithAction, localData, ambientEq, modelN, Ecal, image, model,
      picardMap, dualMap, κ, hHEq, hAtlas, hproj, hmodelN, hmodelNComp, hAlg1, hAlg2,
      hDescent, hCharts, hmodelN2, hPicard, hComp, hEmbed, hClosed, hdualMapProj, hκincl,
      hκproj, hTrunc, hExtra⟩ := h2
  obtain ⟨θ⟩ := exists_quotient_left_comp_coneProjection_of_isDeligneMumford hX V₁ Q cone hp
  -- Put the chart equivalence together from the descent realization and the graded chart
  -- identification, for every relative cone embedding chart of `p.left`.
  have hChart : ∀ W : RelativeConeEmbeddingChart p.left,
      ∃ e' : (twoFibreProductStack
          ((ClosedSubstack.inclusionOver Q.ambient cone.subcone).left.vcomp cone.p)
          W.toSource).toSchPseudofunctor.CoGrothendieck ≌
          (chosenRelativeConeChartQuotient hB a W).CoGrothendieck,
        Nonempty (e'.functor ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
          Pseudofunctor.CoGrothendieck.map
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              ((ClosedSubstack.inclusionOver Q.ambient cone.subcone).left.vcomp cone.p)
              W.toSource) ⋙
            { obj := fun x => Over.mk (pt (yoneda.obj W.U) x.fiber)
              map := fun f => Over.homMk f.base (hom_eq (yoneda.obj W.U) f.fiber).symm
              map_id := fun _ => Over.OverMorphism.ext rfl
              map_comp := fun _ _ => Over.OverMorphism.ext rfl }) :=
    fun W =>
      exists_chart_equivalence_of_cone_witnesses hX hB p M₁ M₀ δ V₁ Q cone
        (StackOver.ofSlice F hF hStk) e overBase a image
        coneWithAction.1.cone coneWithAction.1.coneProjection
        localData.1 localData.2 hAtlas
        (ambientEq ▸ coneWithAction.1.inclusion) coneWithAction.2 hDescent κ hκproj
        _ hExtra W
  exact ⟨a, _, _, _, Iso.refl _,
    chartwiseNormalCone_of_subcone_charts hB a p.left Q.ambient cone Q.bundle Q.quotient
      Q.projection θ hChart⟩

end HodgeAtoms.Stack
