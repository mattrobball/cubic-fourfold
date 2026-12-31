module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.field_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.fibre_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.generated_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.reflect_exact

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

/-- One geometric fibre of the specified degree with ordinary base change for
generated bundles suffices to compute the virtual rank of every resolution. -/
theorem universalCurvePushforwardRank_of_fibre
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β)
    (K : Type) [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ Spec (.of ℂ))
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op (Over.mk g)⟩)
    (hdeg : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n (Over.mk g) ξ β)
    (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (stableMapDMRealization Y n β).X)
    (hbc : ∀ F : SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)),
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)) F →
      (∃ s : F.GeneratingSections, s.IsFiniteType) →
      let hM := (stableMapDMRealization_dm Y n β).1
      let hC := schemeStack_isDeligneMumford ξ.of.obj.curve.total
      let hK := schemeStack_isDeligneMumford (Spec (.of K))
      let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom
      Nonempty ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism x hM hK)).obj
        (U.pushPull hM F) ≅
        (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
          (schemeStackMap ξ.of.obj.curve.toBase) hK hC)).obj
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (schemeStack_isDeligneMumford Y.scheme) hC)).obj F)))
    (r : ℕ) (V : FiniteLocallyFreeSheaf.FixedRank Y.scheme r) :
    UniversalCurvePushforwardRank Y n β U r V := by
  unfold UniversalCurvePushforwardRank
  refine fun R => ?_
  obtain ⟨a, A, ⟨eA⟩, hA⟩ := exists_fixedRank_generated_model Y.scheme R.A
    R.finiteLocallyFree_A R.generated_A
  obtain ⟨b, B, ⟨eB⟩, hB⟩ := exists_fixedRank_generated_model Y.scheme R.B
    R.finiteLocallyFree_B R.generated_B
  obtain ⟨i, p, w, hs, _, _⟩ := exists_shortExact_of_normalChart (X := Y.scheme)
    V.obj.property A.obj.property B.obj.property eA eB R.shortExact
  let π := ξ.of.obj.curve.toBase
  let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom
  have ha := rank_eq_finrank_of_etale_fibre (stableMapDMRealization_dm Y n β).1
    R.EA R.rankA R.rank_A R.represents_A x π f A.obj eA
    (hbc R.A R.finiteLocallyFree_A R.generated_A)
  have hb := rank_eq_finrank_of_etale_fibre (stableMapDMRealization_dm Y n β).1
    R.EB R.rankB R.rank_B R.represents_B x π f B.obj eB
    (hbc R.B R.finiteLocallyFree_B R.generated_B)
  rw [ha, hb]
  exact stableMap_fibre_finrank_sub Y n β r V A B i p w hs hA hB K g ξ hdeg

end HodgeAtoms.Stack
