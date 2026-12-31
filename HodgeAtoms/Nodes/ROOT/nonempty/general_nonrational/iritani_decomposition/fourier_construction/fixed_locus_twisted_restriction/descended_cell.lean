module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_square_iso_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_base_change_paste
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
public section
namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Sheaf RelativeDmCotangentPresentationMap
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q
attribute [local irreducible] ringedToposCotangentComplex ringedToposTotalLeftPullback unboundedTotalDirectImage
/-- Change the base of the chart cells while retaining the given source comparisons. -/
theorem bigJFixed_descended_cell
    {X S X' S' X'' S'' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {C : RelativeDmCotangentPresentation f''}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    {e' : StackIso X'' S' (g'.vcomp f') (f''.vcomp h')}
    (P' : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X'') (S' := S'')
      B C g' h' e')
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e)
    {E : Type (u+1)} [SmallCategory E] {M : GrothendieckTopology E}
    {T : Sheaf M CommRingCat.{u+1}}
    (a : RingedToposMorphism T (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X hX.isAlgebraicStack A.source)))
    (b : RingedToposMorphism T (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X' hX'.isAlgebraicStack B.source)))
    (c : RingedToposMorphism T (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X'' hX''.isAlgebraicStack C.source)))
    (q₁ q₂ q : RingedToposMorphism T T) (σQ : RingedToposMorphism.Iso q (q₁.comp q₂)) :
    let p₁ := Ringed (smoothAtlasCechMap g hX'.isAlgebraicStack hX.isAlgebraicStack
      A.source B.source P.sourceMap P.sourceComm)
    let p₂ := Ringed (smoothAtlasCechMap g' hX''.isAlgebraicStack hX'.isAlgebraicStack
      B.source C.source P'.sourceMap P'.sourceComm)
    let p := Ringed (smoothAtlasCechMap (g'.vcomp g) hX''.isAlgebraicStack hX.isAlgebraicStack
      A.source C.source (P'.comp P).sourceMap (P'.comp P).sourceComm)
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source hX
    ∀ (u₁ : RingedToposMorphism.Iso (a.comp p₁) (q₁.comp b))
      (u₂ : RingedToposMorphism.Iso (b.comp p₂) (q₂.comp c))
      (v : RingedToposMorphism.Iso (a.comp p) (q.comp c)),
      RingedToposChartCellPastes v u₁ u₂
        (sourceMap_comp hX hX' hX'' hS hS' hS'' P' P).2.2.1.choose σQ →
      let lhs := ringedToposCotangentDescendedMap _ _ (inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX'')
        _ q a c ((P'.comp P).totalSquares hX hX'' hS hS'').2.choose_spec.choose_spec.choose v
      let mid := ringedToposCotangentDescendedMap _ _ (inducedEtaleRingedToposMorphism g hX hX')
          _ q₁ a b (P.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose u₁
      let last := ringedToposCotangentDescendedMap _ _ (inducedEtaleRingedToposMorphism g' hX' hX'')
        _ q₂ b c (P'.totalSquares hX' hX'' hS' hS'').2.choose_spec.choose_spec.choose u₂
      let mid' := (dmStackDerivedPullback g' hX' hX'').map mid
      let comp := (dmDerivedPullbackCompIso g g' hX hX' hX'').hom.app
        ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{u+1} a))
      lhs = comp ≫ mid' ≫ last := by
  intro p₁ p₂ p ε u₁ u₂ v hcell lhs mid last mid' cmp

  let F := inducedEtaleRingedToposMorphism g hX hX'
  let G := inducedEtaleRingedToposMorphism g' hX' hX''
  let GF := inducedEtaleRingedToposMorphism (g'.vcomp g) hX hX''
  let FG := Sheaf.RingedToposMorphism.comp F G
  have hF := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor)
    (S := structureSheafCommRing X'.toSchPseudofunctor) F
  have hG := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := structureSheafCommRing X'.toSchPseudofunctor)
    (S := structureSheafCommRing X''.toSchPseudofunctor) G
  have hFG := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor)
    (S := structureSheafCommRing X''.toSchPseudofunctor) FG
  have hGF := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := structureSheafCommRing X.toSchPseudofunctor)
    (S := structureSheafCommRing X''.toSchPseudofunctor) GF
  let _ := hF.choose
  let _ := hG.choose
  let _ := hFG.choose
  let _ := hGF.choose
  let _ := hF.choose_spec
  let _ := hG.choose_spec
  let _ := hFG.choose_spec
  let _ := hGF.choose_spec
  have hb := ringedToposCotangentBaseChange_of_ring_paste
    (ringedToposChartCellPastes_baseRingMap hcell)
  apply ringedToposCotangentDescendedMap_comp
  · exact σQ
  · exact cotangentMap_comp_pasteSquareIso hX hX' hX'' hS hS' hS'' P' P
  · exact hb

end HodgeAtoms.Stack
